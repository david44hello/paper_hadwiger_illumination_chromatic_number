-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.PlanarCross
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic

/-!
# Theorem 3.4 (`thm:measure`): Exact Universal Single-Color Start Measure

Proves Section 8 (`sec:measure`, including Lemma 8.1 `lem:recorded`) of the paper (version 1).
-/

open Set Finset MeasureTheory
open scoped RealInnerProductSpace Classical Topology

@[expose] public section

namespace HadwigerChromatic.Planar

private noncomputable def target (φ : ℝ) : ℝ :=
  if φ ≤ 45 then 180 - φ else if φ ≤ 60 then 180 - 2 * φ else 0

private def TriangleTest (φ : ℝ) (U : Set ℝ) : Prop :=
  ∀ T : Set (Euc 2), IsTriangle T → IsConvexBody T → HasMinLightAngle T φ →
    ∃ L : Finset (Euc 2), IsFourUnitIllum T L ∧
      ∀ s : ℝ, IsMissedStart90 L s → s ∈ U

private lemma circle_nonneg (U : Set ℝ) : 0 ≤ circleMeasureDeg U := by
  exact ENNReal.toReal_nonneg

private lemma circle_finite (U : Set ℝ) :
    volume (U ∩ Set.Ico (0 : ℝ) 360) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ico])
    (measure_mono Set.inter_subset_right)

private lemma circle_union_le (U V : Set ℝ) :
    circleMeasureDeg (U ∪ V) ≤ circleMeasureDeg U + circleMeasureDeg V := by
  unfold circleMeasureDeg
  rw [Set.union_inter_distrib_right]
  have hu := circle_finite U
  have hv := circle_finite V
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu, hv⟩)
    (measure_union_le (U ∩ Set.Ico (0 : ℝ) 360) (V ∩ Set.Ico (0 : ℝ) 360))
  rwa [ENNReal.toReal_add hu hv] at h

private lemma gain_implies_working {φ η : ℝ} {U : Set ℝ}
    (h : IsWorkingSetGain φ η U) : IsWorkingSet φ U := by
  refine ⟨h.2.2.1, ?_⟩
  intro C hC ha
  obtain ⟨L, hL, hmiss⟩ := h.2.2.2 C hC ha
  refine ⟨L, hL, ?_⟩
  intro s hs
  apply hmiss s
  refine ⟨η, h.1, ?_⟩
  rwa [sub_add_cancel]

private lemma working_triangle {φ : ℝ} {U : Set ℝ}
    (h : IsWorkingSet φ U) : TriangleTest φ U := by
  intro T _ hT ha
  exact h.2 T hT ha

private lemma working_bdd (φ : ℝ) :
    BddBelow {t : ℝ | ∃ U : Set ℝ, IsWorkingSet φ U ∧ t = circleMeasureDeg U} := by
  refine ⟨0, ?_⟩
  rintro t ⟨U, _, rfl⟩
  exact circle_nonneg U

private lemma gain_bdd (φ η : ℝ) :
    BddBelow {t : ℝ | ∃ U : Set ℝ, IsWorkingSetGain φ η U ∧
      t = circleMeasureDeg U} := by
  refine ⟨0, ?_⟩
  rintro t ⟨U, _, rfl⟩
  exact circle_nonneg U

private lemma measure_le_working {φ : ℝ} {U : Set ℝ}
    (h : IsWorkingSet φ U) : universalStartMeasure φ ≤ circleMeasureDeg U := by
  exact csInf_le (working_bdd φ) ⟨U, h, rfl⟩

private lemma measure_le_gain {φ η : ℝ} {U : Set ℝ}
    (h : IsWorkingSetGain φ η U) :
    universalStartMeasureGain φ η ≤ circleMeasureDeg U := by
  exact csInf_le (gain_bdd φ η) ⟨U, h, rfl⟩

private lemma infimum_from_bounds {φ b : ℝ}
    (hlower : ∀ U : Set ℝ, IsWorkingSet φ U → b < circleMeasureDeg U)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ (U : Set ℝ) (η : ℝ),
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < b + ε) :
    universalStartMeasure φ = b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨U, η, hU, hlt⟩ :=
      hupper (universalStartMeasure φ - b) (sub_pos.mpr h)
    have hle := measure_le_working (gain_implies_working hU)
    linarith
  · obtain ⟨U, η, hU, _⟩ := hupper 1 (by norm_num)
    unfold universalStartMeasure
    apply le_csInf
    · exact ⟨circleMeasureDeg U, U, gain_implies_working hU, rfl⟩
    · rintro t ⟨V, hV, rfl⟩
      exact (hlower V hV).le

private lemma gain_infimum_from_bounds {φ η b : ℝ}
    (hlower : ∀ U : Set ℝ, IsWorkingSetGain φ η U → b ≤ circleMeasureDeg U)
    (hupper : ∀ ε : ℝ, 0 < ε → ∃ U : Set ℝ,
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < b + ε) :
    universalStartMeasureGain φ η = b := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨U, hU, hlt⟩ :=
      hupper (universalStartMeasureGain φ η - b) (sub_pos.mpr h)
    have hle := measure_le_gain hU
    linarith
  · obtain ⟨U, hU, _⟩ := hupper 1 (by norm_num)
    unfold universalStartMeasureGain
    apply le_csInf
    · exact ⟨circleMeasureDeg U, U, hU, rfl⟩
    · rintro t ⟨V, hV, rfl⟩
      exact hlower V hV

private lemma angle_ne {a b : ℝ} (hab : a < b) (hba : b < a + 360) :
    unitVecDeg a ≠ unitVecDeg b := by
  intro he
  have hc := unitVecDeg_inner b a
  rw [← he, unitVecDeg_inner, sub_self] at hc
  have hz : degToRad 0 = 0 := by simp [degToRad]
  rw [hz, Real.cos_zero] at hc
  have hp := Real.pi_pos
  have ht : 0 < degToRad (b - a) / 2 := by
    unfold degToRad
    positivity
  have ht' : degToRad (b - a) / 2 < Real.pi := by
    unfold degToRad
    nlinarith [mul_pos (show 0 < a + 360 - b by linarith) hp]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht ht'
  have heq : 2 * (degToRad (b - a) / 2) = degToRad (b - a) := by ring
  have hd := Real.cos_two_mul (degToRad (b - a) / 2)
  rw [heq] at hd
  nlinarith [Real.sin_sq_add_cos_sq (degToRad (b - a) / 2), sq_pos_of_pos hs]

private lemma missed90_exists {L : Finset (Euc 2)}
    (hc : L.card ≤ 4) (hu : ∀ u ∈ L, ‖u‖ = 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s < 720 ∧ IsMissedStart90 L s := by
  by_cases hn : L.Nonempty
  · obtain ⟨u, huL⟩ := hn
    obtain ⟨a, ha, hua⟩ := exists_angle_unitVecDeg (hu u huL)
    by_contra hbad
    have hit (i : Fin 4) :
        ∃ θ : ℝ, a + 90 * (i : ℝ) < θ ∧ θ < a + 90 * (i : ℝ) + 90 ∧
          unitVecDeg θ ∈ L := by
      have hi : (i : ℝ) < 4 := by exact_mod_cast i.isLt
      have hi₀ : 0 ≤ (i : ℝ) := by positivity
      have hnd : ¬ Disjoint (L : Set (Euc 2)) (openArcDeg (a + 90 * (i : ℝ)) 90) := by
        intro hd
        exact hbad ⟨a + 90 * (i : ℝ), by linarith [ha.1], by linarith [ha.2], hd⟩
      obtain ⟨v, hv, θ, hθ, hve⟩ := Set.not_disjoint_iff.mp hnd
      exact ⟨θ, hθ.1, hθ.2, hve ▸ hv⟩
    choose θ hθ using hit
    have hlo (i : Fin 4) : a < θ i := by
      have hi : 0 ≤ (i : ℝ) := by positivity
      linarith [(hθ i).1]
    have hhi (i : Fin 4) : θ i < a + 360 := by
      have hi : (i : ℝ) ≤ 3 := by
        exact_mod_cast (show i.val ≤ 3 by omega)
      linarith [(hθ i).2.1]
    let f : Fin 4 → ↥(L.erase u) := fun i =>
      ⟨unitVecDeg (θ i), Finset.mem_erase.mpr
        ⟨by
          rw [hua]
          exact (angle_ne (hlo i) (hhi i)).symm,
         (hθ i).2.2⟩⟩
    have hneq (i j : Fin 4) (hij : i < j) : f i ≠ f j := by
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hlt : θ i < θ j := by
        linarith [(hθ i).2.1, (hθ j).1]
      have hlt' : θ j < θ i + 360 := by
        linarith [hlo i, hhi j]
      intro he
      exact angle_ne hlt hlt' (congrArg Subtype.val he)
    have hinj : Function.Injective f := by
      intro i j he
      rcases lt_trichotomy i j with hij | hij | hij
      · exact False.elim (hneq i j hij he)
      · exact hij
      · exact False.elim (hneq j i hij he.symm)
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem huL] at hcard
    have hpos : 0 < L.card := Finset.card_pos.mpr ⟨u, huL⟩
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    refine ⟨0, le_rfl, by norm_num, ?_⟩
    simp [IsMissedStart90, hn]

private lemma open_circle_pos {U : Set ℝ} (hU : IsOpenCircleSet U)
    {s : ℝ} (hs : s ∈ U) (hs₀ : 0 ≤ s) (hs₁ : s < 720) :
    0 < circleMeasureDeg U := by
  obtain ⟨x, hx, hx₀, hx₁⟩ : ∃ x ∈ U, 0 ≤ x ∧ x < 360 := by
    by_cases h : s < 360
    · exact ⟨s, hs, hs₀, h⟩
    · refine ⟨s - 360, (hU.2 (s - 360)).mp ?_, by linarith, by linarith⟩
      rwa [sub_add_cancel]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU.1 x hx
  let y := min (x + δ) 360
  have hxy : x < y := lt_min (by linarith) hx₁
  have hsub : Set.Ioo x y ⊆ U ∩ Set.Ico (0 : ℝ) 360 := by
    intro z hz
    have hz₁ := lt_of_lt_of_le hz.2 (min_le_left (x + δ) 360)
    have hz₂ := lt_of_lt_of_le hz.2 (min_le_right (x + δ) 360)
    refine ⟨hball ?_, le_trans hx₀ hz.1.le, hz₂⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
    linarith
  have hvol := ENNReal.toReal_mono (circle_finite U) (measure_mono hsub)
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy.le)] at hvol
  exact lt_of_lt_of_le (sub_pos.mpr hxy) hvol

private lemma positive_of_witness {φ : ℝ} {U : Set ℝ} (hU : IsWorkingSet φ U)
    {C : Set (Euc 2)} (hC : IsConvexBody C) (ha : HasMinLightAngle C φ) :
    0 < circleMeasureDeg U := by
  obtain ⟨L, hL, hm⟩ := hU.2 C hC ha
  obtain ⟨s, hs₀, hs₁, hs⟩ := missed90_exists hL.1 hL.2.1
  exact open_circle_pos hU.1 (hm s hs) hs₀ hs₁

private lemma kBody_pos (φ : ℝ) : 0 < kBody φ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (30 / (φ - 60))
  have hs : {k : ℕ | 0 < k ∧ k % 3 = 1 ∧ 30 / (φ - 60) ≤ (k : ℝ)}.Nonempty := by
    refine ⟨3 * n + 1, by omega, by omega, ?_⟩
    push_cast
    linarith [show 0 ≤ (n : ℝ) by positivity]
  exact (Nat.sInf_mem hs).1

private lemma kBody_real_pos (φ : ℝ) : 0 < (kBody φ : ℝ) := by
  exact_mod_cast kBody_pos φ

private def bands (d w : ℝ) : Set ℝ :=
  {x | ∃ j : ℤ, (j : ℝ) * d < x ∧ x < (j : ℝ) * d + w}

private lemma bands_open (d w : ℝ) : IsOpen (bands d w) := by
  have he : bands d w = ⋃ j : ℤ, Set.Ioo ((j : ℝ) * d) ((j : ℝ) * d + w) := by
    ext x
    simp [bands]
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_Ioo

private lemma bands_circle {d w : ℝ} {N : ℕ} (hN : (N : ℝ) * d = 360) :
    IsOpenCircleSet (bands d w) := by
  refine ⟨bands_open d w, ?_⟩
  intro x
  constructor
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j - (N : ℤ), ?_, ?_⟩
    · push_cast
      rw [sub_mul, hN]
      linarith
    · push_cast
      rw [sub_mul, hN]
      linarith
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j + (N : ℤ), ?_, ?_⟩
    · push_cast
      rw [add_mul, hN]
      linarith
    · push_cast
      rw [add_mul, hN]
      linarith

private lemma sum_ofReal_const {ι : Type*} [Fintype ι] (w : ℝ) :
    (∑ _i : ι, ENNReal.ofReal w) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) * w) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (Fintype.card ι : ℝ)),
    ENNReal.ofReal_natCast]

private lemma bands_measure {d w : ℝ} {N : ℕ} (hd : 0 < d)
    (hw : 0 ≤ w) (hwd : w ≤ d) (hN : (N : ℝ) * d = 360) :
    circleMeasureDeg (bands d w) ≤ (N : ℝ) * w := by
  let A : Fin N → Set ℝ := fun i =>
    Set.Ioo ((i : ℝ) * d) ((i : ℝ) * d + w)
  have hsub : bands d w ∩ Set.Ico (0 : ℝ) 360 ⊆ ⋃ i : Fin N, A i := by
    rintro x ⟨⟨j, hj, hj'⟩, hx, hx'⟩
    have hj₀ : 0 ≤ j := by
      by_contra! h
      have hj₁ : (j : ℝ) ≤ -1 := by
        exact_mod_cast (show j ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_right hj₁ hd.le]
    have hjN : j < (N : ℤ) := by
      have : (j : ℝ) < (N : ℝ) := by
        apply (mul_lt_mul_iff_left₀ hd).mp
        linarith
      exact_mod_cast this
    let i : Fin N := ⟨j.toNat, by omega⟩
    have hi : (i : ℝ) = (j : ℝ) := by
      change (j.toNat : ℝ) = (j : ℝ)
      exact_mod_cast Int.toNat_of_nonneg hj₀
    apply Set.mem_iUnion.mpr
    refine ⟨i, ?_⟩
    change (i : ℝ) * d < x ∧ x < (i : ℝ) * d + w
    rw [hi]
    exact ⟨hj, hj'⟩
  have hvol : volume (bands d w ∩ Set.Ico (0 : ℝ) 360) ≤
      ENNReal.ofReal ((N : ℝ) * w) := by
    calc
      _ ≤ volume (⋃ i : Fin N, A i) := measure_mono hsub
      _ ≤ ∑' i : Fin N, volume (A i) := measure_iUnion_le A
      _ = ∑ _i : Fin N, ENNReal.ofReal w := by
        rw [tsum_fintype]
        apply Finset.sum_congr rfl
        intro i _
        simp [A, Real.volume_Ioo]
      _ = _ := by rw [sum_ofReal_const, Fintype.card_fin]
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol
  rwa [ENNReal.toReal_ofReal (by positivity : 0 ≤ (N : ℝ) * w)] at ht

private lemma union_circle {U V : Set ℝ}
    (hU : IsOpenCircleSet U) (hV : IsOpenCircleSet V) :
    IsOpenCircleSet (U ∪ V) := by
  refine ⟨hU.1.union hV.1, ?_⟩
  intro x
  simp only [Set.mem_union, hU.2, hV.2]

private lemma angle_period (x : ℝ) (k : ℤ) :
    unitVecDeg (x + 360 * (k : ℝ)) = unitVecDeg x := by
  have harg : degToRad (x + 360 * (k : ℝ)) = degToRad x + (k : ℝ) * (2 * Real.pi) := by
    unfold degToRad; ring
  ext i; fin_cases i
  · change Real.cos (degToRad (x + 360 * (k : ℝ))) = Real.cos (degToRad x)
    rw [harg, Real.cos_add_int_mul_two_pi]
  · change Real.sin (degToRad (x + 360 * (k : ℝ))) = Real.sin (degToRad x)
    rw [harg, Real.sin_add_int_mul_two_pi]

private lemma cos_deg_pos_of_Ioo {x : ℝ} (h1 : -90 < x) (h2 : x < 90) :
    0 < Real.cos (degToRad x) := by
  apply Real.cos_pos_of_mem_Ioo
  unfold degToRad
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> nlinarith

private lemma cos_deg_nonneg_of_Icc {x : ℝ} (h1 : -90 ≤ x) (h2 : x ≤ 90) :
    0 ≤ Real.cos (degToRad x) := by
  apply Real.cos_nonneg_of_mem_Icc
  unfold degToRad
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor <;> nlinarith

private lemma cos_deg_neg_of_Ioo {x : ℝ} (h1 : 90 < x) (h2 : x < 270) :
    Real.cos (degToRad x) < 0 := by
  have heq : degToRad x = degToRad (x - 180) + Real.pi := by
    unfold degToRad; ring
  rw [heq, Real.cos_add_pi]
  linarith [cos_deg_pos_of_Ioo (x := x - 180) (by linarith) (by linarith)]

private lemma sin_deg_pos_of_Ioo {x : ℝ} (h1 : 0 < x) (h2 : x < 180) :
    0 < Real.sin (degToRad x) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad; positivity
  · unfold degToRad; nlinarith [Real.pi_pos]

private lemma unitVecDeg_between_comb {θ₁ θ₂ θ₃ : ℝ}
    (h12 : θ₁ < θ₂) (h23 : θ₂ < θ₃) (h13 : θ₃ < θ₁ + 180) :
    let a := Real.sin (degToRad (θ₃ - θ₂))
    let b := Real.sin (degToRad (θ₂ - θ₁))
    let c := Real.sin (degToRad (θ₃ - θ₁))
    0 < a ∧ 0 < b ∧ 0 < c ∧ c < a + b ∧
    a • unitVecDeg θ₁ + b • unitVecDeg θ₃ = c • unitVecDeg θ₂ := by
  intro a b c
  have ha : 0 < a := sin_deg_pos_of_Ioo (by linarith) (by linarith)
  have hb : 0 < b := sin_deg_pos_of_Ioo (by linarith) (by linarith)
  have hc : 0 < c := sin_deg_pos_of_Ioo (by linarith) (by linarith)
  have hvec : a • unitVecDeg θ₁ + b • unitVecDeg θ₃ = c • unitVecDeg θ₂ := by
    ext i
    fin_cases i
    · change a * Real.cos (degToRad θ₁) + b * Real.cos (degToRad θ₃) =
        c * Real.cos (degToRad θ₂)
      simp only [a, b, c, degToRad_sub, Real.sin_sub]
      ring
    · change a * Real.sin (degToRad θ₁) + b * Real.sin (degToRad θ₃) =
        c * Real.sin (degToRad θ₂)
      simp only [a, b, c, degToRad_sub, Real.sin_sub]
      ring
  have hlt : c < a + b := by
    have hsq : c ^ 2 = a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (degToRad (θ₃ - θ₁)) := by
      have h1 : ‖c • unitVecDeg θ₂‖ ^ 2 = c ^ 2 := by
        rw [norm_smul, unitVecDeg_norm, mul_one, Real.norm_of_nonneg hc.le]
      have h2 : ‖a • unitVecDeg θ₁ + b • unitVecDeg θ₃‖ ^ 2 =
          a ^ 2 + b ^ 2 + 2 * a * b * Real.cos (degToRad (θ₃ - θ₁)) := by
        rw [norm_add_sq_real, norm_smul, norm_smul, unitVecDeg_norm, unitVecDeg_norm,
          mul_one, mul_one, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
          inner_smul_left, inner_smul_right, real_inner_comm (unitVecDeg θ₃) (unitVecDeg θ₁),
          unitVecDeg_inner]
        simp only [conj_trivial]
        ring
      rw [← h1, ← hvec, h2]
    have hcos : Real.cos (degToRad (θ₃ - θ₁)) < 1 := by
      have hlt' := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
        (show degToRad (θ₃ - θ₁) ≤ Real.pi by unfold degToRad; nlinarith [Real.pi_pos])
        (show 0 < degToRad (θ₃ - θ₁) by unfold degToRad; nlinarith [Real.pi_pos])
      rwa [Real.cos_zero] at hlt'
    have hsq_lt : c ^ 2 < (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
    nlinarith
  exact ⟨ha, hb, hc, hlt, hvec⟩

private lemma openArcDeg_disjoint_of_bounds {a b c d : ℝ}
    (hbc : b ≤ c) (hda : d ≤ a + 360) :
    Disjoint (openArcDeg a (b - a)) (openArcDeg c (d - c)) := by
  rw [Set.disjoint_left]
  rintro v ⟨x, ⟨hx1, hx2⟩, rfl⟩ ⟨y, ⟨hy1, hy2⟩, hxy⟩
  have hlt : x < y := by linarith
  have hturn : y < x + 360 := by linarith
  exact angle_ne hlt hturn hxy

private lemma openArcDeg_shift (a g : ℝ) (k : ℤ) :
    openArcDeg (a + 360 * (k : ℝ)) g = openArcDeg a g := by
  ext v; constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x - 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := angle_period (x - 360 * (k : ℝ)) k
    simpa [sub_add_cancel] using this
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x + 360 * (k : ℝ), ⟨by linarith, by linarith⟩, (angle_period x k).symm⟩

private lemma vec_eq_of_inner_unitVecDeg {θ₁ θ₂ : ℝ} (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 180)
    {x y : Euc 2}
    (h₁ : inner ℝ (unitVecDeg θ₁) x = inner ℝ (unitVecDeg θ₁) y)
    (h₂ : inner ℝ (unitVecDeg θ₂) x = inner ℝ (unitVecDeg θ₂) y) :
    x = y := by
  have hd : 0 < Real.sin (degToRad (θ₂ - θ₁)) := sin_deg_pos_of_Ioo (by linarith) (by linarith)
  have hdet : Real.cos (degToRad θ₁) * Real.sin (degToRad θ₂) -
      Real.sin (degToRad θ₁) * Real.cos (degToRad θ₂) = Real.sin (degToRad (θ₂ - θ₁)) := by
    rw [degToRad_sub, Real.sin_sub]; ring
  have he1 : Real.cos (degToRad θ₁) * (x 0 - y 0) + Real.sin (degToRad θ₁) * (x 1 - y 1) = 0 := by
    have hsub : inner ℝ (unitVecDeg θ₁) (x - y) = 0 := by rw [inner_sub_right, h₁, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hsub
    simp only [unitVecDeg, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply] at hsub
    linarith
  have he2 : Real.cos (degToRad θ₂) * (x 0 - y 0) + Real.sin (degToRad θ₂) * (x 1 - y 1) = 0 := by
    have hsub : inner ℝ (unitVecDeg θ₂) (x - y) = 0 := by rw [inner_sub_right, h₂, sub_self]
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hsub
    simp only [unitVecDeg, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.sub_apply] at hsub
    linarith
  have hx0 : x 0 = y 0 := by
    have : Real.sin (degToRad (θ₂ - θ₁)) * (x 0 - y 0) = 0 := by
      rw [← hdet]
      linear_combination Real.sin (degToRad θ₂) * he1 - Real.sin (degToRad θ₁) * he2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hx1 : x 1 = y 1 := by
    have : Real.sin (degToRad (θ₂ - θ₁)) * (x 1 - y 1) = 0 := by
      rw [← hdet]
      linear_combination Real.cos (degToRad θ₁) * he2 - Real.cos (degToRad θ₂) * he1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  ext i; fin_cases i
  · exact hx0
  · exact hx1

private def unitOutwardNormals (C : Set (Euc 2)) (z : Euc 2) : Set (Euc 2) :=
  {u | ‖u‖ = 1 ∧ ∀ y ∈ C, inner ℝ u y ≤ inner ℝ u z}

private lemma unitVecDeg_ne_zero (θ : ℝ) : unitVecDeg θ ≠ 0 := by
  intro h
  have := unitVecDeg_norm θ
  rw [h, norm_zero] at this
  norm_num at this

private lemma illuminates_iff_forall_unitNormal_neg {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z v : Euc 2} (hz : z ∈ frontier C) (hv : ‖v‖ = 1) :
    Illuminates C v z ↔ ∀ u ∈ unitOutwardNormals C z, inner ℝ u v < 0 := by
  have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; norm_num at hv
  rw [illuminates_iff_forall_outwardNormal_neg hC hz hv0]
  constructor
  · intro h u hu
    let f : Euc 2 →ₗ[ℝ] ℝ := (innerSL ℝ u).toLinearMap
    have hf0 : f ≠ 0 := by
      intro h0
      have := congrArg (fun g : Euc 2 →ₗ[ℝ] ℝ => g u) h0
      simp only [f, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        real_inner_self_eq_norm_sq, hu.1, one_pow, LinearMap.zero_apply] at this
      norm_num at this
    exact h f ⟨hC.frontier_subset hz, hf0, hu.2⟩
  · intro h f hf
    let e₀ : Euc 2 := WithLp.toLp 2 ![1, 0]
    let e₁ : Euc 2 := WithLp.toLp 2 ![0, 1]
    let w : Euc 2 := WithLp.toLp 2 ![f e₀, f e₁]
    have hfw : ∀ y : Euc 2, f y = inner ℝ w y := by
      intro y
      have hy : y = y 0 • e₀ + y 1 • e₁ := by
        ext i; fin_cases i <;> simp [e₀, e₁]
      conv_lhs => rw [hy]
      rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [w, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hw0 : w ≠ 0 := by
      intro h0
      apply hf.2.1
      ext y
      rw [hfw y, h0, inner_zero_left, LinearMap.zero_apply]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : Euc 2 := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hu_mem : u ∈ unitOutwardNormals C z := by
      refine ⟨hu_norm, fun y hy => ?_⟩
      simp only [u, inner_smul_left, conj_trivial]
      rw [← hfw y, ← hfw z]
      exact mul_le_mul_of_nonneg_left (hf.2.2 y hy) (inv_nonneg.mpr hwn.le)
    have hlt := h u hu_mem
    simp only [u, inner_smul_left, conj_trivial] at hlt
    rw [hfw v]
    have hmul := mul_neg_of_pos_of_neg hwn hlt
    rwa [← mul_assoc, mul_inv_cancel₀ hwn.ne', one_mul] at hmul

private lemma unitOutwardNormals_nonempty {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z : Euc 2} (hz : z ∈ frontier C) : (unitOutwardNormals C z).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have h1 : Illuminates C (unitVecDeg 0) z :=
    (illuminates_iff_forall_unitNormal_neg hC hz (unitVecDeg_norm 0)).2 (by simp [h])
  have h2 : Illuminates C (-unitVecDeg 0) z :=
    (illuminates_iff_forall_unitNormal_neg hC hz (by rw [norm_neg, unitVecDeg_norm])).2 (by simp [h])
  obtain ⟨_, s, hs, hzs⟩ := h1
  obtain ⟨_, t, ht, hzt⟩ := h2
  have hst : 0 < s + t := by linarith
  have hcomb : (t / (s + t)) • (z + s • unitVecDeg 0) +
      (s / (s + t)) • (z + t • (-unitVecDeg 0)) ∈ interior C :=
    hC.convex.interior hzs hzt (div_nonneg ht.le hst.le) (div_nonneg hs.le hst.le)
      (by field_simp [hst.ne']; ring)
  have heq : (t / (s + t)) • (z + s • unitVecDeg 0) +
      (s / (s + t)) • (z + t • (-unitVecDeg 0)) = z := by
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]
    have hts : t / (s + t) * s = s / (s + t) * t := by ring
    have hsum : t / (s + t) + s / (s + t) = 1 := by field_simp [hst.ne']; ring
    rw [hts]
    calc (t / (s + t)) • z + (s / (s + t) * t) • unitVecDeg 0 +
          ((s / (s + t)) • z + -((s / (s + t) * t) • unitVecDeg 0))
        = (t / (s + t) + s / (s + t)) • z := by rw [add_smul]; abel
      _ = z := by rw [hsum, one_smul]
  rw [heq] at hcomb
  exact hz.2 hcomb

private lemma exists_normalArc {C : Set (Euc 2)} {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90)
    (hC : IsConvexBody C) (ha : HasMinLightAngle C φ) {z : Euc 2} (hz : z ∈ frontier C) :
    ∃ α β : ℝ, 0 ≤ α ∧ α < 360 ∧ 0 ≤ β - α ∧ β - α ≤ 180 - φ ∧
      (∀ θ : ℝ, α ≤ θ → θ ≤ β → unitVecDeg θ ∈ unitOutwardNormals C z) ∧
      (∀ u ∈ unitOutwardNormals C z, ∃ θ ∈ Set.Icc α β, u = unitVecDeg θ) := by
  obtain ⟨a, ha_arc⟩ := ha z hz
  have hmid_ill : Illuminates C (unitVecDeg (a + φ / 2)) z :=
    (ha_arc ⟨a + φ / 2, ⟨by linarith, by linarith⟩, rfl⟩).2
  have hnorm_in_Icc : ∀ u ∈ unitOutwardNormals C z,
      ∃ ψ ∈ Set.Icc (a + φ + 90) (a + 270), u = unitVecDeg ψ := by
    intro u hu
    obtain ⟨ψ₀, _, rfl⟩ := exists_angle_unitVecDeg hu.1
    let m : ℝ := a + φ / 2 + 180
    let k : ℤ := ⌊(ψ₀ - (m - 180)) / 360⌋
    let ψ : ℝ := ψ₀ - 360 * (k : ℝ)
    have hψ_eq : unitVecDeg ψ = unitVecDeg ψ₀ := by
      have := angle_period ψ k; simpa [ψ, sub_add_cancel] using this.symm
    have hψ_lo : m - 180 ≤ ψ := by
      have := Int.floor_le ((ψ₀ - (m - 180)) / 360); dsimp [ψ, k]; linarith
    have hψ_hi : ψ < m + 180 := by
      have := Int.lt_floor_add_one ((ψ₀ - (m - 180)) / 360); dsimp [ψ, k]; linarith
    have hmid_neg : inner ℝ (unitVecDeg ψ) (unitVecDeg (a + φ / 2)) < 0 := by
      rw [hψ_eq]
      exact (illuminates_iff_forall_unitNormal_neg hC hz (unitVecDeg_norm _)).1 hmid_ill _ hu
    rw [unitVecDeg_inner] at hmid_neg
    have hψ_gt : m - 90 < ψ := by
      by_contra! hle
      have hnn := cos_deg_nonneg_of_Icc (x := ψ - (a + φ / 2)) (by dsimp [m] at *; linarith)
        (by dsimp [m] at *; linarith)
      linarith
    have hψ_lt : ψ < m + 90 := by
      by_contra! hge
      have h1 : degToRad (ψ - (a + φ / 2)) = degToRad (ψ - (a + φ / 2) - 360) + 2 * Real.pi := by
        unfold degToRad; ring
      rw [h1, Real.cos_add_two_pi] at hmid_neg
      have hnn := cos_deg_nonneg_of_Icc (x := ψ - (a + φ / 2) - 360)
        (by dsimp [m] at *; linarith) (by dsimp [m] at *; linarith)
      linarith
    have hlo : a + φ + 90 ≤ ψ := by
      by_contra! hlt
      let t := (max a (ψ - 90) + (a + φ)) / 2
      have ht1 : a < t := by
        dsimp [t]; linarith [le_max_left a (ψ - 90)]
      have ht2 : t < a + φ := by
        dsimp [t]
        have : max a (ψ - 90) < a + φ := max_lt (by linarith) (by linarith)
        linarith
      have ht_ill : Illuminates C (unitVecDeg t) z := (ha_arc ⟨t, ⟨ht1, ht2⟩, rfl⟩).2
      have hneg : inner ℝ (unitVecDeg ψ) (unitVecDeg t) < 0 := by
        rw [hψ_eq]
        exact (illuminates_iff_forall_unitNormal_neg hC hz (unitVecDeg_norm _)).1 ht_ill _ hu
      rw [unitVecDeg_inner] at hneg
      have hnn := cos_deg_nonneg_of_Icc (x := ψ - t)
        (by dsimp [t, m] at *; linarith [le_max_left a (ψ - 90)])
        (by dsimp [t]; linarith [le_max_right a (ψ - 90)])
      linarith
    have hhi : ψ ≤ a + 270 := by
      by_contra! hgt
      let t := (a + min (a + φ) (ψ - 270)) / 2
      have ht1 : a < t := by
        dsimp [t]
        have : a < min (a + φ) (ψ - 270) := lt_min (by linarith) (by linarith)
        linarith
      have ht2 : t < a + φ := by
        dsimp [t]; linarith [min_le_left (a + φ) (ψ - 270)]
      have ht_ill : Illuminates C (unitVecDeg t) z := (ha_arc ⟨t, ⟨ht1, ht2⟩, rfl⟩).2
      have hneg : inner ℝ (unitVecDeg ψ) (unitVecDeg t) < 0 := by
        rw [hψ_eq]
        exact (illuminates_iff_forall_unitNormal_neg hC hz (unitVecDeg_norm _)).1 ht_ill _ hu
      rw [unitVecDeg_inner] at hneg
      have h1 : degToRad (ψ - t) = degToRad (ψ - t - 360) + 2 * Real.pi := by
        unfold degToRad; ring
      rw [h1, Real.cos_add_two_pi] at hneg
      have hnn := cos_deg_nonneg_of_Icc (x := ψ - t - 360)
        (by dsimp [t]; linarith [min_le_right (a + φ) (ψ - 270)])
        (by dsimp [t, m] at *; linarith [min_le_left (a + φ) (ψ - 270)])
      linarith
    exact ⟨ψ, ⟨hlo, hhi⟩, hψ_eq.symm⟩
  let S : Set ℝ := {ψ ∈ Set.Icc (a + φ + 90) (a + 270) | unitVecDeg ψ ∈ unitOutwardNormals C z}
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu⟩ := unitOutwardNormals_nonempty hC hz
    obtain ⟨ψ, hψ, rfl⟩ := hnorm_in_Icc u hu
    exact ⟨ψ, hψ, hu⟩
  have hunit_cont : Continuous unitVecDeg := by
    unfold unitVecDeg degToRad
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => by fin_cases i <;> fun_prop)
  have hN_closed : IsClosed (unitOutwardNormals C z) := by
    have heq : unitOutwardNormals C z =
        {u : Euc 2 | ‖u‖ = 1} ∩ ⋂ y ∈ C, {u : Euc 2 | inner ℝ u y ≤ inner ℝ u z} := by
      ext u; simp [unitOutwardNormals]
    rw [heq]
    refine (isClosed_eq continuous_norm continuous_const).inter ?_
    exact isClosed_biInter fun y _ =>
      isClosed_le (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (hN_closed.preimage hunit_cont)
  obtain ⟨α₀, hα₀, hmin⟩ := hS_comp.exists_isMinOn hS_ne continuous_id.continuousOn
  obtain ⟨β₀, hβ₀, hmax⟩ := hS_comp.exists_isMaxOn hS_ne continuous_id.continuousOn
  have hαβ : α₀ ≤ β₀ := hmin hβ₀
  have hlen : β₀ - α₀ ≤ 180 - φ := by linarith [hα₀.1.1, hβ₀.1.2]
  have hbetween : ∀ θ : ℝ, α₀ ≤ θ → θ ≤ β₀ → unitVecDeg θ ∈ unitOutwardNormals C z := by
    intro θ h1 h2
    rcases h1.eq_or_lt with rfl | h1'
    · exact hα₀.2
    rcases h2.eq_or_lt with rfl | h2'
    · exact hβ₀.2
    obtain ⟨hc1, hc2, hc3, _, hcomb⟩ := unitVecDeg_between_comb h1' h2' (by linarith)
    set c1 := Real.sin (degToRad (β₀ - θ))
    set c2 := Real.sin (degToRad (θ - α₀))
    set c3 := Real.sin (degToRad (β₀ - α₀))
    refine ⟨unitVecDeg_norm θ, fun y hy => ?_⟩
    have hαy := hα₀.2.2 y hy
    have hβy := hβ₀.2.2 y hy
    have hαz : inner ℝ (unitVecDeg α₀) (y - z) ≤ 0 := by rw [inner_sub_right]; linarith
    have hβz : inner ℝ (unitVecDeg β₀) (y - z) ≤ 0 := by rw [inner_sub_right]; linarith
    have hin := congrArg (fun u : Euc 2 => inner ℝ u (y - z)) hcomb
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hin
    have hcz : c3 * inner ℝ (unitVecDeg θ) (y - z) ≤ 0 := by nlinarith
    have hθz : inner ℝ (unitVecDeg θ) (y - z) ≤ 0 := by nlinarith
    rw [inner_sub_right] at hθz
    linarith
  let q : ℤ := ⌊α₀ / 360⌋
  let α : ℝ := α₀ - 360 * (q : ℝ)
  let β : ℝ := β₀ - 360 * (q : ℝ)
  refine ⟨α, β, by dsimp [α, q]; linarith [Int.floor_le (α₀ / 360)],
    by dsimp [α, q]; linarith [Int.lt_floor_add_one (α₀ / 360)],
    by dsimp [α, β]; linarith, by dsimp [α, β]; linarith, ?_, ?_⟩
  · intro θ h1 h2
    have hper : unitVecDeg θ = unitVecDeg (θ + 360 * (q : ℝ)) := (angle_period θ q).symm
    rw [hper]
    exact hbetween (θ + 360 * (q : ℝ)) (by dsimp [α] at h1; linarith) (by dsimp [β] at h2; linarith)
  · intro u hu
    obtain ⟨ψ, hψ, rfl⟩ := hnorm_in_Icc u hu
    have hψS : ψ ∈ S := ⟨hψ, hu⟩
    have hloψ : α₀ ≤ ψ := hmin hψS
    have hhiψ : ψ ≤ β₀ := hmax hψS
    refine ⟨ψ - 360 * (q : ℝ), ⟨by dsimp [α]; linarith, by dsimp [β]; linarith⟩, ?_⟩
    have := angle_period (ψ - 360 * (q : ℝ)) q
    simpa [sub_add_cancel] using this

private lemma illuminates_of_normalArc {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z : Euc 2} (hz : z ∈ frontier C) {α β θ : ℝ}
    (hsub : ∀ u ∈ unitOutwardNormals C z, ∃ ψ ∈ Set.Icc α β, u = unitVecDeg ψ)
    (hθ : unitVecDeg θ ∈ openArcDeg (β + 90) (180 - (β - α))) :
    Illuminates C (unitVecDeg θ) z := by
  obtain ⟨γ, ⟨hγ1, hγ2⟩, hγeq⟩ := hθ
  rw [hγeq]
  refine (illuminates_iff_forall_unitNormal_neg hC hz (unitVecDeg_norm γ)).2 ?_
  intro u hu
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, rfl⟩ := hsub u hu
  rw [unitVecDeg_inner]
  have heq : Real.cos (degToRad (ψ - γ)) = Real.cos (degToRad (γ - ψ)) := by
    rw [show degToRad (ψ - γ) = -degToRad (γ - ψ) by unfold degToRad; ring, Real.cos_neg]
  rw [heq]
  exact cos_deg_neg_of_Ioo (by linarith) (by linarith)

private lemma normalArc_disjoint_open {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z₁ z₂ : Euc 2} (hz₁ : z₁ ∈ frontier C) (hz₂ : z₂ ∈ frontier C) (hne : z₁ ≠ z₂)
    {α₁ β₁ : ℝ} (hβ₁ : β₁ - α₁ < 180)
    (hN₁ : ∀ θ : ℝ, α₁ ≤ θ → θ ≤ β₁ → unitVecDeg θ ∈ unitOutwardNormals C z₁)
    {u : Euc 2} (hu : u ∈ unitOutwardNormals C z₂) :
    u ∉ openArcDeg α₁ (β₁ - α₁) := by
  rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
  have h2' : θ < β₁ := by linarith
  obtain ⟨hc1, hc2, hc3, _, hcomb⟩ := unitVecDeg_between_comb h1 h2' (by linarith)
  set c1 := Real.sin (degToRad (β₁ - θ))
  set c2 := Real.sin (degToRad (θ - α₁))
  set c3 := Real.sin (degToRad (β₁ - α₁))
  have hα : inner ℝ (unitVecDeg α₁) (z₂ - z₁) ≤ 0 := by
    rw [inner_sub_right]; linarith [(hN₁ α₁ le_rfl (by linarith)).2 z₂ (hC.frontier_subset hz₂)]
  have hβ : inner ℝ (unitVecDeg β₁) (z₂ - z₁) ≤ 0 := by
    rw [inner_sub_right]; linarith [(hN₁ β₁ (by linarith) le_rfl).2 z₂ (hC.frontier_subset hz₂)]
  have hθ : 0 ≤ inner ℝ (unitVecDeg θ) (z₂ - z₁) := by
    rw [inner_sub_right]; linarith [hu.2 z₁ (hC.frontier_subset hz₁)]
  have hin := congrArg (fun w : Euc 2 => inner ℝ w (z₂ - z₁)) hcomb
  simp only [inner_add_left, inner_smul_left, conj_trivial] at hin
  have hα0 : inner ℝ (unitVecDeg α₁) (z₂ - z₁) = 0 := by nlinarith
  have hβ0 : inner ℝ (unitVecDeg β₁) (z₂ - z₁) = 0 := by nlinarith
  have hz_eq : z₂ = z₁ := vec_eq_of_inner_unitVecDeg (θ₁ := α₁) (θ₂ := β₁)
    (by linarith) (by linarith)
    (by rw [inner_sub_right] at hα0; linarith)
    (by rw [inner_sub_right] at hβ0; linarith)
  exact hne hz_eq.symm

private lemma openArc_Ico_volume {a b : ℝ} (ha0 : 0 ≤ a) (ha360 : a < 360)
    (hab : a ≤ b) (hblen : b - a ≤ 180) :
    MeasurableSet ({θ ∈ Set.Ico (0 : ℝ) 360 | unitVecDeg θ ∈ openArcDeg a (b - a)}) ∧
    volume ({θ ∈ Set.Ico (0 : ℝ) 360 | unitVecDeg θ ∈ openArcDeg a (b - a)}) =
      ENNReal.ofReal (b - a) := by
  by_cases hb : b ≤ 360
  · have heq : {θ ∈ Set.Ico (0 : ℝ) 360 | unitVecDeg θ ∈ openArcDeg a (b - a)} = Set.Ioo a b := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hθ0, hθ360⟩, ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩⟩
        have hψ2' : ψ < b := by linarith
        rcases lt_trichotomy θ ψ with h | rfl | h
        · exfalso; exact angle_ne h (by linarith) hψeq
        · exact ⟨hψ1, hψ2'⟩
        · exfalso; exact angle_ne h (by linarith) hψeq.symm
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨θ, ⟨h1, by linarith⟩, rfl⟩⟩
    rw [heq]
    exact ⟨measurableSet_Ioo, Real.volume_Ioo⟩
  · push Not at hb
    have heq : {θ ∈ Set.Ico (0 : ℝ) 360 | unitVecDeg θ ∈ openArcDeg a (b - a)} =
        Set.Ioo a 360 ∪ Set.Ico 0 (b - 360) := by
      ext θ; simp only [Set.mem_setOf_eq, Set.mem_Ico, Set.mem_union, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨hθ0, hθ360⟩, ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩⟩
        have hψ2' : ψ < b := by linarith
        by_cases hψ360 : ψ < 360
        · left
          rcases lt_trichotomy θ ψ with h | rfl | h
          · exfalso; exact angle_ne h (by linarith) hψeq
          · exact ⟨hψ1, hψ360⟩
          · exfalso; exact angle_ne h (by linarith) hψeq.symm
        · right
          push Not at hψ360
          have hper : unitVecDeg (ψ - 360) = unitVecDeg θ := by
            rw [hψeq]; have := angle_period (ψ - 360) 1; simpa using this.symm
          rcases lt_trichotomy (ψ - 360) θ with h | h | h
          · exfalso; exact angle_ne h (by linarith) hper
          · exact ⟨hθ0, by linarith⟩
          · exfalso; exact angle_ne h (by linarith) hper.symm
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨⟨by linarith, h2⟩, ⟨θ, ⟨h1, by linarith⟩, rfl⟩⟩
        · refine ⟨⟨h1, by linarith⟩, ⟨θ + 360, ⟨by linarith, by linarith⟩, ?_⟩⟩
          exact (unitVecDeg_periodic θ).symm
    rw [heq]
    have hdis : Disjoint (Set.Ioo a 360) (Set.Ico (0 : ℝ) (b - 360)) := by
      rw [Set.disjoint_left]; rintro x ⟨hx1, _⟩ ⟨_, hx2⟩; linarith
    refine ⟨measurableSet_Ioo.union measurableSet_Ico, ?_⟩
    rw [measure_union hdis measurableSet_Ico, Real.volume_Ioo, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring

private lemma recorded_arcs {C : Set (Euc 2)} {φ T : ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 90) (hT : 72 < T)
    (hC : IsConvexBody C) (ha : HasMinLightAngle C φ) :
    ∃ (r : ℕ) (_ : r ≤ 4) (α β : Fin r → ℝ),
      (∀ i, 0 ≤ α i ∧ α i < 360 ∧ T ≤ β i - α i ∧ β i - α i ≤ 180 - φ) ∧
      (∀ i j : Fin r, i < j → β i ≤ α j) ∧
      (∀ hr : 0 < r, β ⟨r - 1, by omega⟩ ≤ α ⟨0, hr⟩ + 360) ∧
      ∀ z ∈ frontier C,
        (∃ i : Fin r, ∀ θ : ℝ,
          unitVecDeg θ ∈ openArcDeg (β i + 90) (180 - (β i - α i)) →
            Illuminates C (unitVecDeg θ) z) ∨
        (∃ a b : ℝ, 0 ≤ b - a ∧ b - a < T ∧
          (∀ θ : ℝ, unitVecDeg θ ∈ openArcDeg (b + 90) (180 - (b - a)) →
            Illuminates C (unitVecDeg θ) z) ∧
          (∀ i : Fin r, ∀ θ ∈ Set.Icc a b,
            unitVecDeg θ ∉ openArcDeg (α i) (β i - α i))) := by
  have hex : ∀ z : {z // z ∈ frontier C},
      ∃ α β : ℝ, 0 ≤ α ∧ α < 360 ∧ 0 ≤ β - α ∧ β - α ≤ 180 - φ ∧
        (∀ θ : ℝ, α ≤ θ → θ ≤ β → unitVecDeg θ ∈ unitOutwardNormals C z.1) ∧
        (∀ u ∈ unitOutwardNormals C z.1, ∃ θ ∈ Set.Icc α β, u = unitVecDeg θ) :=
    fun z => exists_normalArc hφ hφ' hC ha z.2
  choose αz βz hα0 hα360 hlen0 hlen180 hN_in hN_sub using hex
  let R : Set {z // z ∈ frontier C} := {z | T ≤ βz z - αz z}
  let A : {z // z ∈ frontier C} → Set ℝ :=
    fun z => {θ ∈ Set.Ico (0 : ℝ) 360 | unitVecDeg θ ∈ openArcDeg (αz z) (βz z - αz z)}
  have hA_disj : ∀ z₁ z₂ : {z // z ∈ frontier C}, z₁ ≠ z₂ → Disjoint (A z₁) (A z₂) := by
    intro z₁ z₂ hne
    rw [Set.disjoint_left]
    rintro θ ⟨_, hθ1⟩ ⟨_, hθ2⟩
    rcases hθ2 with ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
    have hmem : unitVecDeg ψ ∈ unitOutwardNormals C z₂.1 :=
      hN_in z₂ ψ hψ1.le (by linarith)
    exact normalArc_disjoint_open hC z₁.2 z₂.2 (fun h => hne (Subtype.ext h))
      (by linarith [hlen180 z₁]) (hN_in z₁) hmem (hψeq ▸ hθ1)
  have hcard_le4 : ∀ F : Finset {z // z ∈ frontier C}, (∀ z ∈ F, z ∈ R) → F.card ≤ 4 := by
    intro F hF
    have hdisj : PairwiseDisjoint (F : Set {z // z ∈ frontier C}) A :=
      fun z₁ _ z₂ _ hne => hA_disj z₁ z₂ hne
    have hmeas : ∀ z ∈ F, MeasurableSet (A z) := fun z _ =>
      (openArc_Ico_volume (hα0 z) (hα360 z) (by linarith [hlen0 z]) (by linarith [hlen180 z])).1
    have hvol_z : ∀ z ∈ F, ENNReal.ofReal T ≤ volume (A z) := fun z hz => by
      rw [(openArc_Ico_volume (hα0 z) (hα360 z) (by linarith [hlen0 z]) (by linarith [hlen180 z])).2]
      exact ENNReal.ofReal_le_ofReal (hF z hz)
    have hsub : (⋃ z ∈ F, A z) ⊆ Set.Ico (0 : ℝ) 360 := by
      intro θ hθ
      obtain ⟨z, _, hz⟩ := Set.mem_iUnion₂.mp hθ
      exact hz.1
    have hle : ENNReal.ofReal ((F.card : ℝ) * T) ≤ volume (Set.Ico (0 : ℝ) 360) := by
      calc ENNReal.ofReal ((F.card : ℝ) * T)
          = ∑ _z ∈ F, ENNReal.ofReal T := by
            rw [Finset.sum_const, nsmul_eq_mul,
              ENNReal.ofReal_mul (by positivity : 0 ≤ (F.card : ℝ)), ENNReal.ofReal_natCast]
        _ ≤ ∑ z ∈ F, volume (A z) := Finset.sum_le_sum hvol_z
        _ = volume (⋃ z ∈ F, A z) := (measure_biUnion_finset hdisj hmeas).symm
        _ ≤ volume (Set.Ico (0 : ℝ) 360) := measure_mono hsub
    rw [Real.volume_Ico, sub_zero] at hle
    have hreal := ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 360) |>.mp hle
    have hlt5 : (F.card : ℝ) < 5 := by nlinarith
    exact_mod_cast (show F.card < 5 by exact_mod_cast hlt5) |> Nat.le_of_lt_succ
  have hR_fin : R.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 5
    have hle := hcard_le4 F (fun z hz => hFsub hz)
    omega
  let RF : Finset {z // z ∈ frontier C} := hR_fin.toFinset
  have hRF_mem : ∀ z, z ∈ RF ↔ z ∈ R := fun z => hR_fin.mem_toFinset
  have hRF_le : RF.card ≤ 4 := hcard_le4 RF (fun z hz => (hRF_mem z).mp hz)
  have hα_inj : Set.InjOn αz (RF : Set {z // z ∈ frontier C}) := by
    intro z₁ hz₁ z₂ hz₂ heq
    by_contra hne
    have h1 : T ≤ βz z₁ - αz z₁ := (hRF_mem z₁).mp hz₁
    have h2 : T ≤ βz z₂ - αz z₂ := (hRF_mem z₂).mp hz₂
    have hmid : unitVecDeg (αz z₁ + T / 2) ∈ unitOutwardNormals C z₂.1 :=
      hN_in z₂ (αz z₁ + T / 2) (by linarith) (by linarith)
    exact normalArc_disjoint_open hC z₁.2 z₂.2 (fun h => hne (Subtype.ext h))
      (by linarith [hlen180 z₁]) (hN_in z₁) hmid
      ⟨αz z₁ + T / 2, ⟨by linarith, by linarith⟩, rfl⟩
  let Sα : Finset ℝ := RF.image αz
  have hSα_card : Sα.card = RF.card := Finset.card_image_of_injOn hα_inj
  let r := RF.card
  let e : Fin r ↪o ℝ := Sα.orderEmbOfFin hSα_card
  have hex_z : ∀ i : Fin r, ∃ z ∈ RF, αz z = e i := by
    intro i
    have hmem : e i ∈ Sα := Sα.orderEmbOfFin_mem hSα_card i
    exact Finset.mem_image.mp hmem
  choose zf hzf_mem hzf_eq using hex_z
  have hzf_inj : Function.Injective zf := by
    intro i j hij
    exact e.injective ((hzf_eq i).symm.trans ((congrArg αz hij).trans (hzf_eq j)))
  let α : Fin r → ℝ := fun i => αz (zf i)
  let β : Fin r → ℝ := fun i => βz (zf i)
  have hα_mono : StrictMono α := fun i j hij => by
    change αz (zf i) < αz (zf j); rw [hzf_eq i, hzf_eq j]; exact e.strictMono hij
  have hβ_le_α : ∀ i j : Fin r, i < j → β i ≤ α j := by
    intro i j hij
    by_contra! hgt
    have hne : zf i ≠ zf j := fun h => (ne_of_lt hij) (hzf_inj h)
    have hu : unitVecDeg (α j) ∈ unitOutwardNormals C (zf j).1 :=
      hN_in (zf j) (α j) le_rfl (by linarith [hlen0 (zf j)])
    exact normalArc_disjoint_open hC (zf i).2 (zf j).2 (fun h => hne (Subtype.ext h))
      (by linarith [hlen180 (zf i)]) (hN_in (zf i)) hu
      ⟨α j, ⟨hα_mono hij, by linarith⟩, rfl⟩
  have hwrap : ∀ hr : 0 < r, β ⟨r - 1, by omega⟩ ≤ α ⟨0, hr⟩ + 360 := by
    intro hr
    let iLast : Fin r := ⟨r - 1, by omega⟩
    let iFirst : Fin r := ⟨0, hr⟩
    show β iLast ≤ α iFirst + 360
    by_cases hr1 : r = 1
    · have heq : iLast = iFirst := Fin.ext (show r - 1 = 0 by omega)
      rw [heq]; linarith [hlen180 (zf iFirst)]
    · by_contra! hgt
      have hlt : iFirst < iLast := Fin.mk_lt_mk.mpr (show 0 < r - 1 by omega)
      have hne : zf iLast ≠ zf iFirst := fun h => (ne_of_lt hlt).symm (hzf_inj h)
      have hu : unitVecDeg (α iFirst + 360) ∈ unitOutwardNormals C (zf iFirst).1 := by
        rw [unitVecDeg_periodic]
        exact hN_in (zf iFirst) (α iFirst) le_rfl (by linarith [hlen0 (zf iFirst)])
      have hlt' : α iLast < α iFirst + 360 := by
        linarith [hα0 (zf iFirst), hα360 (zf iLast)]
      exact normalArc_disjoint_open hC (zf iLast).2 (zf iFirst).2
        (fun h => hne (Subtype.ext h))
        (by linarith [hlen180 (zf iLast)])
        (hN_in (zf iLast)) hu
        ⟨α iFirst + 360, ⟨hlt', by linarith⟩, rfl⟩
  refine ⟨r, hRF_le, α, β, fun i => ⟨hα0 (zf i), hα360 (zf i), (hRF_mem (zf i)).mp (hzf_mem i),
    hlen180 (zf i)⟩, hβ_le_α, hwrap, ?_⟩
  intro z hz
  let zs : {z // z ∈ frontier C} := ⟨z, hz⟩
  by_cases hmem : zs ∈ RF
  · left
    have hαmem : αz zs ∈ Sα := Finset.mem_image_of_mem αz hmem
    have hrange : Set.range e = (Sα : Set ℝ) := Sα.range_orderEmbOfFin hSα_card
    obtain ⟨i, hi⟩ := hrange.symm ▸ Finset.mem_coe.mpr hαmem
    have hzeq : zf i = zs := hα_inj (hzf_mem i) hmem ((hzf_eq i).trans hi)
    refine ⟨i, fun θ hθ => ?_⟩
    exact illuminates_of_normalArc hC hz (by
      intro u hu
      have hsub := hN_sub (zf i) u (by rwa [hzeq])
      exact hsub) hθ
  · right
    have hlt : βz zs - αz zs < T := by
      by_contra! hge
      exact hmem ((hRF_mem zs).mpr hge)
    refine ⟨αz zs, βz zs, hlen0 zs, hlt,
      fun θ hθ => illuminates_of_normalArc hC hz (hN_sub zs) hθ, ?_⟩
    intro i θ hθ
    have hne : zf i ≠ zs := fun h => hmem (h ▸ hzf_mem i)
    exact normalArc_disjoint_open hC (zf i).2 hz (fun h => hne (Subtype.ext h))
      (by linarith [hlen180 (zf i)]) (hN_in (zf i)) (hN_in zs θ hθ.1 hθ.2)

private lemma four_list_hits_of_max_gap {t : Fin 4 → ℝ}
    (h01 : t 0 < t 1) (h12 : t 1 < t 2) (h23 : t 2 < t 3) (h30 : t 3 < t 0 + 360)
    {len : ℝ}
    (hg0 : t 1 - t 0 < len) (hg1 : t 2 - t 1 < len)
    (hg2 : t 3 - t 2 < len) (hg3 : t 0 + 360 - t 3 < len)
    (a : ℝ) :
    ∃ i : Fin 4, unitVecDeg (t i) ∈ openArcDeg a len := by
  let k : ℤ := ⌊(a - t 0) / 360⌋
  let a' : ℝ := a - 360 * (k : ℝ)
  have ha0 : t 0 ≤ a' := by dsimp [a', k]; linarith [Int.floor_le ((a - t 0) / 360)]
  have ha360 : a' < t 0 + 360 := by dsimp [a', k]; linarith [Int.lt_floor_add_one ((a - t 0) / 360)]
  have hsh : openArcDeg a' len = openArcDeg a len := by
    have := openArcDeg_shift a' len k
    simpa [a', sub_add_cancel] using this.symm
  rw [← hsh]
  by_cases h1 : a' < t 1
  · exact ⟨1, t 1, ⟨h1, by linarith⟩, rfl⟩
  by_cases h2 : a' < t 2
  · exact ⟨2, t 2, ⟨h2, by linarith⟩, rfl⟩
  by_cases h3 : a' < t 3
  · exact ⟨3, t 3, ⟨h3, by linarith⟩, rfl⟩
  exact ⟨0, t 0 + 360, ⟨ha360, by linarith⟩, (unitVecDeg_periodic (t 0)).symm⟩

private lemma four_list_missed_in_gap {t : Fin 4 → ℝ}
    (h01 : t 0 < t 1) (h12 : t 1 < t 2) (h23 : t 2 < t 3) (h30 : t 3 < t 0 + 360)
    {η s : ℝ} (hη : 0 < η) (hη90 : η < 90)
    (hs : IsMissedStartGain (Finset.univ.image fun i : Fin 4 => unitVecDeg (t i)) η s) :
    ∃ (k : ℤ),
      let s' := s + 360 * (k : ℝ)
      (t 0 ≤ s' ∧ s' < t 1 - (90 - η)) ∨
      (t 1 ≤ s' ∧ s' < t 2 - (90 - η)) ∨
      (t 2 ≤ s' ∧ s' < t 3 - (90 - η)) ∨
      (t 3 ≤ s' ∧ s' < t 0 + 360 - (90 - η)) := by
  let L : Finset (Euc 2) := Finset.univ.image fun i : Fin 4 => unitVecDeg (t i)
  obtain ⟨δ, hδ, hdis⟩ := hs
  let k : ℤ := -⌊(s - t 0) / 360⌋
  let s' : ℝ := s + 360 * (k : ℝ)
  have hs0 : t 0 ≤ s' := by
    dsimp [s', k]; push_cast; linarith [Int.floor_le ((s - t 0) / 360)]
  have hs360 : s' < t 0 + 360 := by
    dsimp [s', k]; push_cast; linarith [Int.lt_floor_add_one ((s - t 0) / 360)]
  have hdis' : Disjoint (L : Set (Euc 2)) (openArcDeg s' (90 - η + δ)) := by
    rwa [show openArcDeg s' (90 - η + δ) = openArcDeg s (90 - η + δ) from
      openArcDeg_shift s (90 - η + δ) k]
  refine ⟨k, ?_⟩
  change (t 0 ≤ s' ∧ s' < t 1 - (90 - η)) ∨ (t 1 ≤ s' ∧ s' < t 2 - (90 - η)) ∨
    (t 2 ≤ s' ∧ s' < t 3 - (90 - η)) ∨ (t 3 ≤ s' ∧ s' < t 0 + 360 - (90 - η))
  by_cases h1 : s' < t 1
  · left; refine ⟨hs0, ?_⟩
    by_contra! hge
    exact Set.disjoint_left.mp hdis' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 1)))
      ⟨t 1, ⟨h1, by linarith⟩, rfl⟩
  by_cases h2 : s' < t 2
  · right; left; refine ⟨not_lt.mp h1, ?_⟩
    by_contra! hge
    exact Set.disjoint_left.mp hdis' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 2)))
      ⟨t 2, ⟨h2, by linarith⟩, rfl⟩
  by_cases h3 : s' < t 3
  · right; right; left; refine ⟨not_lt.mp h2, ?_⟩
    by_contra! hge
    exact Set.disjoint_left.mp hdis' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 3)))
      ⟨t 3, ⟨h3, by linarith⟩, rfl⟩
  · right; right; right; refine ⟨not_lt.mp h3, ?_⟩
    by_contra! hge
    exact Set.disjoint_left.mp hdis' (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ 0)))
      ⟨t 0 + 360, ⟨hs360, by linarith⟩, (unitVecDeg_periodic (t 0)).symm⟩

private lemma bands_shift_360 {d w : ℝ} {N : ℕ} (hN : (N : ℝ) * d = 360)
    (x : ℝ) (k : ℤ) : x + 360 * (k : ℝ) ∈ bands d w ↔ x ∈ bands d w := by
  have hper := (bands_circle (w := w) hN).2
  have hp : Function.Periodic (fun t : ℝ => t ∈ bands d w) 360 := fun t => propext (hper t)
  have he := hp.zsmul k x
  rw [zsmul_eq_mul, mul_comm (k : ℝ) 360] at he
  exact Iff.of_eq he

private lemma shifted_cross_serves {C : Set (Euc 2)} {r : ℕ} {α β : Fin r → ℝ} {τ a : ℝ}
    (hτ : 0 < τ) (hτ10 : τ < 10)
    (hcover : ∀ z ∈ frontier C,
      (∃ i : Fin r, ∀ θ : ℝ,
        unitVecDeg θ ∈ openArcDeg (β i + 90) (180 - (β i - α i)) →
          Illuminates C (unitVecDeg θ) z) ∨
      (∃ az bz : ℝ, 0 ≤ bz - az ∧ bz - az < 90 - 6 * τ ∧
        (∀ θ : ℝ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) →
          Illuminates C (unitVecDeg θ) z) ∧
        (∀ i : Fin r, ∀ θ ∈ Set.Icc az bz,
          unitVecDeg θ ∉ openArcDeg (α i) (β i - α i))))
    (havoid : ∀ i : Fin r, ∀ n : ℤ,
      ¬ (α i - 3 * τ + (n : ℝ) * 90 ≤ a ∧ a ≤ β i - 90 + 3 * τ + (n : ℝ) * 90)) :
    let t : Fin 4 → ℝ := ![a - 3 * τ, a + 90 + 3 * τ, a + 180 + τ, a + 270 - τ]
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    IsFourUnitIllum C L ∧
    ∀ s : ℝ, IsMissedStartGain L τ s →
      ∃ k : ℤ, a - 3 * τ ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < a + 4 * τ := by
  intro t L
  have h01 : t 0 < t 1 := by simp [t]; linarith
  have h12 : t 1 < t 2 := by simp [t]; linarith
  have h23 : t 2 < t 3 := by simp [t]; linarith
  have h30 : t 3 < t 0 + 360 := by simp [t]; linarith
  refine ⟨⟨(Finset.card_image_le).trans (by simp), fun u hu => ?_, fun z hz => ?_⟩, fun s hs => ?_⟩
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact unitVecDeg_norm _
  · rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, _, hlt, hserve, _⟩
    · let n : ℤ := ⌊(β i + 90 + 3 * τ - a) / 90⌋ + 1
      have h1 : β i + 90 + 3 * τ < a + (n : ℝ) * 90 := by
        dsimp [n]; push_cast; linarith [Int.lt_floor_add_one ((β i + 90 + 3 * τ - a) / 90)]
      have hle : a + (n : ℝ) * 90 ≤ β i + 180 + 3 * τ := by
        dsimp [n]; push_cast; linarith [Int.floor_le ((β i + 90 + 3 * τ - a) / 90)]
      have h2 : a + (n : ℝ) * 90 < α i + 270 - 3 * τ := by
        by_contra! hge
        exact havoid i (3 - n) ⟨by push_cast; linarith, by push_cast; linarith⟩
      let m : ℕ := (n % 4).toNat
      have hm4 : m < 4 := by
        have := Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0)
        have := Int.emod_lt_of_pos n (by norm_num : (0 : ℤ) < 4)
        omega
      have hm_eq : (m : ℤ) = n % 4 := Int.toNat_of_nonneg (Int.emod_nonneg n (by norm_num : (4 : ℤ) ≠ 0))
      let qn : ℤ := n / 4
      have hn_eq : n = 4 * qn + (m : ℤ) := by rw [hm_eq]; exact (Int.mul_ediv_add_emod n 4).symm
      let jm : Fin 4 := ⟨m, hm4⟩
      have htm_all : ∀ j : Fin 4, |t j - (a + 90 * (j.val : ℝ))| ≤ 3 * τ := by
        intro j
        fin_cases j
        · simp [t]; rw [abs_le]; constructor <;> linarith
        · simp [t]; rw [abs_le]; constructor <;> linarith
        · simp [t]; rw [abs_le]; constructor <;> linarith
        · simp [t]; rw [abs_le]; constructor <;> linarith
      have htm_close : |t jm - (a + 90 * (m : ℝ))| ≤ 3 * τ := htm_all jm
      have hshift : t jm + 360 * (qn : ℝ) - (a + (n : ℝ) * 90) = t jm - (a + 90 * (m : ℝ)) := by
        rw [hn_eq]; push_cast; ring
      rw [abs_le] at htm_close
      have hmem : unitVecDeg (t jm) ∈ openArcDeg (β i + 90) (180 - (β i - α i)) := by
        refine ⟨t jm + 360 * (qn : ℝ), ⟨by linarith, by linarith⟩, (angle_period (t jm) qn).symm⟩
      exact ⟨unitVecDeg (t jm), Finset.mem_image_of_mem _ (Finset.mem_univ jm), hi _ hmem⟩
    · obtain ⟨j, hj⟩ := four_list_hits_of_max_gap h01 h12 h23 h30
        (len := 180 - (bz - az))
        (by simp [t]; linarith) (by simp [t]; linarith)
        (by simp [t]; linarith) (by simp [t]; linarith) (bz + 90)
      exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hserve _ hj⟩
  · obtain ⟨k, hk⟩ := four_list_missed_in_gap h01 h12 h23 h30 hτ (by linarith) hs
    rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, by simp [t] at h1; linarith, by simp [t] at h2; linarith⟩
    · exfalso; simp [t] at h1 h2; linarith
    · exfalso; simp [t] at h1 h2; linarith
    · exfalso; simp [t] at h1 h2; linarith

private lemma arc_avoiding_two {α₀ β₀ α₁ β₁ a b : ℝ}
    (h0 : α₀ < β₀) (h01 : β₀ ≤ α₁) (h1 : α₁ < β₁) (h10 : β₁ ≤ α₀ + 360)
    (hab : a ≤ b)
    (havoid0 : ∀ θ ∈ Set.Icc a b, unitVecDeg θ ∉ openArcDeg α₀ (β₀ - α₀))
    (havoid1 : ∀ θ ∈ Set.Icc a b, unitVecDeg θ ∉ openArcDeg α₁ (β₁ - α₁)) :
    ∃ k : ℤ,
      (β₀ ≤ a + 360 * (k : ℝ) ∧ b + 360 * (k : ℝ) ≤ α₁) ∨
      (β₁ ≤ a + 360 * (k : ℝ) ∧ b + 360 * (k : ℝ) ≤ α₀ + 360) := by
  let k : ℤ := -⌊(a - α₀) / 360⌋
  let a' := a + 360 * (k : ℝ)
  let b' := b + 360 * (k : ℝ)
  have ha0 : α₀ ≤ a' := by dsimp [a', k]; push_cast; linarith [Int.floor_le ((a - α₀) / 360)]
  have ha360 : a' < α₀ + 360 := by
    dsimp [a', k]; push_cast; linarith [Int.lt_floor_add_one ((a - α₀) / 360)]
  have hab' : a' ≤ b' := by dsimp [a', b']; linarith
  have hav0' : ∀ θ ∈ Set.Icc a' b', unitVecDeg θ ∉ openArcDeg α₀ (β₀ - α₀) := by
    intro θ hθ
    have hθ' : θ - 360 * (k : ℝ) ∈ Set.Icc a b :=
      ⟨by dsimp [a'] at hθ; linarith [hθ.1], by dsimp [b'] at hθ; linarith [hθ.2]⟩
    have hper : unitVecDeg θ = unitVecDeg (θ - 360 * (k : ℝ)) := by
      have := angle_period (θ - 360 * (k : ℝ)) k; simpa [sub_add_cancel] using this
    rw [hper]; exact havoid0 _ hθ'
  have hav1' : ∀ θ ∈ Set.Icc a' b', unitVecDeg θ ∉ openArcDeg α₁ (β₁ - α₁) := by
    intro θ hθ
    have hθ' : θ - 360 * (k : ℝ) ∈ Set.Icc a b :=
      ⟨by dsimp [a'] at hθ; linarith [hθ.1], by dsimp [b'] at hθ; linarith [hθ.2]⟩
    have hper : unitVecDeg θ = unitVecDeg (θ - 360 * (k : ℝ)) := by
      have := angle_period (θ - 360 * (k : ℝ)) k; simpa [sub_add_cancel] using this
    rw [hper]; exact havoid1 _ hθ'
  have hnot0 : ¬ (α₀ < a' ∧ a' < β₀) := fun ⟨h1', h2'⟩ =>
    hav0' a' ⟨le_rfl, hab'⟩ ⟨a', ⟨h1', by linarith⟩, rfl⟩
  have hnot1 : ¬ (α₁ < a' ∧ a' < β₁) := fun ⟨h1', h2'⟩ =>
    hav1' a' ⟨le_rfl, hab'⟩ ⟨a', ⟨h1', by linarith⟩, rfl⟩
  by_cases ha_eq : a' = α₀
  · have hb_eq : b' = α₀ := by
      by_contra hne
      have hlt : α₀ < b' := lt_of_le_of_ne (ha_eq ▸ hab') (Ne.symm hne)
      let m := (α₀ + min b' β₀) / 2
      have hm1 : α₀ < m := by dsimp [m]; linarith [lt_min hlt h0]
      have hm2 : m < min b' β₀ := by dsimp [m]; linarith [lt_min hlt h0]
      exact hav0' m ⟨by linarith, le_trans hm2.le (min_le_left _ _)⟩
        ⟨m, ⟨hm1, by linarith [min_le_right b' β₀]⟩, rfl⟩
    refine ⟨k + 1, Or.inr ⟨by push_cast; dsimp [a'] at ha_eq; linarith,
      by push_cast; dsimp [b'] at hb_eq; linarith⟩⟩
  have ha_ge : β₀ ≤ a' := by
    have : α₀ < a' := lt_of_le_of_ne ha0 (Ne.symm ha_eq)
    by_contra! hlt
    exact hnot0 ⟨this, hlt⟩
  by_cases ha_le1 : a' ≤ α₁
  · refine ⟨k, Or.inl ⟨ha_ge, ?_⟩⟩
    by_contra! hgt
    let m := (α₁ + min b' β₁) / 2
    have hm1 : α₁ < m := by dsimp [m]; linarith [lt_min hgt h1]
    have hm2 : m < min b' β₁ := by dsimp [m]; linarith [lt_min hgt h1]
    exact hav1' m ⟨by linarith, le_trans hm2.le (min_le_left _ _)⟩
      ⟨m, ⟨hm1, by linarith [min_le_right b' β₁]⟩, rfl⟩
  · have ha_ge1 : β₁ ≤ a' := by
      push Not at ha_le1
      by_contra! hlt
      exact hnot1 ⟨ha_le1, hlt⟩
    refine ⟨k, Or.inr ⟨ha_ge1, ?_⟩⟩
    by_contra! hgt
    let m := (α₀ + 360 + min b' (β₀ + 360)) / 2
    have hm1 : α₀ + 360 < m := by dsimp [m]; linarith [lt_min hgt (show α₀ + 360 < β₀ + 360 by linarith)]
    have hm2 : m < min b' (β₀ + 360) := by
      dsimp [m]; linarith [lt_min hgt (show α₀ + 360 < β₀ + 360 by linarith)]
    exact hav0' m ⟨by linarith, le_trans hm2.le (min_le_left _ _)⟩
      ⟨m - 360, ⟨by linarith, by linarith [min_le_right b' (β₀ + 360)]⟩,
        (angle_period (m - 360) 1 |> fun h => by simpa [sub_add_cancel] using h)⟩

private lemma arc_avoiding_three {α₀ β₀ α₁ β₁ α₂ β₂ a b : ℝ}
    (h0 : α₀ < β₀) (h01 : β₀ ≤ α₁) (h1 : α₁ < β₁) (h12 : β₁ ≤ α₂)
    (h2 : α₂ < β₂) (h20 : β₂ ≤ α₀ + 360) (hab : a ≤ b)
    (havoid0 : ∀ θ ∈ Set.Icc a b, unitVecDeg θ ∉ openArcDeg α₀ (β₀ - α₀))
    (havoid1 : ∀ θ ∈ Set.Icc a b, unitVecDeg θ ∉ openArcDeg α₁ (β₁ - α₁))
    (havoid2 : ∀ θ ∈ Set.Icc a b, unitVecDeg θ ∉ openArcDeg α₂ (β₂ - α₂)) :
    b - a ≤ max (α₁ - β₀) (max (α₂ - β₁) (α₀ + 360 - β₂)) := by
  obtain ⟨k, h12' | h20'⟩ := arc_avoiding_two h0 h01 h1 (by linarith) hab havoid0 havoid1
  · exact le_trans (by linarith) (le_max_left _ _)
  · let a' := a + 360 * (k : ℝ)
    let b' := b + 360 * (k : ℝ)
    have hav2' : ∀ θ ∈ Set.Icc a' b', unitVecDeg θ ∉ openArcDeg α₂ (β₂ - α₂) := by
      intro θ hθ
      have hθ' : θ - 360 * (k : ℝ) ∈ Set.Icc a b :=
        ⟨by dsimp [a'] at hθ; linarith [hθ.1], by dsimp [b'] at hθ; linarith [hθ.2]⟩
      have hper : unitVecDeg θ = unitVecDeg (θ - 360 * (k : ℝ)) := by
        have := angle_period (θ - 360 * (k : ℝ)) k; simpa [sub_add_cancel] using this
      rw [hper]; exact havoid2 _ hθ'
    by_cases ha2 : a' ≤ α₂
    · have hb2 : b' ≤ α₂ := by
        by_contra! hgt
        let m := (α₂ + min b' β₂) / 2
        have hm1 : α₂ < m := by dsimp [m]; linarith [lt_min hgt h2]
        have hm2 : m < min b' β₂ := by dsimp [m]; linarith [lt_min hgt h2]
        exact hav2' m ⟨by linarith, le_trans hm2.le (min_le_left _ _)⟩
          ⟨m, ⟨hm1, by linarith [min_le_right b' β₂]⟩, rfl⟩
      have hba : b - a ≤ α₂ - β₁ := by dsimp [a', b'] at h20' hb2; linarith
      exact le_trans hba (le_trans (le_max_left _ _) (le_max_right _ _))
    · push Not at ha2
      have ha_ge2 : β₂ ≤ a' := by
        by_contra! hlt
        exact hav2' a' ⟨le_rfl, by dsimp [a', b']; linarith⟩ ⟨a', ⟨ha2, by linarith⟩, rfl⟩
      have hba : b - a ≤ α₀ + 360 - β₂ := by dsimp [a', b'] at h20' ha_ge2; linarith
      exact le_trans hba (le_trans (le_max_right _ _) (le_max_right _ _))

private lemma junction_serves {C : Set (Euc 2)} {α₀ β₀ α₁ β₁ α₂ β₂ σ η : ℝ}
    (hσ : 0 < σ) (hη : 0 < η) (hησ : η < σ) (hσ10 : σ < 10)
    (h0 : α₀ < β₀) (h01 : β₀ ≤ α₁) (h1 : α₁ < β₁) (h12 : β₁ ≤ α₂)
    (h2 : α₂ < β₂) (h20 : β₂ ≤ α₀ + 360)
    (hg0 : (α₁ - β₀) / 2 < σ)
    (harc0 : σ + (α₁ - β₀) / 2 < 180 - (β₀ - α₀))
    (harc1 : σ + (α₁ - β₀) / 2 < 180 - (β₁ - α₁))
    (harc2L : 2 * σ < (β₀ - α₀ - 90) + (α₀ + 360 - β₂) + (α₁ - β₀) / 2)
    (harc2R : 2 * σ < (β₁ - α₁ - 90) + (α₂ - β₁) + (α₁ - β₀) / 2)
    (hmax0 : α₁ - β₀ < 90 - 3 * σ)
    (hmax1 : α₂ - β₁ < 90 - 3 * σ)
    (hmax2 : α₀ + 360 - β₂ < 90 - 3 * σ)
    (hcover : ∀ z ∈ frontier C,
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β₀ + 90) (180 - (β₀ - α₀)) → Illuminates C (unitVecDeg θ) z) ∨
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β₁ + 90) (180 - (β₁ - α₁)) → Illuminates C (unitVecDeg θ) z) ∨
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β₂ + 90) (180 - (β₂ - α₂)) → Illuminates C (unitVecDeg θ) z) ∨
      (∃ az bz : ℝ, az ≤ bz ∧
        (∀ θ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) → Illuminates C (unitVecDeg θ) z) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg α₀ (β₀ - α₀)) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg α₁ (β₁ - α₁)) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg α₂ (β₂ - α₂)))) :
    let s := (β₀ + α₁) / 2
    (∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
      ∀ x : ℝ, IsMissedStartGain L η x →
        ∃ k : ℤ, s - 2 * σ ≤ x + 360 * (k : ℝ) ∧ x + 360 * (k : ℝ) < s + σ + η) ∧
    (∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
      ∀ x : ℝ, IsMissedStartGain L η x →
        ∃ k : ℤ, s - 90 - σ ≤ x + 360 * (k : ℝ) ∧ x + 360 * (k : ℝ) < s - 90 + 2 * σ + η) := by
  intro s
  constructor
  · let t : Fin 4 → ℝ := ![s - 2 * σ, s + 90 + σ, s + 180, s + 270 - σ]
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    have h01' : t 0 < t 1 := by simp [t]; linarith
    have h12' : t 1 < t 2 := by simp [t]; linarith
    have h23' : t 2 < t 3 := by simp [t]; linarith
    have h30' : t 3 < t 0 + 360 := by simp [t]; linarith
    refine ⟨L, ⟨(Finset.card_image_le).trans (by simp), fun u hu => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact unitVecDeg_norm _
    · rcases hcover z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hserve, hav0, hav1, hav2⟩
      · exact ⟨unitVecDeg (t 1), Finset.mem_image_of_mem _ (Finset.mem_univ 1),
          hz0 _ ⟨t 1, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩, rfl⟩⟩
      · exact ⟨unitVecDeg (t 3), Finset.mem_image_of_mem _ (Finset.mem_univ 3),
          hz1 _ ⟨t 3, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩, rfl⟩⟩
      · exact ⟨unitVecDeg (t 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0),
          hz2 _ ⟨t 0 + 360, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩,
            (unitVecDeg_periodic (t 0)).symm⟩⟩
      · have hlen := arc_avoiding_three h0 h01 h1 h12 h2 h20 hab hav0 hav1 hav2
        have hlen' : bz - az < 90 - 3 * σ :=
          lt_of_le_of_lt hlen (max_lt hmax0 (max_lt hmax1 hmax2))
        obtain ⟨j, hj⟩ := four_list_hits_of_max_gap h01' h12' h23' h30'
          (len := 180 - (bz - az))
          (by simp [t]; linarith) (by simp [t]; linarith)
          (by simp [t]; linarith) (by simp [t]; linarith) (bz + 90)
        exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hserve _ hj⟩
    · obtain ⟨k, hk⟩ := four_list_missed_in_gap h01' h12' h23' h30' hη (by linarith) hx
      rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact ⟨k, by simp [t] at h1'; linarith, by simp [t] at h2'; linarith⟩
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
  · let t : Fin 4 → ℝ := ![s + 2 * σ, s + 90 + σ, s + 180, s + 270 - σ]
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    have h01' : t 0 < t 1 := by simp [t]; linarith
    have h12' : t 1 < t 2 := by simp [t]; linarith
    have h23' : t 2 < t 3 := by simp [t]; linarith
    have h30' : t 3 < t 0 + 360 := by simp [t]; linarith
    refine ⟨L, ⟨(Finset.card_image_le).trans (by simp), fun u hu => ?_, fun z hz => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact unitVecDeg_norm _
    · rcases hcover z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hserve, hav0, hav1, hav2⟩
      · exact ⟨unitVecDeg (t 1), Finset.mem_image_of_mem _ (Finset.mem_univ 1),
          hz0 _ ⟨t 1, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩, rfl⟩⟩
      · exact ⟨unitVecDeg (t 3), Finset.mem_image_of_mem _ (Finset.mem_univ 3),
          hz1 _ ⟨t 3, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩, rfl⟩⟩
      · exact ⟨unitVecDeg (t 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0),
          hz2 _ ⟨t 0 + 360, ⟨by simp [t, s]; linarith, by simp [t, s]; linarith⟩,
            (unitVecDeg_periodic (t 0)).symm⟩⟩
      · have hlen := arc_avoiding_three h0 h01 h1 h12 h2 h20 hab hav0 hav1 hav2
        have hlen' : bz - az < 90 - 3 * σ :=
          lt_of_le_of_lt hlen (max_lt hmax0 (max_lt hmax1 hmax2))
        obtain ⟨j, hj⟩ := four_list_hits_of_max_gap h01' h12' h23' h30'
          (len := 180 - (bz - az))
          (by simp [t]; linarith) (by simp [t]; linarith)
          (by simp [t]; linarith) (by simp [t]; linarith) (bz + 90)
        exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hserve _ hj⟩
    · obtain ⟨k, hk⟩ := four_list_missed_in_gap h01' h12' h23' h30' hη (by linarith) hx
      rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
      · exact ⟨k - 1, by simp [t] at h1'; push_cast; linarith,
          by simp [t] at h2'; push_cast; linarith⟩

private lemma two_arc_long_arc {C : Set (Euc 2)} {φ w τ α₀ β₀ α₁ β₁ : ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 45) (hw : 180 - φ < w) (hw' : w < 180)
    (hτ : 0 < τ)
    (hγdef : let γ := (180 - w + φ) / 2; let γ' := (γ + φ) / 2
      1000 * τ ≤ min (min (γ - (180 - w)) (φ - γ')) (min (γ' - γ) (90 - 2 * γ')))
    (h0 : α₀ < β₀) (h01 : β₀ ≤ α₁) (h1 : α₁ < β₁) (h10 : β₁ ≤ α₀ + 360)
    (hl0 : β₀ - α₀ ≤ 180 - φ) (hl1 : β₁ - α₁ ≤ 180 - φ)
    (hg : α₁ - β₀ ≤ 18 * τ)
    (hdsum : (180 - (β₀ - α₀)) + (180 - (β₁ - α₁)) ≤ 90 + 68 * τ)
    (hcover : ∀ z ∈ frontier C,
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β₀ + 90) (180 - (β₀ - α₀)) → Illuminates C (unitVecDeg θ) z) ∨
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β₁ + 90) (180 - (β₁ - α₁)) → Illuminates C (unitVecDeg θ) z) ∨
      (∃ az bz : ℝ, az ≤ bz ∧
        (∀ θ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) → Illuminates C (unitVecDeg θ) z) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg α₀ (β₀ - α₀)) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg α₁ (β₁ - α₁)))) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
      ∀ s : ℝ, IsMissedStartGain L τ s → s ∈ bands 360 w := by
  let γ := (180 - w + φ) / 2
  let γ' := (γ + φ) / 2
  have hm1 : 1000 * τ ≤ γ - (180 - w) :=
    le_trans hγdef (le_trans (min_le_left _ _) (min_le_left _ _))
  have hm2 : 1000 * τ ≤ φ - γ' :=
    le_trans hγdef (le_trans (min_le_left _ _) (min_le_right _ _))
  have hm3 : 1000 * τ ≤ γ' - γ :=
    le_trans hγdef (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm4 : 1000 * τ ≤ 90 - 2 * γ' :=
    le_trans hγdef (le_trans (min_le_right _ _) (min_le_right _ _))
  have hγ_gt : 180 - w < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < γ' := by dsimp [γ, γ']; linarith
  have hγ'_lt : γ' < φ := by dsimp [γ, γ']; linarith
  have hφ_big : 1000 * τ ≤ φ := by linarith
  have hN360 : ((1 : ℕ) : ℝ) * 360 = 360 := by norm_num
  let a₀ := β₀ + 90
  let g := α₁ - β₀
  let d₁ := 180 - (β₀ - α₀)
  let d₂ := 180 - (β₁ - α₁)
  have hd₁ : φ ≤ d₁ := by dsimp [d₁]; linarith
  have hd₂ : φ ≤ d₂ := by dsimp [d₂]; linarith
  have hg0 : 0 ≤ g := by dsimp [g]; linarith
  have hg18 : g ≤ 18 * τ := hg
  have hd12 : d₁ + d₂ ≤ 90 + 68 * τ := hdsum
  let σ := 20 * τ
  -- Helper: check illumination of any `z ∈ frontier C` by a 4-ray list `t`
  have hserve_gen : ∀ (t : Fin 4 → ℝ),
      t 0 < t 1 → t 1 < t 2 → t 2 < t 3 → t 3 < t 0 + 360 →
      (∃ j : Fin 4, β₀ + 90 < t j ∧ t j < α₀ + 270) →
      (∃ j : Fin 4, β₁ + 90 < t j ∧ t j < α₁ + 270) →
      (∃ j : Fin 4, α₀ + 450 < t j ∧ t j < β₁ + 270) →
      (t 1 - t 0 < 180 - g ∧ t 2 - t 1 < 180 - g ∧
       t 3 - t 2 < 180 - g ∧ t 0 + 360 - t 3 < 180 - g) →
      IsFourUnitIllum C (Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)) := by
    intro t ht01 ht12 ht23 ht30 hit0 hit1 hitComp hmg
    refine ⟨(Finset.card_image_le).trans (by simp), fun u hu => ?_, fun z hz => ?_⟩
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact unitVecDeg_norm _
    · rcases hcover z hz with hz0 | hz1 | ⟨az, bz, hab, hsz, hav0, hav1⟩
      · obtain ⟨j, hj1, hj2⟩ := hit0
        exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j),
          hz0 _ ⟨t j, ⟨hj1, by linarith⟩, rfl⟩⟩
      · obtain ⟨j, hj1, hj2⟩ := hit1
        exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j),
          hz1 _ ⟨t j, ⟨hj1, by linarith⟩, rfl⟩⟩
      · obtain ⟨k, hgap | hcomp⟩ := arc_avoiding_two h0 h01 h1 h10 hab hav0 hav1
        · have hblen : bz - az ≤ g := by dsimp [g]; linarith
          obtain ⟨j, hj⟩ := four_list_hits_of_max_gap ht01 ht12 ht23 ht30
            (len := 180 - (bz - az))
            (by linarith [hmg.1]) (by linarith [hmg.2.1])
            (by linarith [hmg.2.2.1]) (by linarith [hmg.2.2.2]) (bz + 90)
          exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hsz _ hj⟩
        · obtain ⟨j, hj1, hj2⟩ := hitComp
          refine ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hsz _ ?_⟩
          have hsh := openArcDeg_shift (bz + 90) (180 - (bz - az)) k
          rw [← hsh]
          refine ⟨t j, ⟨by linarith, by linarith⟩, rfl⟩
  by_cases h180 : ∀ x : ℝ, a₀ + 180 - 47 * τ ≤ x → x ≤ a₀ + 180 + 47 * τ → x ∈ bands 360 w
  · -- List A
    let t : Fin 4 → ℝ := ![a₀ + σ, a₀ + 90 + g / 2, a₀ + 180 + g - σ, a₀ + 270 + 2 * σ]
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    have ht01 : t 0 < t 1 := by simp [t, σ]; linarith
    have ht12 : t 1 < t 2 := by simp [t, σ]; linarith
    have ht23 : t 2 < t 3 := by simp [t, σ]; linarith
    have ht30 : t 3 < t 0 + 360 := by simp [t, σ]; linarith
    refine ⟨L, hserve_gen t ht01 ht12 ht23 ht30
      ⟨0, by simp [t, a₀, σ]; linarith, by simp [t, a₀, σ]; linarith⟩
      ⟨2, by simp [t, a₀, g, σ]; linarith, by simp [t, a₀, g, σ]; linarith⟩
      ⟨3, by simp [t, a₀, σ]; linarith, by simp [t, a₀, σ, d₁, d₂, g] at hd₁ hd₂ hd12 ⊢; linarith⟩
      ⟨by simp [t, σ]; linarith, by simp [t, σ]; linarith,
       by simp [t, σ]; linarith, by simp [t, σ]; linarith⟩, ?_⟩
    intro s hs
    obtain ⟨k, hk⟩ := four_list_missed_in_gap ht01 ht12 ht23 ht30 hτ (by linarith) hs
    have hshift : s + 360 * (k : ℝ) ∈ bands 360 w := by
      rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exfalso; simp [t, σ] at h1' h2'; linarith
      · exfalso; simp [t, σ] at h1' h2'; linarith
      · exact h180 _ (by simp [t, σ] at h1'; linarith) (by simp [t, σ] at h2'; linarith)
      · exfalso; simp [t, σ] at h1' h2'; linarith
    exact (bands_shift_360 hN360 s k).mp hshift
  by_cases h270 : ∀ x : ℝ, a₀ + 270 - 47 * τ ≤ x → x ≤ a₀ + 270 + 47 * τ → x ∈ bands 360 w
  · -- List B
    let t : Fin 4 → ℝ := ![a₀ + σ, a₀ + 90 + g / 2, a₀ + 180 + g - σ, a₀ + 270 - 2 * σ]
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    have ht01 : t 0 < t 1 := by simp [t, σ]; linarith
    have ht12 : t 1 < t 2 := by simp [t, σ]; linarith
    have ht23 : t 2 < t 3 := by simp [t, σ]; linarith
    have ht30 : t 3 < t 0 + 360 := by simp [t, σ]; linarith
    refine ⟨L, hserve_gen t ht01 ht12 ht23 ht30
      ⟨0, by simp [t, a₀, σ]; linarith, by simp [t, a₀, σ]; linarith⟩
      ⟨2, by simp [t, a₀, g, σ]; linarith, by simp [t, a₀, g, σ]; linarith⟩
      ⟨3, by simp [t, a₀, σ, d₁, d₂] at hd₁ hd₂ hd12 ⊢; linarith,
          by simp [t, a₀, σ, d₁, d₂, g] at hd₁ hd₂ hd12 ⊢; linarith⟩
      ⟨by simp [t, σ]; linarith, by simp [t, σ]; linarith,
       by simp [t, σ]; linarith, by simp [t, σ]; linarith⟩, ?_⟩
    intro s hs
    obtain ⟨k, hk⟩ := four_list_missed_in_gap ht01 ht12 ht23 ht30 hτ (by linarith) hs
    have hshift : s + 360 * (k : ℝ) ∈ bands 360 w := by
      rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exfalso; simp [t, σ] at h1' h2'; linarith
      · exfalso; simp [t, σ] at h1' h2'; linarith
      · exfalso; simp [t, σ] at h1' h2'; linarith
      · exact h270 _ (by simp [t, σ] at h1'; linarith) (by simp [t, σ] at h2'; linarith)
    exact (bands_shift_360 hN360 s k).mp hshift
  · -- List C
    push Not at h180 h270
    obtain ⟨p₁, hp₁1, hp₁2, hp₁_out⟩ := h180
    obtain ⟨p₂, hp₂1, hp₂2, hp₂_out⟩ := h270
    let j : ℤ := ⌈p₁ / 360⌉ - 1
    have hj_lt : (j : ℝ) * 360 < p₁ := by
      dsimp [j]; push_cast; linarith [Int.ceil_lt_add_one (p₁ / 360)]
    have hj_le : p₁ ≤ ((j : ℝ) + 1) * 360 := by
      dsimp [j]; push_cast; linarith [Int.le_ceil (p₁ / 360)]
    have hjw_le : (j : ℝ) * 360 + w ≤ p₁ := by
      by_contra! hlt
      exact hp₁_out ⟨j, hj_lt, hlt⟩
    have hp₂_le : p₂ - 360 ≤ (j : ℝ) * 360 := by
      by_contra! hgt
      have hlt : p₂ - 360 < (j : ℝ) * 360 + w := by linarith
      exact hp₂_out ((bands_shift_360 hN360 (p₂ - 360) 1).mpr ⟨j, hgt, hlt⟩ |> fun h => by
        simpa using h)
    let t : Fin 4 → ℝ := ![a₀ + γ, a₀ + 180 + g - γ, a₀ + 270 - γ', a₀ + 270 + γ']
    let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
    have ht01 : t 0 < t 1 := by simp [t]; linarith
    have ht12 : t 1 < t 2 := by simp [t]; linarith
    have ht23 : t 2 < t 3 := by simp [t]; linarith
    have ht30 : t 3 < t 0 + 360 := by simp [t]; linarith
    refine ⟨L, hserve_gen t ht01 ht12 ht23 ht30
      ⟨0, by simp [t, a₀]; linarith, by simp [t, a₀]; linarith⟩
      ⟨1, by simp [t, a₀, g]; linarith, by simp [t, a₀, g]; linarith⟩
      ⟨3, by simp [t, a₀, d₁, d₂] at hd₁ hd₂ hd12 ⊢; linarith,
          by simp [t, a₀, d₁, d₂, g] at hd₁ hd₂ hd12 ⊢; linarith⟩
      ⟨by simp [t]; linarith, by simp [t]; linarith,
       by simp [t]; linarith, by simp [t]; linarith⟩, ?_⟩
    intro s hs
    obtain ⟨k, hk⟩ := four_list_missed_in_gap ht01 ht12 ht23 ht30 hτ (by linarith) hs
    have hshift : s + 360 * (k : ℝ) ∈ bands 360 w := by
      rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · refine ⟨j, by simp [t] at h1'; linarith, by simp [t] at h2'; linarith⟩
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
      · exfalso; simp [t] at h1' h2'; linarith
    exact (bands_shift_360 hN360 s k).mp hshift

private lemma two_arcs_uncovered {v₁ v₂ g₁ g₂ : ℝ}
    (hv1 : 0 ≤ v₁) (hv1' : v₁ < 90) (hv2 : 0 ≤ v₂) (hv2' : v₂ < 90)
    (hg1 : 0 < g₁) (hg2 : 0 < g₂) (hsum : v₁ + v₂ + g₁ + g₂ = 180) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 90 ∧
      (∀ n : ℤ, ¬ ((n : ℝ) * 90 ≤ x ∧ x ≤ v₁ + (n : ℝ) * 90)) ∧
      (∀ n : ℤ, ¬ (v₁ + g₁ + (n : ℝ) * 90 ≤ x ∧ x ≤ v₁ + g₁ + v₂ + (n : ℝ) * 90)) := by
  by_cases h : v₁ + g₁ < 90
  · by_cases h2 : v₁ + g₁ + v₂ ≤ 90
    · let x := (v₁ + (v₁ + g₁)) / 2
      refine ⟨x, by dsimp [x]; linarith, by dsimp [x]; linarith, ?_, ?_⟩
      · intro n ⟨hlo, hhi⟩
        have hn : n = 0 := by
          have h1 : (-1 : ℝ) < (n : ℝ) := by dsimp [x] at hhi; linarith
          have h2' : (n : ℝ) < 1 := by dsimp [x] at hlo; linarith
          have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
          have h2'' : n < (1 : ℤ) := by exact_mod_cast h2'
          omega
        subst hn; simp at hhi; dsimp [x] at hhi; linarith
      · intro n ⟨hlo, hhi⟩
        have hn : n = 0 := by
          have h1 : (-1 : ℝ) < (n : ℝ) := by dsimp [x] at hhi; linarith
          have h2' : (n : ℝ) < 1 := by dsimp [x] at hlo; linarith
          have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
          have h2'' : n < (1 : ℤ) := by exact_mod_cast h2'
          omega
        subst hn; simp at hlo; dsimp [x] at hlo; linarith
    · push Not at h2
      let m := max v₁ (90 - g₂)
      have hm_lt : m < v₁ + g₁ := max_lt (by linarith) (by linarith)
      let x := (m + (v₁ + g₁)) / 2
      have hv1_lt : v₁ < x := by dsimp [x]; linarith [le_max_left v₁ (90 - g₂)]
      have hg2_lt : 90 - g₂ < x := by dsimp [x]; linarith [le_max_right v₁ (90 - g₂)]
      refine ⟨x, by linarith, by dsimp [x]; linarith, ?_, ?_⟩
      · intro n ⟨hlo, hhi⟩
        have hn : n = 0 := by
          have h1 : (-1 : ℝ) < (n : ℝ) := by linarith
          have h2' : (n : ℝ) < 1 := by dsimp [x] at hlo; linarith [hm_lt]
          have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
          have h2'' : n < (1 : ℤ) := by exact_mod_cast h2'
          omega
        subst hn; simp at hhi; linarith
      · intro n ⟨hlo, hhi⟩
        have hn : n = 0 ∨ n = -1 := by
          have h1 : (-2 : ℝ) < (n : ℝ) := by linarith [hv1_lt]
          have h2' : (n : ℝ) < 1 := by dsimp [x] at hlo; linarith [hm_lt]
          have h1' : (-2 : ℤ) < n := by exact_mod_cast h1
          have h2'' : n < (1 : ℤ) := by exact_mod_cast h2'
          omega
        rcases hn with rfl | rfl
        · simp at hlo; dsimp [x] at hlo; linarith
        · simp at hhi; linarith
  · push Not at h
    let m := max v₁ (90 - g₂)
    have hm_lt : m < 90 := max_lt hv1' (by linarith)
    let x := (m + 90) / 2
    have hv1_lt : v₁ < x := by dsimp [x]; linarith [le_max_left v₁ (90 - g₂)]
    have hg2_lt : 90 - g₂ < x := by dsimp [x]; linarith [le_max_right v₁ (90 - g₂)]
    refine ⟨x, by linarith, by dsimp [x]; linarith, ?_, ?_⟩
    · intro n ⟨hlo, hhi⟩
      have hn : n = 0 := by
        have h1 : (-1 : ℝ) < (n : ℝ) := by linarith
        have h2' : (n : ℝ) < 1 := by dsimp [x] at hlo; linarith
        have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
        have h2'' : n < (1 : ℤ) := by exact_mod_cast h2'
        omega
      subst hn; simp at hhi; linarith
    · intro n ⟨hlo, hhi⟩
      have hn : n = -1 := by
        have h1 : (-2 : ℝ) < (n : ℝ) := by linarith [hv1_lt]
        have h2' : (n : ℝ) < 0 := by dsimp [x] at hlo; linarith
        have h1' : (-2 : ℤ) < n := by exact_mod_cast h1
        have h2'' : n < (0 : ℤ) := by exact_mod_cast h2'
        omega
      subst hn; simp at hhi; linarith

private lemma openArcDeg_add360_light (α β : ℝ) :
    openArcDeg (β + 360 + 90) (180 - (β + 360 - (α + 360))) =
      openArcDeg (β + 90) (180 - (β - α)) := by
  have hsh := openArcDeg_shift (β + 90) (180 - (β - α)) 1
  rw [← hsh]; congr 1 <;> ring

private lemma openArcDeg_add360_self (α β : ℝ) :
    openArcDeg (α + 360) (β + 360 - (α + 360)) = openArcDeg α (β - α) := by
  have hsh := openArcDeg_shift α (β - α) 1
  rw [← hsh]; congr 1 <;> ring

private lemma closed_interval_mod90_volume (s len : ℝ) (h0 : 0 ≤ len) (h90 : len < 90) :
    volume ({x ∈ Set.Ico (0 : ℝ) 90 | ∃ n : ℤ, s + (n : ℝ) * 90 ≤ x ∧ x ≤ s + len + (n : ℝ) * 90}) ≤
      ENNReal.ofReal len := by
  let q : ℤ := ⌊s / 90⌋
  let a := s - (q : ℝ) * 90
  have ha0 : 0 ≤ a := by dsimp [a, q]; linarith [Int.floor_le (s / 90)]
  have ha90 : a < 90 := by dsimp [a, q]; linarith [Int.lt_floor_add_one (s / 90)]
  let F := {x ∈ Set.Ico (0 : ℝ) 90 | ∃ n : ℤ, s + (n : ℝ) * 90 ≤ x ∧ x ≤ s + len + (n : ℝ) * 90}
  have hFsub : F ⊆ Set.Icc a (a + len) ∪ Set.Icc (a - 90) (a + len - 90) := by
    rintro x ⟨⟨hx0, hx90⟩, n, h1, h2⟩
    have h1' : a + ((n + q : ℤ) : ℝ) * 90 ≤ x := by dsimp [a]; push_cast; linarith
    have h2' : x ≤ a + len + ((n + q : ℤ) : ℝ) * 90 := by dsimp [a]; push_cast; linarith
    have hnq : n + q = 0 ∨ n + q = -1 := by
      have hlt1 : (-2 : ℝ) < ((n + q : ℤ) : ℝ) := by linarith
      have hlt2 : ((n + q : ℤ) : ℝ) < 1 := by linarith
      have : (-2 : ℤ) < n + q := by exact_mod_cast hlt1
      have : n + q < (1 : ℤ) := by exact_mod_cast hlt2
      omega
    rcases hnq with h0' | h1''
    · left; rw [h0'] at h1' h2'; simp at h1' h2'; exact ⟨h1', h2'⟩
    · right; rw [h1''] at h1' h2'; simp at h1' h2'; exact ⟨by linarith, by linarith⟩
  by_cases hal : a + len ≤ 90
  · have hsub1 : F ⊆ Set.Icc a (a + len) ∪ ({0} : Set ℝ) := fun x hx => by
      rcases hFsub hx with h | h
      · exact Or.inl h
      · exact Or.inr (by show x = 0; linarith [hx.1.1, h.2])
    calc volume F ≤ volume (Set.Icc a (a + len) ∪ ({0} : Set ℝ)) := measure_mono hsub1
      _ ≤ volume (Set.Icc a (a + len)) + volume ({0} : Set ℝ) := measure_union_le _ _
      _ = ENNReal.ofReal len := by simp [Real.volume_Icc]
  · push Not at hal
    have hsub2 : F ⊆ Set.Icc a 90 ∪ Set.Icc 0 (a + len - 90) := fun x hx => by
      rcases hFsub hx with h | h
      · exact Or.inl ⟨h.1, hx.1.2.le⟩
      · exact Or.inr ⟨hx.1.1, h.2⟩
    calc volume F ≤ volume (Set.Icc a 90 ∪ Set.Icc 0 (a + len - 90)) := measure_mono hsub2
      _ ≤ volume (Set.Icc a 90) + volume (Set.Icc (0 : ℝ) (a + len - 90)) := measure_union_le _ _
      _ = ENNReal.ofReal len := by
        rw [Real.volume_Icc, Real.volume_Icc, sub_zero,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

private lemma long_arc_uniform {φ w : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 45)
    (hw : 180 - φ < w) (hw' : w < 180) :
    ∃ η : ℝ, 0 < η ∧ η < 90 ∧
      ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
        ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
          ∀ s : ℝ, IsMissedStartGain L η s → s ∈ bands 360 w := by
  let γ := (180 - w + φ) / 2
  let γ' := (γ + φ) / 2
  let m := min (min (γ - (180 - w)) (φ - γ')) (min (γ' - γ) (90 - 2 * γ'))
  have hm : 0 < m := by
    dsimp [m, γ, γ']
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  let τ := m / 1000
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ_le : 1000 * τ ≤ m := by dsimp [τ]; linarith
  have hφ_big : 1000 * τ ≤ φ := by
    have : m ≤ φ - γ' := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp [γ, γ'] at this; linarith
  have hτ10 : τ < 10 := by linarith
  have hT72 : 72 < 90 - 6 * τ := by linarith
  have hN360 : ((1 : ℕ) : ℝ) * 360 = 360 := by norm_num
  refine ⟨τ, hτ, by linarith, ?_⟩
  intro C hC ha
  obtain ⟨r, hr4, α, β, hαβ, hinc, hwrap, hcover⟩ :=
    recorded_arcs hφ (by linarith) hT72 hC ha
  -- Case 1: some orientation `θ` avoids all thickened forbidden intervals `[α i - 3τ, β i - 90 + 3τ] mod 90`
  by_cases hcross : ∃ θ : ℝ, ∀ i : Fin r, ∀ n : ℤ,
      ¬ (α i - 3 * τ + (n : ℝ) * 90 ≤ θ ∧ θ ≤ β i - 90 + 3 * τ + (n : ℝ) * 90)
  · obtain ⟨θ, hθ⟩ := hcross
    -- Lift `θ mod 90` into `(4τ, w - 5τ)` (length `w - 9τ > 135 - 9τ > 90`)
    let q : ℤ := ⌊(4 * τ - θ) / 90⌋ + 1
    let a := θ + (q : ℝ) * 90
    have ha_lo : 4 * τ < a := by
      dsimp [a, q]; push_cast; linarith [Int.lt_floor_add_one ((4 * τ - θ) / 90)]
    have ha_hi : a ≤ 90 + 4 * τ := by
      dsimp [a, q]; push_cast; linarith [Int.floor_le ((4 * τ - θ) / 90)]
    have havoid_a : ∀ i : Fin r, ∀ n : ℤ,
        ¬ (α i - 3 * τ + (n : ℝ) * 90 ≤ a ∧ a ≤ β i - 90 + 3 * τ + (n : ℝ) * 90) := by
      intro i n ⟨h1, h2⟩
      exact hθ i (n - q) ⟨by dsimp [a] at h1; push_cast; linarith,
        by dsimp [a] at h2; push_cast; linarith⟩
    obtain ⟨hL, hmiss⟩ := shifted_cross_serves hτ hτ10 hcover havoid_a
    refine ⟨_, hL, fun s hs => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := hmiss s hs
    exact (bands_shift_360 hN360 s k).mp ⟨0, by simp; linarith, by simp; linarith⟩
  · -- Case 2: thickened forbidden intervals cover `ℝ` mod 90
    push Not at hcross
    have hr_ne0 : r ≠ 0 := by
      rintro rfl
      obtain ⟨i, _⟩ := hcross 0
      exact Fin.elim0 i
    have hr_ne1 : r ≠ 1 := by
      rintro rfl
      let θ := β 0 - 90 + 4 * τ
      obtain ⟨i, n, h1, h2⟩ := hcross θ
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      have hlen : β 0 - α 0 ≤ 180 - φ := (hαβ 0).2.2.2
      have hlen' : 90 - 6 * τ ≤ β 0 - α 0 := (hαβ 0).2.2.1
      have hn : n = 0 := by
        have hlt1 : (-1 : ℝ) < (n : ℝ) := by dsimp [θ] at h2; linarith
        have hlt2 : (n : ℝ) < 1 := by dsimp [θ] at h1; linarith
        have : (-1 : ℤ) < n := by exact_mod_cast hlt1
        have : n < (1 : ℤ) := by exact_mod_cast hlt2
        omega
      subst hn; simp at h2; dsimp [θ] at h2; linarith
    have hr_ne4 : r ≠ 4 := by
      rintro rfl
      have hsum : (∑ i : Fin 4, (β i - α i)) ≤ 360 := by
        have h01 := hinc 0 1 (by decide)
        have h12 := hinc 1 2 (by decide)
        have h23 := hinc 2 3 (by decide)
        have h30 : β 3 ≤ α 0 + 360 := hwrap (by decide)
        rw [Fin.sum_univ_four]; linarith
      have htot : (∑ i : Fin 4, ((β i - α i - 90) + 6 * τ)) ≤ 24 * τ := by
        rw [Fin.sum_univ_four] at hsum ⊢; linarith
      let F : Fin 4 → Set ℝ := fun i =>
        {x ∈ Set.Ico (0 : ℝ) 90 | ∃ n : ℤ, α i - 3 * τ + (n : ℝ) * 90 ≤ x ∧
          x ≤ α i - 3 * τ + ((β i - α i - 90) + 6 * τ) + (n : ℝ) * 90}
      have hcov : Set.Ico (0 : ℝ) 90 ⊆ ⋃ i : Fin 4, F i := by
        intro x hx
        obtain ⟨i, n, h1, h2⟩ := hcross x
        exact Set.mem_iUnion.mpr ⟨i, hx, n, h1, by linarith⟩
      have hvol : volume (Set.Ico (0 : ℝ) 90) ≤ ENNReal.ofReal (24 * τ) := by
        calc volume (Set.Ico (0 : ℝ) 90)
            ≤ volume (⋃ i : Fin 4, F i) := measure_mono hcov
          _ ≤ ∑' i : Fin 4, volume (F i) := measure_iUnion_le F
          _ ≤ ∑ i : Fin 4, ENNReal.ofReal ((β i - α i - 90) + 6 * τ) := by
            rw [tsum_fintype]
            exact Finset.sum_le_sum fun i _ =>
              closed_interval_mod90_volume (α i - 3 * τ) ((β i - α i - 90) + 6 * τ)
                (by linarith [(hαβ i).2.2.1]) (by linarith [(hαβ i).2.2.2])
          _ = ENNReal.ofReal (∑ i : Fin 4, ((β i - α i - 90) + 6 * τ)) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [(hαβ i).2.2.1])]
          _ ≤ ENNReal.ofReal (24 * τ) := ENNReal.ofReal_le_ofReal htot
      rw [Real.volume_Ico, sub_zero] at hvol
      have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 24 * τ)).mp hvol
      linarith
    have hr23 : r = 2 ∨ r = 3 := by omega
    rcases hr23 with rfl | rfl
    · -- Subcase `r = 2`
      let g₀ := α 1 - β 0
      let g₁ := α 0 + 360 - β 1
      have h0 : α 0 < β 0 := by linarith [(hαβ 0).2.2.1]
      have h01 : β 0 ≤ α 1 := hinc 0 1 (by decide)
      have h1 : α 1 < β 1 := by linarith [(hαβ 1).2.2.1]
      have h10 : β 1 ≤ α 0 + 360 := hwrap (by decide)
      have hg_small : g₀ ≤ 6 * τ ∨ g₁ ≤ 6 * τ := by
        by_contra! hboth
        let v₁ := (β 0 - α 0 - 90) + 6 * τ
        let v₂ := (β 1 - α 1 - 90) + 6 * τ
        obtain ⟨x, hx0, hx90, hx1, hx2⟩ := two_arcs_uncovered
          (v₁ := v₁) (v₂ := v₂) (g₁ := g₀ - 6 * τ) (g₂ := g₁ - 6 * τ)
          (by dsimp [v₁]; linarith [(hαβ 0).2.2.1])
          (by dsimp [v₁]; linarith [(hαβ 0).2.2.2])
          (by dsimp [v₂]; linarith [(hαβ 1).2.2.1])
          (by dsimp [v₂]; linarith [(hαβ 1).2.2.2])
          (by linarith [hboth.1]) (by linarith [hboth.2])
          (by dsimp [v₁, v₂, g₀, g₁]; ring)
        obtain ⟨i, n, hi1, hi2⟩ := hcross (α 0 - 3 * τ + x)
        fin_cases i
        · change α 0 - 3 * τ + (n : ℝ) * 90 ≤ α 0 - 3 * τ + x at hi1
          change α 0 - 3 * τ + x ≤ β 0 - 90 + 3 * τ + (n : ℝ) * 90 at hi2
          exact hx1 n ⟨by linarith, by dsimp [v₁]; linarith⟩
        · change α 1 - 3 * τ + (n : ℝ) * 90 ≤ α 0 - 3 * τ + x at hi1
          change α 0 - 3 * τ + x ≤ β 1 - 90 + 3 * τ + (n : ℝ) * 90 at hi2
          exact hx2 (n + 1) ⟨by dsimp [v₁, g₀]; push_cast; linarith,
            by dsimp [v₁, v₂, g₀]; push_cast; linarith⟩
      have hsum_ge : 90 ≤ ((β 0 - α 0 - 90) + 6 * τ) + ((β 1 - α 1 - 90) + 6 * τ) := by
        by_contra! hlt
        let v₁ := (β 0 - α 0 - 90) + 6 * τ
        let v₂ := (β 1 - α 1 - 90) + 6 * τ
        let F : Fin 2 → Set ℝ := fun i =>
          {x ∈ Set.Ico (0 : ℝ) 90 | ∃ n : ℤ, α i - 3 * τ + (n : ℝ) * 90 ≤ x ∧
            x ≤ α i - 3 * τ + ((β i - α i - 90) + 6 * τ) + (n : ℝ) * 90}
        have hcov : Set.Ico (0 : ℝ) 90 ⊆ ⋃ i : Fin 2, F i := fun x hx => by
          obtain ⟨i, n, h1', h2'⟩ := hcross x; exact Set.mem_iUnion.mpr ⟨i, hx, n, h1', by linarith⟩
        have hvol : volume (Set.Ico (0 : ℝ) 90) ≤ ENNReal.ofReal (v₁ + v₂) := by
          calc volume (Set.Ico (0 : ℝ) 90)
              ≤ volume (⋃ i : Fin 2, F i) := measure_mono hcov
            _ ≤ ∑' i : Fin 2, volume (F i) := measure_iUnion_le F
            _ ≤ ∑ i : Fin 2, ENNReal.ofReal ((β i - α i - 90) + 6 * τ) := by
              rw [tsum_fintype]
              exact Finset.sum_le_sum fun i _ =>
                closed_interval_mod90_volume (α i - 3 * τ) ((β i - α i - 90) + 6 * τ)
                  (by linarith [(hαβ i).2.2.1]) (by linarith [(hαβ i).2.2.2])
            _ = ENNReal.ofReal (v₁ + v₂) := by
              rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by linarith [(hαβ 0).2.2.1])
                (by linarith [(hαβ 1).2.2.1])]
        rw [Real.volume_Ico, sub_zero] at hvol
        have hle := (ENNReal.ofReal_le_ofReal_iff (by dsimp [v₁, v₂]; linarith [(hαβ 0).2.2.1, (hαβ 1).2.2.1])).mp hvol
        linarith
      rcases hg_small with hg0' | hg1'
      · exact two_arc_long_arc hφ hφ' hw hw' hτ hτ_le h0 h01 h1 h10
          (hαβ 0).2.2.2 (hαβ 1).2.2.2 (by dsimp [g₀] at hg0'; linarith) (by linarith)
          (fun z hz => by
            rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
            · fin_cases i
              · exact Or.inl hi
              · exact Or.inr (Or.inl hi)
            · exact Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 0, hav 1⟩))
      · exact two_arc_long_arc hφ hφ' hw hw' hτ hτ_le h1 h10 (by linarith : α 0 + 360 < β 0 + 360)
          (by linarith : β 0 + 360 ≤ α 1 + 360)
          (hαβ 1).2.2.2 (by linarith [(hαβ 0).2.2.2]) (by dsimp [g₁] at hg1'; linarith) (by linarith)
          (fun z hz => by
            rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
            · fin_cases i
              · exact Or.inr (Or.inl fun θ hθ => hi θ (by rwa [openArcDeg_add360_light] at hθ))
              · exact Or.inl hi
            · refine Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 1, fun θ hθ => ?_⟩)
              rw [openArcDeg_add360_self]; exact hav 0 θ hθ)
    · -- Subcase `r = 3`
      have h0 : α 0 < β 0 := by linarith [(hαβ 0).2.2.1]
      have h01 : β 0 ≤ α 1 := hinc 0 1 (by decide)
      have h1 : α 1 < β 1 := by linarith [(hαβ 1).2.2.1]
      have h12 : β 1 ≤ α 2 := hinc 1 2 (by decide)
      have h2 : α 2 < β 2 := by linarith [(hαβ 2).2.2.1]
      have h20 : β 2 ≤ α 0 + 360 := hwrap (by decide)
      let v₀ := β 0 - α 0 - 90
      let v₁ := β 1 - α 1 - 90
      let v₂ := β 2 - α 2 - 90
      let g₀ := α 1 - β 0
      let g₁ := α 2 - β 1
      let g₂ := α 0 + 360 - β 2
      have hgsum : g₀ + g₁ + g₂ ≤ 18 * τ := by
        have htot : 90 ≤ (v₀ + 6 * τ) + (v₁ + 6 * τ) + (v₂ + 6 * τ) := by
          by_contra! hlt
          let F : Fin 3 → Set ℝ := fun i =>
            {x ∈ Set.Ico (0 : ℝ) 90 | ∃ n : ℤ, α i - 3 * τ + (n : ℝ) * 90 ≤ x ∧
              x ≤ α i - 3 * τ + ((β i - α i - 90) + 6 * τ) + (n : ℝ) * 90}
          have hcov : Set.Ico (0 : ℝ) 90 ⊆ ⋃ i : Fin 3, F i := fun x hx => by
            obtain ⟨i, n, h1', h2'⟩ := hcross x; exact Set.mem_iUnion.mpr ⟨i, hx, n, h1', by linarith⟩
          have hvol : volume (Set.Ico (0 : ℝ) 90) ≤
              ENNReal.ofReal ((v₀ + 6 * τ) + (v₁ + 6 * τ) + (v₂ + 6 * τ)) := by
            calc volume (Set.Ico (0 : ℝ) 90)
                ≤ volume (⋃ i : Fin 3, F i) := measure_mono hcov
              _ ≤ ∑' i : Fin 3, volume (F i) := measure_iUnion_le F
              _ ≤ ∑ i : Fin 3, ENNReal.ofReal ((β i - α i - 90) + 6 * τ) := by
                rw [tsum_fintype]
                exact Finset.sum_le_sum fun i _ =>
                  closed_interval_mod90_volume (α i - 3 * τ) ((β i - α i - 90) + 6 * τ)
                    (by linarith [(hαβ i).2.2.1]) (by linarith [(hαβ i).2.2.2])
              _ = ENNReal.ofReal (∑ i : Fin 3, ((β i - α i - 90) + 6 * τ)) := by
                rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [(hαβ i).2.2.1])]
              _ = ENNReal.ofReal ((v₀ + 6 * τ) + (v₁ + 6 * τ) + (v₂ + 6 * τ)) := by
                rw [Fin.sum_univ_three]
          rw [Real.volume_Ico, sub_zero] at hvol
          have hle := (ENNReal.ofReal_le_ofReal_iff
            (by dsimp [v₀, v₁, v₂]; linarith [(hαβ 0).2.2.1, (hαβ 1).2.2.1, (hαβ 2).2.2.1])).mp hvol
          linarith
        dsimp [v₀, v₁, v₂, g₀, g₁, g₂] at htot ⊢; linarith
      have hg0_le : g₀ ≤ 18 * τ := by dsimp [g₀, g₁, g₂] at hgsum ⊢; linarith
      have hg1_le : g₁ ≤ 18 * τ := by dsimp [g₀, g₁, g₂] at hgsum ⊢; linarith
      have hg2_le : g₂ ≤ 18 * τ := by dsimp [g₀, g₁, g₂] at hgsum ⊢; linarith
      have hcov01 : ∀ z ∈ frontier C,
          (∀ θ, unitVecDeg θ ∈ openArcDeg (β 0 + 90) (180 - (β 0 - α 0)) → Illuminates C (unitVecDeg θ) z) ∨
          (∀ θ, unitVecDeg θ ∈ openArcDeg (β 1 + 90) (180 - (β 1 - α 1)) → Illuminates C (unitVecDeg θ) z) ∨
          (∃ az bz : ℝ, az ≤ bz ∧
            (∀ θ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) → Illuminates C (unitVecDeg θ) z) ∧
            (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 0) (β 0 - α 0)) ∧
            (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 1) (β 1 - α 1))) := fun z hz => by
        rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
        · fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · refine Or.inr (Or.inr ⟨α 2, β 2, h2.le, hi, fun θ hθ => ?_, fun θ hθ => ?_⟩)
            · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
              have hψ2' : ψ < β 0 := by linarith
              exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
            · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
              have hψ2' : ψ < β 1 := by linarith
              exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
        · exact Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 0, hav 1⟩)
      by_cases hv2 : v₂ < 50 * τ
      · exact two_arc_long_arc hφ hφ' hw hw' hτ hτ_le h0 h01 h1 (by linarith)
          (hαβ 0).2.2.2 (hαβ 1).2.2.2 hg0_le (by dsimp [v₂, g₀, g₁, g₂] at hv2 hgsum; linarith) hcov01
      by_cases hv0 : v₀ < 50 * τ
      · exact two_arc_long_arc hφ hφ' hw hw' hτ hτ_le h1 h12 h2 (by linarith)
          (hαβ 1).2.2.2 (hαβ 2).2.2.2 hg1_le (by dsimp [v₀, g₀, g₁, g₂] at hv0 hgsum; linarith)
          (fun z hz => by
            rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
            · fin_cases i
              · refine Or.inr (Or.inr ⟨α 0 + 360, β 0 + 360, by linarith,
                  fun θ hθ => hi θ (by rwa [openArcDeg_add360_light] at hθ),
                  fun θ hθ => ?_, fun θ hθ => ?_⟩)
                · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
                  have hψ2' : ψ < β 1 := by linarith
                  exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
                · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
                  have hψ2' : ψ < β 2 := by linarith
                  exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
              · exact Or.inl hi
              · exact Or.inr (Or.inl hi)
            · exact Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 1, hav 2⟩))
      by_cases hv1 : v₁ < 50 * τ
      · exact two_arc_long_arc hφ hφ' hw hw' hτ hτ_le h2 h20 (by linarith : α 0 + 360 < β 0 + 360)
          (by linarith : β 0 + 360 ≤ α 2 + 360)
          (hαβ 2).2.2.2 (by linarith [(hαβ 0).2.2.2]) hg2_le
          (by dsimp [v₁, g₀, g₁, g₂] at hv1 hgsum; linarith)
          (fun z hz => by
            rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
            · fin_cases i
              · exact Or.inr (Or.inl fun θ hθ => hi θ (by rwa [openArcDeg_add360_light] at hθ))
              · refine Or.inr (Or.inr ⟨α 1 + 360, β 1 + 360, by linarith,
                  fun θ hθ => hi θ (by rwa [openArcDeg_add360_light] at hθ),
                  fun θ hθ => ?_, fun θ hθ => ?_⟩)
                · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
                  have hψ2' : ψ < β 2 := by linarith
                  exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
                · rintro ⟨ψ, ⟨hψ1, hψ2⟩, hψeq⟩
                  have hψ2' : ψ < β 0 + 360 := by linarith
                  exact angle_ne (by linarith [hθ.1]) (by linarith [hθ.2]) hψeq.symm
              · exact Or.inl hi
            · refine Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 2, fun θ hθ => ?_⟩)
              rw [openArcDeg_add360_self]; exact hav 0 θ hθ)
      push Not at hv0 hv1 hv2
      let σ := 10 * τ
      have hcov3 : ∀ z ∈ frontier C,
          (∀ θ, unitVecDeg θ ∈ openArcDeg (β 0 + 90) (180 - (β 0 - α 0)) → Illuminates C (unitVecDeg θ) z) ∨
          (∀ θ, unitVecDeg θ ∈ openArcDeg (β 1 + 90) (180 - (β 1 - α 1)) → Illuminates C (unitVecDeg θ) z) ∨
          (∀ θ, unitVecDeg θ ∈ openArcDeg (β 2 + 90) (180 - (β 2 - α 2)) → Illuminates C (unitVecDeg θ) z) ∨
          (∃ az bz : ℝ, az ≤ bz ∧
            (∀ θ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) → Illuminates C (unitVecDeg θ) z) ∧
            (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 0) (β 0 - α 0)) ∧
            (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 1) (β 1 - α 1)) ∧
            (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 2) (β 2 - α 2))) := fun z hz => by
        rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
        · fin_cases i
          · exact Or.inl hi
          · exact Or.inr (Or.inl hi)
          · exact Or.inr (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 0, hav 1, hav 2⟩))
      obtain ⟨⟨L0m, hL0m, hm0m⟩, ⟨L0p, hL0p, hm0p⟩⟩ :=
        junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
          (by dsimp [σ]; linarith) h0 h01 h1 h12 h2 h20
          (by dsimp [σ, g₀] at hg0_le ⊢; linarith)
          (by dsimp [σ]; linarith [(hαβ 0).2.2.2, hg0_le])
          (by dsimp [σ]; linarith [(hαβ 1).2.2.2, hg0_le])
          (by dsimp [σ, v₀, g₂] at hv0 ⊢; linarith)
          (by dsimp [σ, v₁, g₁] at hv1 ⊢; linarith)
          (by dsimp [σ, g₀] at hg0_le ⊢; linarith)
          (by dsimp [σ, g₁] at hg1_le ⊢; linarith)
          (by dsimp [σ, g₂] at hg2_le ⊢; linarith) hcov3
      obtain ⟨⟨L1m, hL1m, hm1m⟩, ⟨L1p, hL1p, hm1p⟩⟩ :=
        junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
          (by dsimp [σ]; linarith) h1 h12 h2 h20
          (by linarith : α 0 + 360 < β 0 + 360) (by linarith : β 0 + 360 ≤ α 1 + 360)
          (by dsimp [σ, g₁] at hg1_le ⊢; linarith)
          (by dsimp [σ]; linarith [(hαβ 1).2.2.2, hg1_le])
          (by dsimp [σ]; linarith [(hαβ 2).2.2.2, hg1_le])
          (by dsimp [σ, v₁, g₀] at hv1 ⊢; linarith)
          (by dsimp [σ, v₂, g₂] at hv2 ⊢; linarith)
          (by dsimp [σ, g₁] at hg1_le ⊢; linarith)
          (by dsimp [σ, g₂] at hg2_le ⊢; linarith)
          (by dsimp [σ, g₀] at hg0_le ⊢; linarith)
          (fun z hz => by
            rcases hcov3 z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hsz, hav0, hav1, hav2⟩
            · exact Or.inr (Or.inr (Or.inl fun θ hθ => hz0 θ (by rwa [openArcDeg_add360_light] at hθ)))
            · exact Or.inl hz1
            · exact Or.inr (Or.inl hz2)
            · refine Or.inr (Or.inr (Or.inr ⟨az, bz, hab, hsz, hav1, hav2, fun θ hθ => ?_⟩))
              rw [openArcDeg_add360_self]; exact hav0 θ hθ)
      obtain ⟨⟨L2m, hL2m, hm2m⟩, ⟨L2p, hL2p, hm2p⟩⟩ :=
        junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
          (by dsimp [σ]; linarith) h2 h20
          (by linarith : α 0 + 360 < β 0 + 360) (by linarith : β 0 + 360 ≤ α 1 + 360)
          (by linarith : α 1 + 360 < β 1 + 360) (by linarith : β 1 + 360 ≤ α 2 + 360)
          (by dsimp [σ, g₂] at hg2_le ⊢; linarith)
          (by dsimp [σ]; linarith [(hαβ 2).2.2.2, hg2_le])
          (by dsimp [σ]; linarith [(hαβ 0).2.2.2, hg2_le])
          (by dsimp [σ, v₂, g₁] at hv2 ⊢; linarith)
          (by dsimp [σ, v₀, g₀] at hv0 ⊢; linarith)
          (by dsimp [σ, g₂] at hg2_le ⊢; linarith)
          (by dsimp [σ, g₀] at hg0_le ⊢; linarith)
          (by dsimp [σ, g₁] at hg1_le ⊢; linarith)
          (fun z hz => by
            rcases hcov3 z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hsz, hav0, hav1, hav2⟩
            · exact Or.inr (Or.inl fun θ hθ => hz0 θ (by rwa [openArcDeg_add360_light] at hθ))
            · exact Or.inr (Or.inr (Or.inl fun θ hθ => hz1 θ (by rwa [openArcDeg_add360_light] at hθ)))
            · exact Or.inl hz2
            · refine Or.inr (Or.inr (Or.inr ⟨az, bz, hab, hsz, hav2, fun θ hθ => ?_, fun θ hθ => ?_⟩))
              · rw [openArcDeg_add360_self]; exact hav0 θ hθ
              · rw [openArcDeg_add360_self]; exact hav1 θ hθ)
      let s0 := (β 0 + α 1) / 2
      let s1 := (β 1 + α 2) / 2
      let s2 := (β 2 + (α 0 + 360)) / 2
      have hv0' : v₀ ≤ 90 - φ := by dsimp [v₀]; linarith [(hαβ 0).2.2.2]
      have hv1' : v₁ ≤ 90 - φ := by dsimp [v₁]; linarith [(hαβ 1).2.2.2]
      have hv2' : v₂ ≤ 90 - φ := by dsimp [v₂]; linarith [(hαβ 2).2.2.2]
      have hsp1 : (s1 - 90) - s0 ≤ 90 := by dsimp [s0, s1, v₁, g₀, g₁] at hv1' hg0_le hg1_le ⊢; linarith
      have hsp2 : (s2 - 90) - s1 ≤ 90 := by dsimp [s1, s2, v₂, g₁, g₂] at hv2' hg1_le hg2_le ⊢; linarith
      have hsp3 : (s0 - 90) + 360 - s2 ≤ 90 := by dsimp [s0, s2, v₀, g₂, g₀] at hv0' hg2_le hg0_le ⊢; linarith
      let n : ℤ := ⌊(21 * τ - (s0 - 90)) / 360⌋ + 1
      have hlo : 21 * τ < (s0 - 90) + 360 * (n : ℝ) := by
        dsimp [n]; push_cast; linarith [Int.lt_floor_add_one ((21 * τ - (s0 - 90)) / 360)]
      have hhi : (s0 - 90) + 360 * (n : ℝ) ≤ 21 * τ + 360 := by
        dsimp [n]; push_cast; linarith [Int.floor_le ((21 * τ - (s0 - 90)) / 360)]
      by_cases hc0 : (s0 - 90) + 360 * (n : ℝ) < w - 21 * τ
      · refine ⟨L0p, hL0p, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm0p x hx
        exact (bands_shift_360 hN360 x (k + n)).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s0] at hk1 hlo ⊢; push_cast; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s0] at hk2 hc0 ⊢; push_cast; linarith⟩
      push Not at hc0
      have hlo5 : 21 * τ < s2 + 360 * ((n - 1 : ℤ) : ℝ) := by push_cast; linarith [hsp3]
      by_cases hc5 : s2 + 360 * ((n - 1 : ℤ) : ℝ) < w - 21 * τ
      · refine ⟨L2m, hL2m, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm2m x hx
        exact (bands_shift_360 hN360 x (k + (n - 1))).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s2] at hk1 hlo5 ⊢; push_cast at hlo5 ⊢; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s2] at hk2 hc5 ⊢; push_cast at hc5 ⊢; linarith⟩
      push Not at hc5
      have hlo4 : 21 * τ < (s2 - 90) + 360 * ((n - 1 : ℤ) : ℝ) := by push_cast at hc5 ⊢; linarith
      by_cases hc4 : (s2 - 90) + 360 * ((n - 1 : ℤ) : ℝ) < w - 21 * τ
      · refine ⟨L2p, hL2p, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm2p x hx
        exact (bands_shift_360 hN360 x (k + (n - 1))).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s2] at hk1 hlo4 ⊢; push_cast at hlo4 ⊢; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s2] at hk2 hc4 ⊢; push_cast at hc4 ⊢; linarith⟩
      push Not at hc4
      have hlo3 : 21 * τ < s1 + 360 * ((n - 1 : ℤ) : ℝ) := by push_cast at hc4 ⊢; linarith [hsp2]
      by_cases hc3 : s1 + 360 * ((n - 1 : ℤ) : ℝ) < w - 21 * τ
      · refine ⟨L1m, hL1m, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm1m x hx
        exact (bands_shift_360 hN360 x (k + (n - 1))).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s1] at hk1 hlo3 ⊢; push_cast at hlo3 ⊢; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s1] at hk2 hc3 ⊢; push_cast at hc3 ⊢; linarith⟩
      push Not at hc3
      have hlo2 : 21 * τ < (s1 - 90) + 360 * ((n - 1 : ℤ) : ℝ) := by push_cast at hc3 ⊢; linarith
      by_cases hc2 : (s1 - 90) + 360 * ((n - 1 : ℤ) : ℝ) < w - 21 * τ
      · refine ⟨L1p, hL1p, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm1p x hx
        exact (bands_shift_360 hN360 x (k + (n - 1))).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s1] at hk1 hlo2 ⊢; push_cast at hlo2 ⊢; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s1] at hk2 hc2 ⊢; push_cast at hc2 ⊢; linarith⟩
      push Not at hc2
      have hlo1 : 21 * τ < s0 + 360 * ((n - 1 : ℤ) : ℝ) := by push_cast at hc2 ⊢; linarith [hsp1]
      by_cases hc1 : s0 + 360 * ((n - 1 : ℤ) : ℝ) < w - 21 * τ
      · refine ⟨L0m, hL0m, fun x hx => ?_⟩
        obtain ⟨k, hk1, hk2⟩ := hm0m x hx
        exact (bands_shift_360 hN360 x (k + (n - 1))).mp
          ⟨0, by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s0] at hk1 hlo1 ⊢; push_cast at hlo1 ⊢; linarith,
              by simp only [Int.cast_zero, zero_mul, zero_add]; dsimp [σ, s0] at hk2 hc1 ⊢; push_cast at hc1 ⊢; linarith⟩
      exfalso; push_cast at hc1; linarith

private lemma small_upper {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 45)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set ℝ) (η : ℝ),
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < 180 - φ + ε := by
  let δ := min (ε / 2) (φ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδφ : δ ≤ φ / 2 := min_le_right _ _
  let w := 180 - φ + δ
  have hw : 180 - φ < w := by dsimp [w]; linarith
  have hw' : w < 180 := by dsimp [w]; linarith
  obtain ⟨η, hη, hη', hserve⟩ := long_arc_uniform hφ hφ' hw hw'
  have hN : ((1 : ℕ) : ℝ) * 360 = 360 := by norm_num
  refine ⟨bands 360 w, η, ⟨hη, hη', bands_circle hN, hserve⟩, ?_⟩
  have hm := bands_measure (by norm_num : (0 : ℝ) < 360)
    (show 0 ≤ w by linarith) (show w ≤ 360 by linarith) hN
  norm_num at hm
  dsimp [w] at hm
  linarith

private lemma open_interval_hits_mesh {d δ a b : ℝ} (hd : 0 < d) (hgap : d < b - a) :
    ∃ j : ℤ, a < (j : ℝ) * d + δ / 2 ∧ (j : ℝ) * d + δ / 2 < b := by
  let j : ℤ := ⌊(a - δ / 2) / d⌋ + 1
  refine ⟨j, ?_, ?_⟩
  · have h1 := Int.lt_floor_add_one ((a - δ / 2) / d)
    have h2 : a - δ / 2 < (j : ℝ) * d := by
      dsimp [j]; push_cast
      have := (div_lt_iff₀ hd).mp h1
      linarith
    linarith
  · have h1 := Int.floor_le ((a - δ / 2) / d)
    have h2 : (⌊(a - δ / 2) / d⌋ : ℝ) * d ≤ a - δ / 2 := (le_div_iff₀ hd).mp h1
    dsimp [j]; push_cast; linarith

private lemma mesh_r2_impossible {φ w δ d τ : ℝ} {α β : Fin 2 → ℝ}
    (hφ : 45 < φ) (hφ' : φ ≤ 60) (hd : 0 < d) (hτ : 0 < τ)
    (hm1 : 1000 * τ ≤ w - (90 - φ)) (hm2 : 1000 * τ ≤ 2 * φ - 90 - d)
    (hαβ : ∀ i : Fin 2, 90 - 6 * τ ≤ β i - α i ∧ β i - α i ≤ 180 - φ)
    (hA : ∀ x : ℝ, 100 * τ < x → x < w - 100 * τ →
      ∃ i : Fin 2, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90)
    (hM : ∀ j : ℤ,
      ∃ i : Fin 2, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ (j : ℝ) * d + δ / 2 ∧
        (j : ℝ) * d + δ / 2 ≤ β i - 90 + 3 * τ + (k : ℝ) * 90) : False := by
  let r0 := 90 - φ
  let s₀ := α 0 - 3 * τ
  let len₀ := (β 0 - α 0 - 90) + 6 * τ
  let s₁ := α 1 - 3 * τ
  let len₁ := (β 1 - α 1 - 90) + 6 * τ
  have hl0 : 0 ≤ len₀ ∧ len₀ ≤ r0 + 6 * τ :=
    ⟨by dsimp [len₀]; linarith [(hαβ 0).1], by dsimp [len₀, r0]; linarith [(hαβ 0).2]⟩
  have hl1 : 0 ≤ len₁ ∧ len₁ ≤ r0 + 6 * τ :=
    ⟨by dsimp [len₁]; linarith [(hαβ 1).1], by dsimp [len₁, r0]; linarith [(hαβ 1).2]⟩
  let q : ℤ := ⌊(s₁ - s₀) / 90⌋
  let t₁ := s₁ - (q : ℝ) * 90
  have ht1_lo : s₀ ≤ t₁ := by dsimp [t₁, q]; linarith [Int.floor_le ((s₁ - s₀) / 90)]
  have ht1_hi : t₁ < s₀ + 90 := by dsimp [t₁, q]; linarith [Int.lt_floor_add_one ((s₁ - s₀) / 90)]
  let cov (x : ℝ) : Prop :=
    (∃ k : ℤ, s₀ + (k : ℝ) * 90 ≤ x ∧ x ≤ s₀ + len₀ + (k : ℝ) * 90) ∨
    (∃ k : ℤ, t₁ + (k : ℝ) * 90 ≤ x ∧ x ≤ t₁ + len₁ + (k : ℝ) * 90)
  have hcov_of : ∀ x : ℝ,
      (∃ i : Fin 2, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90) →
      cov x := by
    rintro x ⟨i, k, h1, h2⟩
    fin_cases i
    · change α 0 - 3 * τ + (k : ℝ) * 90 ≤ x at h1
      change x ≤ β 0 - 90 + 3 * τ + (k : ℝ) * 90 at h2
      exact Or.inl ⟨k, h1, by dsimp [s₀, len₀]; linarith⟩
    · change α 1 - 3 * τ + (k : ℝ) * 90 ≤ x at h1
      change x ≤ β 1 - 90 + 3 * τ + (k : ℝ) * 90 at h2
      exact Or.inr ⟨k + q, by dsimp [t₁, s₁]; push_cast; linarith,
        by dsimp [t₁, s₁, len₁]; push_cast; linarith⟩
  have hA' : ∀ x : ℝ, 100 * τ < x → x < w - 100 * τ → cov x :=
    fun x h1 h2 => hcov_of x (hA x h1 h2)
  have hno_gap : ∀ a b : ℝ, d < b - a → ∃ x ∈ Set.Ioo a b, cov x := by
    intro a b hab
    obtain ⟨j, hj1, hj2⟩ := open_interval_hits_mesh hd hab (δ := δ)
    exact ⟨(j : ℝ) * d + δ / 2, ⟨hj1, hj2⟩, hcov_of _ (hM j)⟩
  by_cases htouch1 : t₁ ≤ s₀ + len₀
  · let R := max (s₀ + len₀) (t₁ + len₁)
    have hR_le : R ≤ s₀ + len₀ + len₁ := max_le (by linarith) (by linarith)
    have hgap_big : d < (s₀ + 90) - R := by dsimp [r0] at hl0 hl1 hm2; linarith
    obtain ⟨x, ⟨hx1, hx2⟩, hxc⟩ := hno_gap R (s₀ + 90) hgap_big
    rcases hxc with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [le_max_left (s₀ + len₀) (t₁ + len₁)]
        have h2 : (k : ℝ) < 1 := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast h1
        have : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      subst hk0; simp at hk2; linarith [le_max_left (s₀ + len₀) (t₁ + len₁)]
    · have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [le_max_right (s₀ + len₀) (t₁ + len₁)]
        have h2 : (k : ℝ) < 1 := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast h1
        have : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      subst hk0; simp at hk2; linarith [le_max_right (s₀ + len₀) (t₁ + len₁)]
  by_cases htouch2 : s₀ + 90 ≤ t₁ + len₁
  · let R := max (t₁ + len₁) (s₀ + 90 + len₀)
    have hR_le : R ≤ t₁ + len₁ + len₀ := max_le (by linarith) (by linarith)
    have hgap_big : d < (t₁ + 90) - R := by dsimp [r0] at hl0 hl1 hm2; linarith
    obtain ⟨x, ⟨hx1, hx2⟩, hxc⟩ := hno_gap R (t₁ + 90) hgap_big
    rcases hxc with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · have hk1' : k = 1 := by
        have h1 : (0 : ℝ) < (k : ℝ) := by linarith [le_max_right (t₁ + len₁) (s₀ + 90 + len₀)]
        have h2 : (k : ℝ) < 2 := by linarith
        have : (0 : ℤ) < k := by exact_mod_cast h1
        have : k < (2 : ℤ) := by exact_mod_cast h2
        omega
      subst hk1'; simp at hk2; linarith [le_max_right (t₁ + len₁) (s₀ + 90 + len₀)]
    · have hk0 : k = 0 := by
        have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [le_max_left (t₁ + len₁) (s₀ + 90 + len₀)]
        have h2 : (k : ℝ) < 1 := by linarith
        have : (-1 : ℤ) < k := by exact_mod_cast h1
        have : k < (1 : ℤ) := by exact_mod_cast h2
        omega
      subst hk0; simp at hk2; linarith [le_max_left (t₁ + len₁) (s₀ + 90 + len₀)]
  · push Not at htouch1 htouch2
    -- Disjoint mod 90: neither interval can contain all of `(100τ, w - 100τ)`, so an uncovered gap intersects it!
    have hgap1_unc : ∀ (k : ℤ) (z : ℝ), s₀ + len₀ + (k : ℝ) * 90 < z → z < t₁ + (k : ℝ) * 90 → ¬ cov z := by
      intro k z hz1 hz2 hzc
      rcases hzc with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
      · have hmk : m = k := by
          have h1 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((m - k : ℤ) : ℝ) < 1 := by push_cast; linarith
          have : (-1 : ℤ) < m - k := by exact_mod_cast h1
          have : m - k < (1 : ℤ) := by exact_mod_cast h2
          omega
        subst hmk; linarith
      · have hmk : m = k := by
          have h1 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((m - k : ℤ) : ℝ) < 1 := by push_cast; linarith
          have : (-1 : ℤ) < m - k := by exact_mod_cast h1
          have : m - k < (1 : ℤ) := by exact_mod_cast h2
          omega
        subst hmk; linarith
    have hgap2_unc : ∀ (k : ℤ) (z : ℝ), t₁ + len₁ + (k : ℝ) * 90 < z → z < s₀ + 90 + (k : ℝ) * 90 → ¬ cov z := by
      intro k z hz1 hz2 hzc
      rcases hzc with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
      · have hmk : m = k + 1 := by
          have h1 : (0 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((m - k : ℤ) : ℝ) < 2 := by push_cast; linarith
          have : (0 : ℤ) < m - k := by exact_mod_cast h1
          have : m - k < (2 : ℤ) := by exact_mod_cast h2
          omega
        rw [hmk] at hm1; push_cast at hm1; linarith
      · have hmk : m = k := by
          have h1 : (-1 : ℝ) < ((m - k : ℤ) : ℝ) := by push_cast; linarith
          have h2 : ((m - k : ℤ) : ℝ) < 1 := by push_cast; linarith
          have : (-1 : ℤ) < m - k := by exact_mod_cast h1
          have : m - k < (1 : ℤ) := by exact_mod_cast h2
          omega
        subst hmk; linarith
    let x₀ := w / 2
    have hx0_1 : 100 * τ < x₀ := by dsimp [x₀]; linarith
    have hx0_2 : x₀ < w - 100 * τ := by dsimp [x₀]; linarith
    rcases hA' x₀ hx0_1 hx0_2 with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · have hlen_lt : len₀ < w - 200 * τ := by dsimp [r0] at hl0; linarith
      by_cases hright : s₀ + len₀ + (k : ℝ) * 90 < w - 100 * τ
      · let y := min (w - 100 * τ) (t₁ + (k : ℝ) * 90)
        have hylt : s₀ + len₀ + (k : ℝ) * 90 < y := lt_min hright (by linarith)
        let z := (s₀ + len₀ + (k : ℝ) * 90 + y) / 2
        exact hgap1_unc k z (by dsimp [z]; linarith)
          (by dsimp [z]; linarith [min_le_right (w - 100 * τ) (t₁ + (k : ℝ) * 90)])
          (hA' z (by dsimp [z]; linarith) (by dsimp [z]; linarith [min_le_left (w - 100 * τ) (t₁ + (k : ℝ) * 90)]))
      · push Not at hright
        have hleft : 100 * τ < s₀ + (k : ℝ) * 90 := by linarith
        let y := max (100 * τ) (t₁ + len₁ + ((k - 1 : ℤ) : ℝ) * 90)
        have hylt : y < s₀ + (k : ℝ) * 90 := max_lt hleft (by push_cast; linarith)
        let z := (y + (s₀ + (k : ℝ) * 90)) / 2
        exact hgap2_unc (k - 1) z
          (by dsimp [z]; linarith [le_max_right (100 * τ) (t₁ + len₁ + ((k - 1 : ℤ) : ℝ) * 90)])
          (by dsimp [z]; push_cast; linarith)
          (hA' z (by dsimp [z]; linarith [le_max_left (100 * τ) (t₁ + len₁ + ((k - 1 : ℤ) : ℝ) * 90)])
            (by dsimp [z]; linarith))
    · have hlen_lt : len₁ < w - 200 * τ := by dsimp [r0] at hl1; linarith
      by_cases hright : t₁ + len₁ + (k : ℝ) * 90 < w - 100 * τ
      · let y := min (w - 100 * τ) (s₀ + 90 + (k : ℝ) * 90)
        have hylt : t₁ + len₁ + (k : ℝ) * 90 < y := lt_min hright (by linarith)
        let z := (t₁ + len₁ + (k : ℝ) * 90 + y) / 2
        exact hgap2_unc k z (by dsimp [z]; linarith)
          (by dsimp [z]; linarith [min_le_right (w - 100 * τ) (s₀ + 90 + (k : ℝ) * 90)])
          (hA' z (by dsimp [z]; linarith) (by dsimp [z]; linarith [min_le_left (w - 100 * τ) (s₀ + 90 + (k : ℝ) * 90)]))
      · push Not at hright
        have hleft : 100 * τ < t₁ + (k : ℝ) * 90 := by linarith
        let y := max (100 * τ) (s₀ + len₀ + (k : ℝ) * 90)
        have hylt : y < t₁ + (k : ℝ) * 90 := max_lt hleft (by linarith)
        let z := (y + (t₁ + (k : ℝ) * 90)) / 2
        exact hgap1_unc k z
          (by dsimp [z]; linarith [le_max_right (100 * τ) (s₀ + len₀ + (k : ℝ) * 90)])
          (by dsimp [z]; linarith)
          (hA' z (by dsimp [z]; linarith [le_max_left (100 * τ) (s₀ + len₀ + (k : ℝ) * 90)])
            (by dsimp [z]; linarith))

private lemma mesh_r3_serves {C : Set (Euc 2)} {φ w δ d τ : ℝ} {α β : Fin 3 → ℝ}
    (hφ : 45 < φ) (hφ' : φ ≤ 60) (hd : 0 < d) (hτ : 0 < τ)
    (hm1 : 1000 * τ ≤ w - (90 - φ)) (hm2 : 1000 * τ ≤ 2 * φ - 90 - d)
    (hm4 : 1000 * τ ≤ φ - w)
    (hαβ : ∀ i : Fin 3, 90 - 6 * τ ≤ β i - α i ∧ β i - α i ≤ 180 - φ)
    (h01 : β 0 ≤ α 1) (h12 : β 1 ≤ α 2) (h20 : β 2 ≤ α 0 + 360)
    (hcover : ∀ z ∈ frontier C,
      (∃ i : Fin 3, ∀ θ : ℝ,
        unitVecDeg θ ∈ openArcDeg (β i + 90) (180 - (β i - α i)) →
          Illuminates C (unitVecDeg θ) z) ∨
      (∃ az bz : ℝ, 0 ≤ bz - az ∧ bz - az < 90 - 6 * τ ∧
        (∀ θ : ℝ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) →
          Illuminates C (unitVecDeg θ) z) ∧
        (∀ i : Fin 3, ∀ θ ∈ Set.Icc az bz,
          unitVecDeg θ ∉ openArcDeg (α i) (β i - α i))))
    (hA : ∀ x : ℝ, 100 * τ < x → x < w - 100 * τ →
      ∃ i : Fin 3, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90)
    (hM : ∀ j : ℤ,
      ∃ i : Fin 3, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ (j : ℝ) * d + δ / 2 ∧
        (j : ℝ) * d + δ / 2 ≤ β i - 90 + 3 * τ + (k : ℝ) * 90) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
      ∀ s : ℝ, IsMissedStartGain L τ s → s ∈ bands 180 w ∪ bands d δ := by
  have hN180 : ((2 : ℕ) : ℝ) * 180 = 360 := by norm_num
  let r0 := 90 - φ
  have h0 : α 0 < β 0 := by linarith [(hαβ 0).1]
  have h1 : α 1 < β 1 := by linarith [(hαβ 1).1]
  have h2 : α 2 < β 2 := by linarith [(hαβ 2).1]
  let v₀ := β 0 - α 0 - 90
  let v₁ := β 1 - α 1 - 90
  let v₂ := β 2 - α 2 - 90
  let g₀ := α 1 - β 0
  let g₁ := α 2 - β 1
  let g₂ := α 0 + 360 - β 2
  have hv_lo : -6 * τ ≤ v₀ ∧ -6 * τ ≤ v₁ ∧ -6 * τ ≤ v₂ :=
    ⟨by dsimp [v₀]; linarith [(hαβ 0).1], by dsimp [v₁]; linarith [(hαβ 1).1],
     by dsimp [v₂]; linarith [(hαβ 2).1]⟩
  have hv_hi : v₀ ≤ r0 ∧ v₁ ≤ r0 ∧ v₂ ≤ r0 :=
    ⟨by dsimp [v₀, r0]; linarith [(hαβ 0).2], by dsimp [v₁, r0]; linarith [(hαβ 1).2],
     by dsimp [v₂, r0]; linarith [(hαβ 2).2]⟩
  have hsum90 : v₀ + g₀ + v₁ + g₁ + v₂ + g₂ = 90 := by dsimp [v₀, v₁, v₂, g₀, g₁, g₂]; ring
  let p₀ := α 0
  let p₁ := α 0 + (v₀ + g₀)
  let p₂ := α 0 + (v₀ + g₀) + (v₁ + g₁)
  let covered (x : ℝ) : Prop :=
    ∃ i : Fin 3, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90
  have hgap_unc : ∀ (pA vA gA pB vB gB pC vC gC : ℝ),
      -6 * τ ≤ vA → -6 * τ ≤ vB → -6 * τ ≤ vC →
      0 ≤ gA → 0 ≤ gB → 0 ≤ gC →
      vA + gA + vB + gB + vC + gC = 90 →
      pB = pA + vA + gA → pC = pB + vB + gB →
      ∀ x : ℝ, pA + vA + 15 * τ < x → x < pB - 15 * τ →
        (∀ k : ℤ, ¬ (pA - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ pA + vA + 3 * τ + (k : ℝ) * 90)) ∧
        (∀ k : ℤ, ¬ (pB - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ pB + vB + 3 * τ + (k : ℝ) * 90)) ∧
        (∀ k : ℤ, ¬ (pC - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ pC + vC + 3 * τ + (k : ℝ) * 90)) := by
    intro pA vA gA pB vB gB pC vC gC hvA hvB hvC hgA hgB hgC htot hpB hpC x hx1 hx2
    refine ⟨fun k ⟨hk1, hk2⟩ => ?_, fun k ⟨hk1, hk2⟩ => ?_, fun k ⟨hk1, hk2⟩ => ?_⟩
    · have hk : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
        have : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      subst hk; simp at hk2; linarith
    · have hk : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast (by linarith : (-1 : ℝ) < (k : ℝ))
        have : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      subst hk; simp at hk1; linarith
    · have hk : k = 0 ∨ k = -1 := by
        have : (-2 : ℤ) < k := by exact_mod_cast (by linarith : (-2 : ℝ) < (k : ℝ))
        have : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
        omega
      rcases hk with rfl | rfl
      · simp at hk1; linarith
      · simp at hk2; linarith
  have hcov_p : ∀ x : ℝ, covered x →
      (∃ k : ℤ, p₀ - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ p₀ + v₀ + 3 * τ + (k : ℝ) * 90) ∨
      (∃ k : ℤ, p₁ - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ p₁ + v₁ + 3 * τ + (k : ℝ) * 90) ∨
      (∃ k : ℤ, p₂ - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ p₂ + v₂ + 3 * τ + (k : ℝ) * 90) := by
    rintro x ⟨i, k, h1', h2'⟩
    fin_cases i
    · change α 0 - 3 * τ + (k : ℝ) * 90 ≤ x at h1'
      change x ≤ β 0 - 90 + 3 * τ + (k : ℝ) * 90 at h2'
      exact Or.inl ⟨k, h1', by dsimp [p₀, v₀]; linarith⟩
    · change α 1 - 3 * τ + (k : ℝ) * 90 ≤ x at h1'
      change x ≤ β 1 - 90 + 3 * τ + (k : ℝ) * 90 at h2'
      exact Or.inr (Or.inl ⟨k + 1, by dsimp [p₁, v₀, g₀]; push_cast; linarith,
        by dsimp [p₁, v₀, v₁, g₀]; push_cast; linarith⟩)
    · change α 2 - 3 * τ + (k : ℝ) * 90 ≤ x at h1'
      change x ≤ β 2 - 90 + 3 * τ + (k : ℝ) * 90 at h2'
      exact Or.inr (Or.inr ⟨k + 2, by dsimp [p₂, v₀, v₁, g₀, g₁]; push_cast; linarith,
        by dsimp [p₂, v₀, v₁, v₂, g₀, g₁]; push_cast; linarith⟩)
  have hG0_unc : ∀ x : ℝ, p₀ + v₀ + 15 * τ < x → x < p₁ - 15 * τ → ¬ covered x := by
    intro x hx1 hx2 hxc
    have hu := hgap_unc p₀ v₀ g₀ p₁ v₁ g₁ p₂ v₂ g₂ hv_lo.1 hv_lo.2.1 hv_lo.2.2
      (by dsimp [g₀]; linarith) (by dsimp [g₁]; linarith) (by dsimp [g₂]; linarith)
      hsum90 (by dsimp [p₀, p₁]; ring) (by dsimp [p₁, p₂]; ring) x hx1 hx2
    rcases hcov_p x hxc with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hu.1 k hk
    · exact hu.2.1 k hk
    · exact hu.2.2 k hk
  have hG1_unc : ∀ x : ℝ, p₁ + v₁ + 15 * τ < x → x < p₂ - 15 * τ → ¬ covered x := by
    intro x hx1 hx2 hxc
    have hu := hgap_unc p₁ v₁ g₁ p₂ v₂ g₂ (p₀ + 90) v₀ g₀ hv_lo.2.1 hv_lo.2.2 hv_lo.1
      (by dsimp [g₁]; linarith) (by dsimp [g₂]; linarith) (by dsimp [g₀]; linarith)
      (by linarith) (by dsimp [p₁, p₂]; ring) (by dsimp [p₀, p₂, v₀, v₁, v₂, g₀, g₁, g₂]; ring) x hx1 hx2
    rcases hcov_p x hxc with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hu.2.2 (k - 1) ⟨by push_cast; linarith [hk.1], by push_cast; linarith [hk.2]⟩
    · exact hu.1 k hk
    · exact hu.2.1 k hk
  have hG2_unc : ∀ x : ℝ, p₂ + v₂ + 15 * τ < x → x < p₀ + 90 - 15 * τ → ¬ covered x := by
    intro x hx1 hx2 hxc
    have hu := hgap_unc p₂ v₂ g₂ (p₀ + 90) v₀ g₀ (p₁ + 90) v₁ g₁ hv_lo.2.2 hv_lo.1 hv_lo.2.1
      (by dsimp [g₂]; linarith) (by dsimp [g₀]; linarith) (by dsimp [g₁]; linarith)
      (by linarith) (by dsimp [p₀, p₂, v₀, v₁, v₂, g₀, g₁, g₂]; ring) (by dsimp [p₀, p₁]; ring) x hx1 hx2
    rcases hcov_p x hxc with ⟨k, hk⟩ | ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hu.2.1 (k - 1) ⟨by push_cast; linarith [hk.1], by push_cast; linarith [hk.2]⟩
    · exact hu.2.2 (k - 1) ⟨by push_cast; linarith [hk.1], by push_cast; linarith [hk.2]⟩
    · exact hu.1 k hk
  have hg0_le : g₀ ≤ d + 30 * τ := by
    by_contra! hgt
    obtain ⟨j, hj1, hj2⟩ := open_interval_hits_mesh hd
      (show d < (p₁ - 15 * τ) - (p₀ + v₀ + 15 * τ) by dsimp [p₀, p₁]; linarith) (δ := δ)
    exact hG0_unc _ hj1 hj2 (hM j)
  have hg1_le : g₁ ≤ d + 30 * τ := by
    by_contra! hgt
    obtain ⟨j, hj1, hj2⟩ := open_interval_hits_mesh hd
      (show d < (p₂ - 15 * τ) - (p₁ + v₁ + 15 * τ) by dsimp [p₁, p₂]; linarith) (δ := δ)
    exact hG1_unc _ hj1 hj2 (hM j)
  have hg2_le : g₂ ≤ d + 30 * τ := by
    by_contra! hgt
    obtain ⟨j, hj1, hj2⟩ := open_interval_hits_mesh hd
      (show d < (p₀ + 90 - 15 * τ) - (p₂ + v₂ + 15 * τ) by dsimp [p₀, p₂, v₀, v₁, v₂, g₀, g₁, g₂]; linarith)
      (δ := δ)
    exact hG2_unc _ hj1 hj2 (hM j)
  have hcov_per : ∀ x : ℝ, ∀ k : ℤ, covered (x + (k : ℝ) * 90) ↔ covered x := by
    intro x k; constructor
    · rintro ⟨i, m, h1', h2'⟩; exact ⟨i, m - k, by push_cast; linarith, by push_cast; linarith⟩
    · rintro ⟨i, m, h1', h2'⟩; exact ⟨i, m + k, by push_cast; linarith, by push_cast; linarith⟩
  have hjunc_ex :
      (∃ k : ℤ, 100 * τ < p₀ + v₀ + 15 * τ + (k : ℝ) * 90 ∧
        p₀ + v₀ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ ∧ g₀ ≤ 30 * τ) ∨
      (∃ k : ℤ, 100 * τ < p₁ + v₁ + 15 * τ + (k : ℝ) * 90 ∧
        p₁ + v₁ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ ∧ g₁ ≤ 30 * τ) ∨
      (∃ k : ℤ, 100 * τ < p₂ + v₂ + 15 * τ + (k : ℝ) * 90 ∧
        p₂ + v₂ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ ∧ g₂ ≤ 30 * τ) := by
    let x₀ := 101 * τ
    have hx0_1 : 100 * τ < x₀ := by dsimp [x₀]; linarith
    have hx0_2 : x₀ < w - 100 * τ := by dsimp [x₀]; linarith
    rcases hcov_p x₀ (hA x₀ hx0_1 hx0_2) with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · left
      have h1' : 100 * τ < p₀ + v₀ + 15 * τ + (k : ℝ) * 90 := by dsimp [x₀] at hk2; linarith
      have h2' : p₀ + v₀ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ := by
        dsimp [x₀, r0] at hk1 hv_hi ⊢; linarith
      refine ⟨k, h1', h2', ?_⟩
      by_contra! hgt
      let z := (p₀ + v₀ + 15 * τ + min (p₁ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)) / 2
      have hmin_gt : p₀ + v₀ + 15 * τ < min (p₁ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90) :=
        lt_min (by dsimp [p₀, p₁]; linarith) (by linarith)
      have hz_unc : ¬ covered (z + (k : ℝ) * 90) := by
        rw [hcov_per]
        exact hG0_unc z (by dsimp [z]; linarith)
          (by dsimp [z]; linarith [min_le_left (p₁ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)])
      exact hz_unc (hA _ (by dsimp [z]; linarith)
        (by dsimp [z]; linarith [min_le_right (p₁ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)]))
    · right; left
      have h1' : 100 * τ < p₁ + v₁ + 15 * τ + (k : ℝ) * 90 := by dsimp [x₀] at hk2; linarith
      have h2' : p₁ + v₁ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ := by
        dsimp [x₀, r0] at hk1 hv_hi ⊢; linarith
      refine ⟨k, h1', h2', ?_⟩
      by_contra! hgt
      let z := (p₁ + v₁ + 15 * τ + min (p₂ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)) / 2
      have hmin_gt : p₁ + v₁ + 15 * τ < min (p₂ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90) :=
        lt_min (by dsimp [p₁, p₂]; linarith) (by linarith)
      have hz_unc : ¬ covered (z + (k : ℝ) * 90) := by
        rw [hcov_per]
        exact hG1_unc z (by dsimp [z]; linarith)
          (by dsimp [z]; linarith [min_le_left (p₂ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)])
      exact hz_unc (hA _ (by dsimp [z]; linarith)
        (by dsimp [z]; linarith [min_le_right (p₂ - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)]))
    · right; right
      have h1' : 100 * τ < p₂ + v₂ + 15 * τ + (k : ℝ) * 90 := by dsimp [x₀] at hk2; linarith
      have h2' : p₂ + v₂ + 15 * τ + (k : ℝ) * 90 < w - 100 * τ := by
        dsimp [x₀, r0] at hk1 hv_hi ⊢; linarith
      refine ⟨k, h1', h2', ?_⟩
      by_contra! hgt
      let z := (p₂ + v₂ + 15 * τ + min (p₀ + 90 - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)) / 2
      have hmin_gt : p₂ + v₂ + 15 * τ < min (p₀ + 90 - 15 * τ) (w - 100 * τ - (k : ℝ) * 90) :=
        lt_min (by dsimp [p₀, p₂, v₀, v₁, v₂, g₀, g₁, g₂]; linarith) (by linarith)
      have hz_unc : ¬ covered (z + (k : ℝ) * 90) := by
        rw [hcov_per]
        exact hG2_unc z (by dsimp [z]; linarith)
          (by dsimp [z]; linarith [min_le_left (p₀ + 90 - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)])
      exact hz_unc (hA _ (by dsimp [z]; linarith)
        (by dsimp [z]; linarith [min_le_right (p₀ + 90 - 15 * τ) (w - 100 * τ - (k : ℝ) * 90)]))
  let σ := 20 * τ
  have hcov3 : ∀ z ∈ frontier C,
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β 0 + 90) (180 - (β 0 - α 0)) → Illuminates C (unitVecDeg θ) z) ∨
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β 1 + 90) (180 - (β 1 - α 1)) → Illuminates C (unitVecDeg θ) z) ∨
      (∀ θ, unitVecDeg θ ∈ openArcDeg (β 2 + 90) (180 - (β 2 - α 2)) → Illuminates C (unitVecDeg θ) z) ∨
      (∃ az bz : ℝ, az ≤ bz ∧
        (∀ θ, unitVecDeg θ ∈ openArcDeg (bz + 90) (180 - (bz - az)) → Illuminates C (unitVecDeg θ) z) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 0) (β 0 - α 0)) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 1) (β 1 - α 1)) ∧
        (∀ θ ∈ Set.Icc az bz, unitVecDeg θ ∉ openArcDeg (α 2) (β 2 - α 2))) := fun z hz => by
    rcases hcover z hz with ⟨i, hi⟩ | ⟨az, bz, h0', _, hserve, hav⟩
    · fin_cases i
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr ⟨az, bz, by linarith, hserve, hav 0, hav 1, hav 2⟩))
  have hpick_lift : ∀ s : ℝ, (∃ m : ℤ, 85 * τ < s + (m : ℝ) * 90 ∧ s + (m : ℝ) * 90 < w - 100 * τ) →
      (∃ j : ℤ, 85 * τ < s + (j : ℝ) * 180 ∧ s + (j : ℝ) * 180 < w - 100 * τ) ∨
      (∃ j : ℤ, 85 * τ < (s - 90) + (j : ℝ) * 180 ∧ (s - 90) + (j : ℝ) * 180 < w - 100 * τ) := by
    rintro s ⟨m, hm1', hm2'⟩
    by_cases heven : m % 2 = 0
    · left; refine ⟨m / 2, ?_, ?_⟩
      · have : m = 2 * (m / 2) := by omega
        rw [this] at hm1'; push_cast at hm1'; linarith
      · have : m = 2 * (m / 2) := by omega
        rw [this] at hm2'; push_cast at hm2'; linarith
    · right; refine ⟨(m + 1) / 2, ?_, ?_⟩
      · have : (m : ℝ) = 2 * (((m + 1) / 2 : ℤ) : ℝ) - 1 := by
          exact_mod_cast (by omega : m = 2 * ((m + 1) / 2) - 1)
        rw [this] at hm1'; linarith
      · have : (m : ℝ) = 2 * (((m + 1) / 2 : ℤ) : ℝ) - 1 := by
          exact_mod_cast (by omega : m = 2 * ((m + 1) / 2) - 1)
        rw [this] at hm2'; linarith
  rcases hjunc_ex with ⟨k, hk1, hk2, hg_sm⟩ | ⟨k, hk1, hk2, hg_sm⟩ | ⟨k, hk1, hk2, hg_sm⟩
  · obtain ⟨⟨Lm, hLm, hmm⟩, ⟨Lp, hLp, hmp⟩⟩ :=
      junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
        (by dsimp [σ]; linarith) h0 h01 h1 h12 h2 h20
        (by dsimp [σ, g₀] at hg_sm ⊢; linarith)
        (by dsimp [σ]; linarith [(hαβ 0).2, hg_sm])
        (by dsimp [σ]; linarith [(hαβ 1).2, hg_sm])
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg1_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg2_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, g₀] at hg_sm ⊢; linarith)
        (by dsimp [σ, g₁] at hg1_le hm2 ⊢; linarith)
        (by dsimp [σ, g₂] at hg2_le hm2 ⊢; linarith) hcov3
    have hs_in : ∃ m : ℤ, 85 * τ < (β 0 + α 1) / 2 + (m : ℝ) * 90 ∧
        (β 0 + α 1) / 2 + (m : ℝ) * 90 < w - 100 * τ :=
      ⟨k - 1, by dsimp [p₀, v₀, g₀] at hk1 hg_sm ⊢; push_cast; linarith,
              by dsimp [p₀, v₀, g₀] at hk2 ⊢; push_cast; linarith⟩
    rcases hpick_lift _ hs_in with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
    · refine ⟨Lm, hLm, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmm x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)
    · refine ⟨Lp, hLp, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmp x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)
  · obtain ⟨⟨Lm, hLm, hmm⟩, ⟨Lp, hLp, hmp⟩⟩ :=
      junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
        (by dsimp [σ]; linarith) h1 h12 h2 h20
        (by linarith : α 0 + 360 < β 0 + 360) (by linarith : β 0 + 360 ≤ α 1 + 360)
        (by dsimp [σ, g₁] at hg_sm ⊢; linarith)
        (by dsimp [σ]; linarith [(hαβ 1).2, hg_sm])
        (by dsimp [σ]; linarith [(hαβ 2).2, hg_sm])
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg2_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg0_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, g₁] at hg_sm ⊢; linarith)
        (by dsimp [σ, g₂] at hg2_le hm2 ⊢; linarith)
        (by dsimp [σ, g₀] at hg0_le hm2 ⊢; linarith)
        (fun z hz => by
          rcases hcov3 z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hsz, hav0, hav1, hav2⟩
          · exact Or.inr (Or.inr (Or.inl fun θ hθ => hz0 θ (by rwa [openArcDeg_add360_light] at hθ)))
          · exact Or.inl hz1
          · exact Or.inr (Or.inl hz2)
          · refine Or.inr (Or.inr (Or.inr ⟨az, bz, hab, hsz, hav1, hav2, fun θ hθ => ?_⟩))
            rw [openArcDeg_add360_self]; exact hav0 θ hθ)
    have hs_in : ∃ m : ℤ, 85 * τ < (β 1 + α 2) / 2 + (m : ℝ) * 90 ∧
        (β 1 + α 2) / 2 + (m : ℝ) * 90 < w - 100 * τ :=
      ⟨k - 2, by dsimp [p₁, v₀, v₁, g₀, g₁] at hk1 hg_sm ⊢; push_cast; linarith,
              by dsimp [p₁, v₀, v₁, g₀, g₁] at hk2 ⊢; push_cast; linarith⟩
    rcases hpick_lift _ hs_in with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
    · refine ⟨Lm, hLm, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmm x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)
    · refine ⟨Lp, hLp, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmp x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)
  · obtain ⟨⟨Lm, hLm, hmm⟩, ⟨Lp, hLp, hmp⟩⟩ :=
      junction_serves (σ := σ) (η := τ) (by dsimp [σ]; linarith) hτ (by dsimp [σ]; linarith)
        (by dsimp [σ]; linarith) h2 h20
        (by linarith : α 0 + 360 < β 0 + 360) (by linarith : β 0 + 360 ≤ α 1 + 360)
        (by linarith : α 1 + 360 < β 1 + 360) (by linarith : β 1 + 360 ≤ α 2 + 360)
        (by dsimp [σ, g₂] at hg_sm ⊢; linarith)
        (by dsimp [σ]; linarith [(hαβ 2).2, hg_sm])
        (by dsimp [σ]; linarith [(hαβ 0).2, hg_sm])
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg0_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, v₀, v₁, v₂, g₀, g₁, g₂, r0] at hv_hi hg_sm hg1_le hm2 hsum90 ⊢; linarith)
        (by dsimp [σ, g₂] at hg_sm ⊢; linarith)
        (by dsimp [σ, g₀] at hg0_le hm2 ⊢; linarith)
        (by dsimp [σ, g₁] at hg1_le hm2 ⊢; linarith)
        (fun z hz => by
          rcases hcov3 z hz with hz0 | hz1 | hz2 | ⟨az, bz, hab, hsz, hav0, hav1, hav2⟩
          · exact Or.inr (Or.inl fun θ hθ => hz0 θ (by rwa [openArcDeg_add360_light] at hθ))
          · exact Or.inr (Or.inr (Or.inl fun θ hθ => hz1 θ (by rwa [openArcDeg_add360_light] at hθ)))
          · exact Or.inl hz2
          · refine Or.inr (Or.inr (Or.inr ⟨az, bz, hab, hsz, hav2, fun θ hθ => ?_, fun θ hθ => ?_⟩))
            · rw [openArcDeg_add360_self]; exact hav0 θ hθ
            · rw [openArcDeg_add360_self]; exact hav1 θ hθ)
    have hs_in : ∃ m : ℤ, 85 * τ < (β 2 + (α 0 + 360)) / 2 + (m : ℝ) * 90 ∧
        (β 2 + (α 0 + 360)) / 2 + (m : ℝ) * 90 < w - 100 * τ :=
      ⟨k - 3, by dsimp [p₂, v₀, v₁, v₂, g₀, g₁, g₂] at hk1 hg_sm ⊢; push_cast; linarith,
              by dsimp [p₂, v₀, v₁, v₂, g₀, g₁, g₂] at hk2 ⊢; push_cast; linarith⟩
    rcases hpick_lift _ hs_in with ⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩
    · refine ⟨Lm, hLm, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmm x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)
    · refine ⟨Lp, hLp, fun x hx => ?_⟩
      obtain ⟨k', hk1', hk2'⟩ := hmp x hx
      exact Or.inl ((bands_shift_360 hN180 x k').mp
        ⟨-j, by dsimp [σ] at hk1'; push_cast; linarith,
             by dsimp [σ] at hk2'; push_cast; linarith⟩)

private lemma mesh_uniform {φ w δ : ℝ} {n : ℕ}
    (hφ : 45 < φ) (hφ' : φ ≤ 60) (hn : 0 < n)
    (hmesh : 90 / (n : ℝ) < 2 * φ - 90)
    (hw : 90 - φ < w) (hw' : w < φ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < 90 ∧
      ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
        ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
          ∀ s : ℝ, IsMissedStartGain L η s →
            s ∈ bands 180 w ∪ bands (90 / (n : ℝ)) δ := by
  let d := 90 / (n : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hnd : (n : ℝ) * d = 90 := by
    dsimp [d]; field_simp [(by positivity : (n : ℝ) ≠ 0)]
  have hN180 : ((2 : ℕ) : ℝ) * 180 = 360 := by norm_num
  have hMd : ((4 * n : ℕ) : ℝ) * d = 360 := by
    push_cast; rw [mul_assoc, hnd]; norm_num
  let r0 := 90 - φ
  let m := min (min (w - r0) (2 * φ - 90 - d)) (min δ (φ - w))
  have hm : 0 < m := by
    dsimp [m, r0, d]
    exact lt_min (lt_min (by linarith) (by linarith)) (lt_min hδ (by linarith))
  let τ := m / 1000
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτm : 1000 * τ ≤ m := by dsimp [τ]; linarith
  have hm1 : 1000 * τ ≤ w - r0 := le_trans hτm (le_trans (min_le_left _ _) (min_le_left _ _))
  have hm2 : 1000 * τ ≤ 2 * φ - 90 - d := le_trans hτm (le_trans (min_le_left _ _) (min_le_right _ _))
  have hm3 : 1000 * τ ≤ δ := le_trans hτm (le_trans (min_le_right _ _) (min_le_left _ _))
  have hm4 : 1000 * τ ≤ φ - w := le_trans hτm (le_trans (min_le_right _ _) (min_le_right _ _))
  have hτ10 : τ < 10 := by linarith
  have hT72 : 72 < 90 - 6 * τ := by linarith
  refine ⟨τ, hτ, by linarith, ?_⟩
  intro C hC ha
  obtain ⟨r, hr4, α, β, hαβ, hinc, hwrap, hcover⟩ :=
    recorded_arcs (by linarith) (by linarith) hT72 hC ha
  let covered (x : ℝ) : Prop :=
    ∃ i : Fin r, ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90
  by_cases hA : ∃ x : ℝ, 100 * τ < x ∧ x < w - 100 * τ ∧ ¬ covered x
  · obtain ⟨x, hx1, hx2, hx_unc⟩ := hA
    have havoid : ∀ i : Fin r, ∀ k : ℤ,
        ¬ (α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90) :=
      fun i k h => hx_unc ⟨i, k, h⟩
    obtain ⟨hL, hmiss⟩ := shifted_cross_serves hτ hτ10 hcover havoid
    refine ⟨_, hL, fun s hs => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := hmiss s hs
    exact Or.inl ((bands_shift_360 hN180 s k).mp ⟨0, by simp; linarith, by simp; linarith⟩)
  by_cases hM : ∃ j : ℤ, ¬ covered ((j : ℝ) * d + δ / 2)
  · obtain ⟨j, hj_unc⟩ := hM
    let x := (j : ℝ) * d + δ / 2
    have havoid : ∀ i : Fin r, ∀ k : ℤ,
        ¬ (α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧ x ≤ β i - 90 + 3 * τ + (k : ℝ) * 90) :=
      fun i k h => hj_unc ⟨i, k, h⟩
    obtain ⟨hL, hmiss⟩ := shifted_cross_serves hτ hτ10 hcover havoid
    refine ⟨_, hL, fun s hs => ?_⟩
    obtain ⟨k, hk1, hk2⟩ := hmiss s hs
    exact Or.inr ((bands_shift_360 hMd s k).mp ⟨j, by dsimp [x] at hk1; linarith,
      by dsimp [x] at hk2; linarith⟩)
  push Not at hA hM
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨i, _⟩ := hA (w / 2) (by dsimp [r0] at hm1; linarith) (by dsimp [r0] at hm1; linarith)
    exact Fin.elim0 i
  have hr_ne1 : r ≠ 1 := by
    rintro rfl
    let len := (β 0 - α 0 - 90) + 6 * τ
    have hlen_lt : len < w - 200 * τ := by dsimp [len, r0] at hm1 ⊢; linarith [(hαβ 0).2.2.2]
    have hsub : Set.Ioo (100 * τ) (w - 100 * τ) ⊆
        {x ∈ Set.Ico (0 : ℝ) 90 | ∃ k : ℤ, α 0 - 3 * τ + (k : ℝ) * 90 ≤ x ∧
          x ≤ α 0 - 3 * τ + len + (k : ℝ) * 90} := by
      intro x hx
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩
      obtain ⟨i, k, h1, h2⟩ := hA x hx.1 hx.2
      have hi0 : i = 0 := Subsingleton.elim i 0
      subst hi0
      exact ⟨k, h1, by dsimp [len]; linarith⟩
    have hvol := (measure_mono hsub).trans
      (closed_interval_mod90_volume (α 0 - 3 * τ) len
        (by dsimp [len]; linarith [(hαβ 0).2.2.1]) (by dsimp [len]; linarith [(hαβ 0).2.2.2]))
    rw [Real.volume_Ioo] at hvol
    have hle := (ENNReal.ofReal_le_ofReal_iff (by dsimp [len]; linarith [(hαβ 0).2.2.1])).mp hvol
    linarith
  have hr_ne4 : r ≠ 4 := by
    rintro rfl
    have hsum : (∑ i : Fin 4, (β i - α i)) ≤ 360 := by
      have h01 := hinc 0 1 (by decide)
      have h12 := hinc 1 2 (by decide)
      have h23 := hinc 2 3 (by decide)
      have h30 : β 3 ≤ α 0 + 360 := hwrap (by decide)
      rw [Fin.sum_univ_four]; linarith
    have htot : (∑ i : Fin 4, ((β i - α i - 90) + 6 * τ)) ≤ 24 * τ := by
      rw [Fin.sum_univ_four] at hsum ⊢; linarith
    let F : Fin 4 → Set ℝ := fun i =>
      {x ∈ Set.Ico (0 : ℝ) 90 | ∃ k : ℤ, α i - 3 * τ + (k : ℝ) * 90 ≤ x ∧
        x ≤ α i - 3 * τ + ((β i - α i - 90) + 6 * τ) + (k : ℝ) * 90}
    have hsub : Set.Ioo (100 * τ) (w - 100 * τ) ⊆ ⋃ i : Fin 4, F i := by
      intro x hx
      obtain ⟨i, k, h1, h2⟩ := hA x hx.1 hx.2
      exact Set.mem_iUnion.mpr ⟨i, ⟨by linarith [hx.1], by linarith [hx.2]⟩, k, h1, by linarith⟩
    have hvol : volume (Set.Ioo (100 * τ) (w - 100 * τ)) ≤ ENNReal.ofReal (24 * τ) := by
      calc volume (Set.Ioo (100 * τ) (w - 100 * τ))
          ≤ volume (⋃ i : Fin 4, F i) := measure_mono hsub
        _ ≤ ∑' i : Fin 4, volume (F i) := measure_iUnion_le F
        _ ≤ ∑ i : Fin 4, ENNReal.ofReal ((β i - α i - 90) + 6 * τ) := by
          rw [tsum_fintype]
          exact Finset.sum_le_sum fun i _ =>
            closed_interval_mod90_volume (α i - 3 * τ) ((β i - α i - 90) + 6 * τ)
              (by linarith [(hαβ i).2.2.1]) (by linarith [(hαβ i).2.2.2])
        _ = ENNReal.ofReal (∑ i : Fin 4, ((β i - α i - 90) + 6 * τ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [(hαβ i).2.2.1])]
        _ ≤ ENNReal.ofReal (24 * τ) := ENNReal.ofReal_le_ofReal htot
    rw [Real.volume_Ioo] at hvol
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ 24 * τ)).mp hvol
    dsimp [r0] at hm1; linarith
  have hr_ne2 : r ≠ 2 := by
    rintro rfl
    exact mesh_r2_impossible hφ hφ' hd hτ hm1 hm2
      (fun i => ⟨(hαβ i).2.2.1, (hαβ i).2.2.2⟩) hA hM
  have hr3 : r = 3 := by omega
  subst hr3
  exact mesh_r3_serves hφ hφ' hd hτ hm1 hm2 hm4
    (fun i => ⟨(hαβ i).2.2.1, (hαβ i).2.2.2⟩)
    (hinc 0 1 (by decide)) (hinc 1 2 (by decide)) (hwrap (by decide)) hcover hA hM

private lemma grid_period {n : ℕ} (hn : 0 < n) :
    ((4 * n : ℕ) : ℝ) * (90 / (n : ℝ)) = 360 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  push_cast
  rw [mul_assoc, mul_comm (n : ℝ), div_mul_cancel₀ _ hn']
  norm_num

private lemma middle_upper {φ : ℝ} (hφ : 45 < φ) (hφ' : φ ≤ 60)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set ℝ) (η : ℝ),
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < 180 - 2 * φ + ε := by
  have hp : 0 < 2 * φ - 90 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (90 / (2 * φ - 90))
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn₀ : 0 < n := by exact_mod_cast hn'
  have hmesh : 90 / (n : ℝ) < 2 * φ - 90 := by
    apply (div_lt_iff₀ hn').mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hp).mp hn
  let t := min (ε / 8) ((2 * φ - 90) / 2)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htε : t ≤ ε / 8 := min_le_left _ _
  have htφ : t ≤ (2 * φ - 90) / 2 := min_le_right _ _
  let w := 90 - φ + t
  have hw : 90 - φ < w := by dsimp [w]; linarith
  have hw' : w < φ := by dsimp [w]; linarith
  let d := 90 / (n : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let δ := min (d / 2) (ε / (8 * (n : ℝ)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδd : δ ≤ d / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (8 * (n : ℝ)) := min_le_right _ _
  have hcost := (le_div_iff₀ (by positivity : 0 < 8 * (n : ℝ))).mp hδε
  obtain ⟨η, hη, hη', hserve⟩ := mesh_uniform hφ hφ' hn₀ hmesh hw hw' hδ
  have hN : ((2 : ℕ) : ℝ) * 180 = 360 := by norm_num
  have hM : ((4 * n : ℕ) : ℝ) * d = 360 := grid_period hn₀
  refine ⟨bands 180 w ∪ bands d δ, η,
    ⟨hη, hη', union_circle (bands_circle hN) (bands_circle hM), hserve⟩, ?_⟩
  have hm := bands_measure (by norm_num : (0 : ℝ) < 180)
    (show 0 ≤ w by linarith) (show w ≤ 180 by linarith) hN
  have hm' := bands_measure hd hδ.le (show δ ≤ d by linarith) hM
  have hu := circle_union_le (bands 180 w) (bands d δ)
  norm_num at hm
  push_cast at hm'
  have hwcost : 2 * w ≤ 180 - 2 * φ + ε / 4 := by
    dsimp [w]
    linarith
  nlinarith

private lemma kBody_spec {φ : ℝ} (hφ : 60 < φ) :
    0 < kBody φ ∧ kBody φ % 3 = 1 ∧ 30 / (φ - 60) ≤ (kBody φ : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (30 / (φ - 60))
  have hs : {k : ℕ | 0 < k ∧ k % 3 = 1 ∧ 30 / (φ - 60) ≤ (k : ℝ)}.Nonempty := by
    refine ⟨3 * n + 1, by omega, by omega, ?_⟩
    push_cast
    linarith [show 0 ≤ (n : ℝ) by positivity]
  exact Nat.sInf_mem hs

private lemma grid_cross {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {C : Set (Euc 2)} (hC : IsConvexBody C) (ha : HasMinLightAngle C φ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (L : Finset (Euc 2)) (i : Fin (kBody φ)) (θ : ℝ),
      IsFourUnitIllum C L ∧ 0 < θ ∧ θ < δ ∧
      ∀ j : ℤ, unitVecDeg ((i : ℝ) * (90 / (kBody φ : ℝ)) + θ + (j : ℝ) * 90) ∈ L := by
  let k := kBody φ
  obtain ⟨hk_pos, hk_mod, hk_ge⟩ := kBody_spec hφ
  have hk_r : 0 < (k : ℝ) := by exact_mod_cast hk_pos
  let d : ℝ := 90 / (k : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hkd : (k : ℝ) * d = 90 := by dsimp [d]; field_simp [hk_r.ne']
  let q : ℕ := (k - 1) / 3
  have hk_eq : k = 3 * q + 1 := by omega
  have hr_le : 90 - φ ≤ (q : ℝ) * d := by
    have h1 : 30 ≤ (k : ℝ) * (φ - 60) := (div_le_iff₀ (by linarith : 0 < φ - 60)).mp hk_ge
    have h2 : (k : ℝ) = 3 * (q : ℝ) + 1 := by exact_mod_cast hk_eq
    have h3 : (k : ℝ) * (90 - φ) ≤ (k : ℝ) * ((q : ℝ) * d) := by
      have : (k : ℝ) * ((q : ℝ) * d) = 90 * (q : ℝ) := by
        calc (k : ℝ) * ((q : ℝ) * d) = (q : ℝ) * ((k : ℝ) * d) := by ring
          _ = 90 * (q : ℝ) := by rw [hkd]; ring
      rw [this]
      nlinarith
    exact le_of_mul_le_mul_left h3 hk_r
  obtain ⟨r, hr4, α, β, hαβ, hinc, hwrap, hcover⟩ :=
    recorded_arcs (by linarith) hφ' (by norm_num : (72 : ℝ) < 90) hC ha
  -- Pick `θ ∈ (0, δ)` avoiding all finitely many grid shifts of `α m` and `β m` mod 90
  let bad : Set ℝ := ⋃ m : Fin r, ⋃ i : Fin k, ⋃ n : ℤ,
    ({α m - (i : ℝ) * d + (n : ℝ) * 90, β m - (i : ℝ) * d + (n : ℝ) * 90} : Set ℝ)
  have hbad_count : bad.Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      (Set.to_countable _)
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) δ).Countable := by
    intro hc
    have h0 : volume (Set.Ioo (0 : ℝ) δ) = 0 := hc.measure_zero volume
    rw [Real.volume_Ioo, sub_zero] at h0
    have hpos : (0 : ENNReal) < ENNReal.ofReal δ := ENNReal.ofReal_pos.mpr hδ
    exact hpos.ne' h0
  have hne : ((Set.Ioo (0 : ℝ) δ) \ bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoo_uncount (hbad_count.mono hemp)
  obtain ⟨θ, ⟨hθ0, hθδ⟩, hθgood⟩ := hne
  have hθ_ne_α : ∀ (m : Fin r) (i : Fin k) (n : ℤ),
      (i : ℝ) * d + θ ≠ α m + (n : ℝ) * 90 := by
    intro m i n heq
    apply hθgood
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    left; linarith
  have hθ_ne_β : ∀ (m : Fin r) (i : Fin k) (n : ℤ),
      (i : ℝ) * d + θ ≠ β m + (n : ℝ) * 90 := by
    intro m i n heq
    apply hθgood
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, ?_⟩⟩⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    right; linarith
  let forb (m : Fin r) (i : Fin k) : Prop :=
    ∃ n : ℤ, α m + (n : ℝ) * 90 < (i : ℝ) * d + θ ∧ (i : ℝ) * d + θ < β m - 90 + (n : ℝ) * 90
  have hchoose : ∃ i : Fin k, ∀ m : Fin r, ¬ forb m i := by
    by_cases hr4' : r = 4
    · subst hr4'
      refine ⟨⟨0, hk_pos⟩, fun m ⟨n, h1, h2⟩ => ?_⟩
      have hsum : (∑ j : Fin 4, (β j - α j)) ≤ 360 := by
        have h01 : β 0 ≤ α 1 := hinc 0 1 (by decide)
        have h12 : β 1 ≤ α 2 := hinc 1 2 (by decide)
        have h23 : β 2 ≤ α 3 := hinc 2 3 (by decide)
        have h30 : β 3 ≤ α 0 + 360 := hwrap (by decide)
        rw [Fin.sum_univ_four]
        linarith
      have hge90 : ∀ j : Fin 4, 90 ≤ β j - α j := fun j => (hαβ j).2.2.1
      have hm_eq : β m - α m = 90 := by
        by_contra hne
        have hgt : 90 < β m - α m := lt_of_le_of_ne (hge90 m) (Ne.symm hne)
        have hstrict : (∑ _j : Fin 4, (90 : ℝ)) < ∑ j : Fin 4, (β j - α j) :=
          Finset.sum_lt_sum (fun j _ => hge90 j) ⟨m, Finset.mem_univ m, hgt⟩
        have h360 : (∑ _j : Fin 4, (90 : ℝ)) = 360 := by norm_num
        linarith
      linarith
    · have hr3 : r ≤ 3 := by omega
      have hcard_forb : ∀ m : Fin r, (Finset.univ.filter fun i : Fin k => forb m i).card ≤ q := by
        intro m
        let S := Finset.univ.filter fun i : Fin k => forb m i
        have hex_x : ∀ i : {i // i ∈ S},
            ∃ n : ℤ, α m < (i.1 : ℝ) * d + θ - (n : ℝ) * 90 ∧
              (i.1 : ℝ) * d + θ - (n : ℝ) * 90 < β m - 90 := by
          intro i
          obtain ⟨n, h1, h2⟩ := (Finset.mem_filter.mp i.2).2
          exact ⟨n, by linarith, by linarith⟩
        choose nf hnf1 hnf2 using hex_x
        let x : {i // i ∈ S} → ℝ := fun i => (i.1 : ℝ) * d + θ - (nf i : ℝ) * 90
        have hx_sep : ∀ a b : {i // i ∈ S}, a ≠ b → d ≤ |x a - x b| := by
          intro a b hab
          have hdiff : x a - x b = (((a.1.val : ℤ) - (b.1.val : ℤ) -
              (nf a - nf b) * (k : ℤ) : ℤ) : ℝ) * d := by
            dsimp [x]; push_cast; rw [sub_mul, mul_assoc, hkd]; ring
          let z : ℤ := (a.1.val : ℤ) - (b.1.val : ℤ) - (nf a - nf b) * (k : ℤ)
          have hz0 : z ≠ 0 := by
            intro h0
            have hdvd : (k : ℤ) ∣ (a.1.val : ℤ) - (b.1.val : ℤ) :=
              ⟨nf a - nf b, by dsimp [z] at h0; linarith⟩
            have ha_lt : (a.1.val : ℤ) < k := by exact_mod_cast a.1.isLt
            have hb_lt : (b.1.val : ℤ) < k := by exact_mod_cast b.1.isLt
            have ha_ge : (0 : ℤ) ≤ a.1.val := by positivity
            have hb_ge : (0 : ℤ) ≤ b.1.val := by positivity
            obtain ⟨t, ht⟩ := hdvd
            have ht0 : t = 0 := by nlinarith
            have hab_int : (a.1.val : ℤ) = (b.1.val : ℤ) := by rw [ht0, mul_zero] at ht; linarith
            have hab_val : a.1.val = b.1.val := by exact_mod_cast hab_int
            exact hab (Subtype.ext (Fin.ext hab_val))
          have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by
            have : (1 : ℤ) ≤ |z| := Int.one_le_abs hz0
            exact_mod_cast this
          rw [hdiff, abs_mul, abs_of_pos hd]
          nlinarith
        by_contra! hgt
        have hSpos : 0 < S.card := Nat.lt_of_le_of_lt (Nat.zero_le q) hgt
        have hx_inj : Function.Injective x := by
          intro a b h
          by_contra hab
          have := hx_sep a b hab
          rw [h, sub_self, abs_zero] at this
          linarith
        let X : Finset ℝ := S.attach.image x
        have hXcard : X.card = S.card := by
          rw [Finset.card_image_of_injective _ hx_inj, Finset.card_attach]
        let ord : Fin S.card ↪o ℝ := X.orderEmbOfFin hXcard
        have hstep : ∀ j : Fin S.card, ∀ hj : j.val + 1 < S.card,
            d ≤ ord ⟨j.val + 1, hj⟩ - ord j := by
          intro j hj
          have hm1 : ord j ∈ X := X.orderEmbOfFin_mem hXcard j
          have hm2 : ord ⟨j.val + 1, hj⟩ ∈ X := X.orderEmbOfFin_mem hXcard ⟨j.val + 1, hj⟩
          obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm1
          obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm2
          have hlt : ord j < ord ⟨j.val + 1, hj⟩ := ord.strictMono (Nat.lt_succ_self _)
          have hne : a ≠ b := fun h => ne_of_lt hlt (by rw [← ha, ← hb, h])
          have hsep := hx_sep b a hne.symm
          rw [ha, hb, abs_of_pos (sub_pos.mpr hlt)] at hsep
          exact hsep
        have hspan : ((S.card - 1 : ℕ) : ℝ) * d ≤ ord ⟨S.card - 1, by omega⟩ - ord ⟨0, hSpos⟩ := by
          have hind : ∀ m : ℕ, (hm : m < S.card) →
              (m : ℝ) * d ≤ ord ⟨m, hm⟩ - ord ⟨0, hSpos⟩ := by
            intro m
            induction m with
            | zero => intro _; simp
            | succ m ih =>
              intro hm
              have hm' : m < S.card := by omega
              have h1 := ih hm'
              have h2 := hstep ⟨m, hm'⟩ hm
              push_cast
              linarith
          exact hind (S.card - 1) (by omega)
        have hm_first : ord ⟨0, hSpos⟩ ∈ X := X.orderEmbOfFin_mem hXcard ⟨0, hSpos⟩
        have hm_last : ord ⟨S.card - 1, by omega⟩ ∈ X := X.orderEmbOfFin_mem hXcard ⟨S.card - 1, by omega⟩
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm_first
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hm_last
        have hlo : α m < ord ⟨0, hSpos⟩ := by rw [← ha]; exact hnf1 a
        have hhi : ord ⟨S.card - 1, by omega⟩ < β m - 90 := by rw [← hb]; exact hnf2 b
        have hq_le : (q : ℝ) ≤ ((S.card - 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_sub_one_of_lt hgt
        have hlen_m : β m - 90 - α m ≤ 90 - φ := by linarith [(hαβ m).2.2.2]
        nlinarith [mul_le_mul_of_nonneg_right hq_le hd.le]
      let Uforb : Finset (Fin k) := Finset.univ.biUnion fun m : Fin r =>
        Finset.univ.filter fun i : Fin k => forb m i
      have hU_card : Uforb.card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        calc Uforb.card
            ≤ ∑ m : Fin r, (Finset.univ.filter fun i : Fin k => forb m i).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _m : Fin r, q := Finset.sum_le_sum fun m _ => hcard_forb m
          _ = r * q := by simp
          _ < k := by nlinarith
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hU_card
      refine ⟨i, fun m hm => hi ?_⟩
      exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ m, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hm⟩⟩
  obtain ⟨i, hi_good⟩ := hchoose
  let a := (i : ℝ) * d + θ
  let t : Fin 4 → ℝ := fun j => a + 90 * (j : ℝ)
  let L : Finset (Euc 2) := Finset.univ.image fun j : Fin 4 => unitVecDeg (t j)
  have hL_cross : ∀ j : ℤ, unitVecDeg (a + (j : ℝ) * 90) ∈ L := by
    intro j
    let m : ℕ := (j % 4).toNat
    have hm4 : m < 4 := by
      have h1 : 0 ≤ j % 4 := Int.emod_nonneg j (by norm_num)
      have h2 : j % 4 < 4 := Int.emod_lt_of_pos j (by norm_num)
      omega
    have hm_eq : (m : ℤ) = j % 4 := Int.toNat_of_nonneg (Int.emod_nonneg j (by norm_num))
    let qj : ℤ := j / 4
    have hj_eq : j = 4 * qj + (m : ℤ) := by rw [hm_eq]; exact (Int.mul_ediv_add_emod j 4).symm
    have hvec : unitVecDeg (a + (j : ℝ) * 90) = unitVecDeg (t ⟨m, hm4⟩) := by
      have harg : a + (j : ℝ) * 90 = t ⟨m, hm4⟩ + 360 * (qj : ℝ) := by
        dsimp [t]; rw [hj_eq]; push_cast; ring
      rw [harg, angle_period]
    rw [hvec]
    exact Finset.mem_image_of_mem (fun j : Fin 4 => unitVecDeg (t j)) (Finset.mem_univ (⟨m, hm4⟩ : Fin 4))
  refine ⟨L, i, θ, ⟨?_, ?_, ?_⟩, hθ0, hθδ, hL_cross⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    exact unitVecDeg_norm _
  · intro z hz
    rcases hcover z hz with ⟨m, hm⟩ | ⟨az, bz, _, hlt90, hserve, _⟩
    · let n : ℤ := ⌊(β m + 90 - a) / 90⌋ + 1
      have h1 : β m + 90 < a + (n : ℝ) * 90 := by
        dsimp [n]; push_cast; linarith [Int.lt_floor_add_one ((β m + 90 - a) / 90)]
      have hle : a + (n : ℝ) * 90 ≤ β m + 180 := by
        dsimp [n]; push_cast; linarith [Int.floor_le ((β m + 90 - a) / 90)]
      have h2 : a + (n : ℝ) * 90 < α m + 270 := by
        by_contra! hge
        rcases hge.eq_or_lt with heq | hgt
        · exact hθ_ne_α m i (3 - n) (by dsimp [a] at heq; push_cast; linarith)
        · rcases hle.eq_or_lt with heq | hlt
          · exact hθ_ne_β m i (2 - n) (by dsimp [a] at heq; push_cast; linarith)
          · exact hi_good m ⟨3 - n, by dsimp [a] at hgt; push_cast; linarith,
              by dsimp [a] at hlt; push_cast; linarith⟩
      exact ⟨unitVecDeg (a + (n : ℝ) * 90), hL_cross n,
        hm _ ⟨a + (n : ℝ) * 90, ⟨h1, by linarith⟩, rfl⟩⟩
    · obtain ⟨j, hj⟩ := four_list_hits_of_max_gap
        (t := t) (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) (by norm_num [t])
        (len := 180 - (bz - az)) (by dsimp [t]; norm_num; linarith) (by dsimp [t]; norm_num; linarith)
        (by dsimp [t]; norm_num; linarith) (by dsimp [t]; norm_num; linarith) (bz + 90)
      exact ⟨unitVecDeg (t j), Finset.mem_image_of_mem _ (Finset.mem_univ j), hserve _ hj⟩

private lemma grid_missed {k : ℕ} (hk : 0 < k)
    {L : Finset (Euc 2)} {i : Fin k} {θ δ η s : ℝ}
    (hθ : 0 < θ) (hθ' : θ < δ)
    (hcross : ∀ j : ℤ,
      unitVecDeg ((i : ℝ) * (90 / (k : ℝ)) + θ + (j : ℝ) * 90) ∈ L)
    (hs : IsMissedStartGain L η s) :
    s ∈ bands (90 / (k : ℝ)) (η + δ) := by
  let d := 90 / (k : ℝ)
  let a := (i : ℝ) * d + θ
  let j : ℤ := ⌊(s - a) / 90⌋
  have hj : (j : ℝ) ≤ (s - a) / 90 := Int.floor_le _
  have hj' : (s - a) / 90 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : a + (j : ℝ) * 90 ≤ s := by linarith
  have hhi : s < a + ((j + 1 : ℤ) : ℝ) * 90 := by
    push_cast
    linarith
  obtain ⟨e, he, hdis⟩ := hs
  have hgap : s + (90 - η + e) ≤ a + ((j + 1 : ℤ) : ℝ) * 90 := by
    by_contra! h
    exact Set.disjoint_left.mp hdis (hcross (j + 1))
      ⟨a + ((j + 1 : ℤ) : ℝ) * 90, ⟨hhi, h⟩, rfl⟩
  have hkd : (k : ℝ) * d = 90 := by
    unfold d
    rw [mul_comm, div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
  have heq : (((i.val : ℤ) + j * (k : ℤ) : ℤ) : ℝ) * d =
      (i : ℝ) * d + (j : ℝ) * 90 := by
    push_cast
    rw [add_mul, mul_assoc, hkd]
  refine ⟨(i.val : ℤ) + j * (k : ℤ), ?_, ?_⟩
  · change (((i.val : ℤ) + j * (k : ℤ) : ℤ) : ℝ) * d < s
    rw [heq]
    dsimp [a] at hlo
    linarith
  · change s < (((i.val : ℤ) + j * (k : ℤ) : ℤ) : ℝ) * d + (η + δ)
    rw [heq]
    dsimp [a] at hgap
    push_cast at hgap
    linarith

private lemma grid_gain_upper {φ η : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    (hη : 0 < η) (hη' : η < 90 / (kBody φ : ℝ)) (hη90 : η < 90)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set ℝ, IsWorkingSetGain φ η U ∧
      circleMeasureDeg U < 4 * (kBody φ : ℝ) * η + ε := by
  let k := kBody φ
  have hk : 0 < k := kBody_pos φ
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  let d := 90 / (k : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have hηd : η < d := hη'
  let δ := min ((d - η) / 2) (ε / (8 * (k : ℝ)))
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδd : δ ≤ (d - η) / 2 := min_le_left _ _
  have hδε : δ ≤ ε / (8 * (k : ℝ)) := min_le_right _ _
  have hcost := (le_div_iff₀ (by positivity : 0 < 8 * (k : ℝ))).mp hδε
  have hN : ((4 * k : ℕ) : ℝ) * d = 360 := grid_period hk
  refine ⟨bands d (η + δ), ⟨hη, hη90, bands_circle hN, ?_⟩, ?_⟩
  · intro C hC ha
    obtain ⟨L, i, θ, hL, hθ, hθ', hc⟩ := grid_cross hφ hφ' hC ha δ hδ
    refine ⟨L, hL, ?_⟩
    intro s hs
    exact grid_missed hk hθ hθ' hc hs
  · have hm := bands_measure hd (show 0 ≤ η + δ by linarith)
      (show η + δ ≤ d by linarith) hN
    push_cast at hm
    change circleMeasureDeg (bands d (η + δ)) < 4 * (k : ℝ) * η + ε
    nlinarith

private lemma large_upper {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set ℝ) (η : ℝ),
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < 0 + ε := by
  have hk := kBody_real_pos φ
  let d := 90 / (kBody φ : ℝ)
  have hd : 0 < d := by unfold d; positivity
  let η := min (min (d / 2) 45) (ε / (16 * (kBody φ : ℝ)))
  have hη : 0 < η := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hη₁ : η ≤ min (d / 2) 45 := min_le_left _ _
  have hη₂ : η ≤ ε / (16 * (kBody φ : ℝ)) := min_le_right _ _
  have hηd : η < d := by
    linarith [le_trans hη₁ (min_le_left (d / 2) 45)]
  have hη90 : η < 90 := by
    linarith [le_trans hη₁ (min_le_right (d / 2) 45)]
  have hcost := (le_div_iff₀ (by positivity : 0 < 16 * (kBody φ : ℝ))).mp hη₂
  obtain ⟨U, hU, hm⟩ := grid_gain_upper hφ hφ' hη hηd hη90
    (ε / 2) (by positivity)
  exact ⟨U, η, hU, by nlinarith⟩

private def hitWindow (a w : ℝ) : Set ℝ :=
  (Set.Ioo (a - w) a ∪ Set.Ioo (a + 360 - w) (a + 360)) ∩ Set.Ico 0 360

private lemma hitWindow_measure {a w : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 360)
    (hw : 0 ≤ w) : volume (hitWindow a w) ≤ ENNReal.ofReal w := by
  by_cases h : w ≤ a
  · have hsub : hitWindow a w ⊆ Set.Ioo (a - w) a := by
      rintro x ⟨hx | hx, hx'⟩
      · exact hx
      · exfalso
        linarith [hx.1, hx'.2]
    calc
      _ ≤ volume (Set.Ioo (a - w) a) := measure_mono hsub
      _ = _ := by rw [Real.volume_Ioo]; congr 1; ring
  · have hsub : hitWindow a w ⊆
        Set.Ico 0 a ∪ Set.Ioo (a + 360 - w) 360 := by
      rintro x ⟨hx | hx, hx'⟩
      · exact Or.inl ⟨hx'.1, hx.2⟩
      · exact Or.inr ⟨hx.1, hx'.2⟩
    calc
      _ ≤ volume (Set.Ico 0 a ∪ Set.Ioo (a + 360 - w) 360) := measure_mono hsub
      _ ≤ volume (Set.Ico (0 : ℝ) a) + volume (Set.Ioo (a + 360 - w) 360) :=
        measure_union_le _ _
      _ = ENNReal.ofReal w := by
        rw [Real.volume_Ico, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_add ha.1 (by linarith : 0 ≤ 360 - (a + 360 - w))]
        congr 1
        ring

private lemma hit_in_window {a w s : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 360)
    (hw : w ≤ 90) (hs : s ∈ Set.Ico (0 : ℝ) 360)
    (hhit : unitVecDeg a ∈ openArcDeg s w) :
    s ∈ hitWindow a w := by
  obtain ⟨θ, hθ, he⟩ := hhit
  have he' : θ = a ∨ θ = a + 360 := by
    rcases lt_trichotomy θ a with h | h | h
    · exact False.elim (angle_ne h (by linarith [hθ.1, hs.1, ha.2]) he.symm)
    · exact Or.inl h
    · rcases lt_trichotomy θ (a + 360) with h' | h' | h'
      · exact False.elim (angle_ne h h' he)
      · exact Or.inr h'
      · have hne := angle_ne h' (show θ < a + 360 + 360 by
          linarith [ha.1, hs.2, hθ.2])
        rw [unitVecDeg_periodic] at hne
        exact False.elim (hne he)
  refine ⟨?_, hs⟩
  rcases he' with he' | he'
  · exact Or.inl ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · exact Or.inr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩

private def missedWindow (L : Finset (Euc 2)) (w : ℝ) : Set ℝ :=
  {s | Disjoint (L : Set (Euc 2)) (openArcDeg s w)} ∩ Set.Ico 0 360

private lemma missedWindow_measurable (L : Finset (Euc 2)) (w : ℝ) :
    MeasurableSet (missedWindow L w) := by
  have hc : IsClosed {s : ℝ | Disjoint (L : Set (Euc 2)) (openArcDeg s w)} := by
    apply isOpen_compl_iff.mp
    have he :
        {s : ℝ | Disjoint (L : Set (Euc 2)) (openArcDeg s w)}ᶜ =
          ⋃ θ : ℝ, ⋃ _h : unitVecDeg θ ∈ L, Set.Ioo (θ - w) θ := by
      ext s
      constructor
      · intro hs
        obtain ⟨u, hu, θ, hθ, he⟩ := Set.not_disjoint_iff.mp hs
        apply Set.mem_iUnion.mpr
        refine ⟨θ, Set.mem_iUnion.mpr ⟨he ▸ hu, ?_⟩⟩
        exact ⟨by linarith [hθ.2], hθ.1⟩
      · intro hs
        obtain ⟨θ, hθ⟩ := Set.mem_iUnion.mp hs
        obtain ⟨hu, hθ⟩ := Set.mem_iUnion.mp hθ
        intro hd
        exact Set.disjoint_left.mp hd hu ⟨θ, ⟨hθ.2, by linarith [hθ.1]⟩, rfl⟩
    rw [he]
    exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_Ioo
  exact hc.measurableSet.inter measurableSet_Ico

private lemma missedWindow_finite (L : Finset (Euc 2)) (w : ℝ) :
    volume (missedWindow L w) ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by simp [Real.volume_Ico])
    (measure_mono Set.inter_subset_right)

private lemma missedWindow_lower {C : Set (Euc 2)} {L : Finset (Euc 2)}
    (hL : IsFourUnitIllum C L) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 90) :
    360 - 4 * w ≤ (volume (missedWindow L w)).toReal := by
  have hang (u : ↥L) : ∃ a ∈ Set.Ico (0 : ℝ) 360, u.val = unitVecDeg a :=
    exists_angle_unitVecDeg (hL.2.1 u.val u.property)
  choose a ha hua using hang
  let H : ↥L → Set ℝ := fun u => hitWindow (a u) w
  have hcover : Set.Ico (0 : ℝ) 360 ⊆ missedWindow L w ∪ ⋃ u : ↥L, H u := by
    intro s hs
    by_cases hd : Disjoint (L : Set (Euc 2)) (openArcDeg s w)
    · exact Or.inl ⟨hd, hs⟩
    · obtain ⟨u, hu, hhit⟩ := Set.not_disjoint_iff.mp hd
      let v : ↥L := ⟨u, hu⟩
      have hhit' : unitVecDeg (a v) ∈ openArcDeg s w := by
        rw [← hua v]
        exact hhit
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, hit_in_window (ha v) hw' hs hhit'⟩)
  have hsum : volume (⋃ u : ↥L, H u) ≤ ENNReal.ofReal (4 * w) := by
    calc
      _ ≤ ∑' u : ↥L, volume (H u) := measure_iUnion_le H
      _ ≤ ∑ _u : ↥L, ENNReal.ofReal w := by
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun u _ => hitWindow_measure (ha u) hw
      _ = ENNReal.ofReal ((L.card : ℝ) * w) := by
        rw [sum_ofReal_const, Fintype.card_coe]
      _ ≤ ENNReal.ofReal (4 * w) := by
        apply ENNReal.ofReal_le_ofReal
        have hc : (L.card : ℝ) ≤ 4 := by exact_mod_cast hL.1
        nlinarith
  have hvol : volume (Set.Ico (0 : ℝ) 360) ≤
      volume (missedWindow L w) + ENNReal.ofReal (4 * w) :=
    (measure_mono hcover).trans
      ((measure_union_le _ _).trans (add_le_add le_rfl hsum))
  have hf := missedWindow_finite L w
  have ht := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩) hvol
  rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 4 * w), Real.volume_Ico] at ht
  norm_num at ht
  linarith

private lemma disjoint_cost {k : ℕ} {η : ℝ} {U : Set ℝ}
    (hη : 0 < η) (hη' : η < 90)
    (C : Fin k → Set (Euc 2)) (L : Fin k → Finset (Euc 2))
    (hL : ∀ i, IsFourUnitIllum (C i) (L i))
    (hsub : ∀ i s, IsMissedStartGain (L i) η s → s ∈ U)
    (hdis : ∀ i j, i ≠ j → ∀ s,
      IsMissedStartGain (L i) η s → ¬ IsMissedStartGain (L j) η s) :
    4 * (k : ℝ) * η ≤ circleMeasureDeg U := by
  have hbound (e : ℝ) (he : 0 < e) (he' : e < η) :
      4 * (k : ℝ) * e ≤ circleMeasureDeg U := by
    let M : Fin k → Set ℝ := fun i => missedWindow (L i) (90 - e)
    have hmiss (i : Fin k) (s : ℝ) (hs : s ∈ M i) :
        IsMissedStartGain (L i) η s := by
      refine ⟨η - e, sub_pos.mpr he', ?_⟩
      rw [show 90 - η + (η - e) = 90 - e by ring]
      exact hs.1
    have hm (i : Fin k) : MeasurableSet (M i) :=
      missedWindow_measurable _ _
    have hd : Pairwise (fun i j => Disjoint (M i) (M j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro s hsi hsj
      exact hdis i j hij s (hmiss i s hsi) (hmiss j s hsj)
    have hs : (⋃ i : Fin k, M i) ⊆ U ∩ Set.Ico (0 : ℝ) 360 := by
      intro s h
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact ⟨hsub i s (hmiss i s hi), hi.2⟩
    have hlow (i : Fin k) : ENNReal.ofReal (4 * e) ≤ volume (M i) := by
      have h := missedWindow_lower (hL i)
        (show 0 ≤ 90 - e by linarith) (show 90 - e ≤ 90 by linarith)
      have h' : 4 * e ≤ (volume (M i)).toReal := by
        dsimp [M]
        linarith
      have ho := ENNReal.ofReal_le_ofReal h'
      rwa [ENNReal.ofReal_toReal (missedWindow_finite _ _)] at ho
    have ht : ENNReal.ofReal ((k : ℝ) * (4 * e)) ≤
        volume (U ∩ Set.Ico (0 : ℝ) 360) := by
      calc
        _ = ∑ _i : Fin k, ENNReal.ofReal (4 * e) := by
          rw [sum_ofReal_const, Fintype.card_fin]
        _ ≤ ∑ i : Fin k, volume (M i) := Finset.sum_le_sum fun i _ => hlow i
        _ = volume (⋃ i : Fin k, M i) := by
          rw [measure_iUnion hd hm, tsum_fintype]
        _ ≤ _ := measure_mono hs
    have hr := ENNReal.toReal_mono (circle_finite U) ht
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ (k : ℝ) * (4 * e))] at hr
    unfold circleMeasureDeg
    nlinarith
  by_cases hk : k = 0
  · subst k
    simpa using circle_nonneg U
  have hk' : 0 < (k : ℝ) := by positivity
  by_contra! h
  have hdiv : circleMeasureDeg U / (4 * (k : ℝ)) < η := by
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mpr
    nlinarith
  obtain ⟨e, he, he'⟩ := exists_between hdiv
  have he₀ : 0 < e :=
    lt_of_le_of_lt (div_nonneg (circle_nonneg U) (by positivity)) he
  have hcost := hbound e he₀ he'
  have hlt := (div_lt_iff₀ (by positivity : 0 < 4 * (k : ℝ))).mp he
  nlinarith

private def circumPoly {k : ℕ} (N : Fin k → ℝ) : Set (Euc 2) :=
  {x | ∀ i : Fin k, inner ℝ (unitVecDeg (N i)) x ≤ 1}

private def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩ else ⟨0, hk⟩

private def cycNextAngle {k : ℕ} (hk : 0 < k) (N : Fin k → ℝ) (i : Fin k) : ℝ :=
  if h : i.val + 1 < k then N ⟨i.val + 1, h⟩ else N ⟨0, hk⟩ + 360

private lemma unitVecDeg_cycNextAngle {k : ℕ} (hk : 0 < k) (N : Fin k → ℝ) (i : Fin k) :
    unitVecDeg (cycNextAngle hk N i) = unitVecDeg (N (cycNext hk i)) := by
  unfold cycNextAngle cycNext
  split_ifs with h
  · rfl
  · exact unitVecDeg_periodic _

private lemma circumPoly_open_inner_subset {k : ℕ} (N : Fin k → ℝ) :
    {x : Euc 2 | ∀ i : Fin k, inner ℝ (unitVecDeg (N i)) x < 1} ⊆ interior (circumPoly N) := by
  have hopen : IsOpen {x : Euc 2 | ∀ i : Fin k, inner ℝ (unitVecDeg (N i)) x < 1} := by
    have : {x : Euc 2 | ∀ i : Fin k, inner ℝ (unitVecDeg (N i)) x < 1} =
        ⋂ i : Fin k, {x : Euc 2 | inner ℝ (unitVecDeg (N i)) x < 1} := by
      ext x; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_const.inner continuous_id) continuous_const
  exact interior_maximal (fun x hx i => (hx i).le) hopen

private lemma circumPoly_not_interior_of_eq {k : ℕ} (N : Fin k → ℝ)
    {z : Euc 2} {i : Fin k} (hi : inner ℝ (unitVecDeg (N i)) z = 1) :
    z ∉ interior (circumPoly N) := by
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
  let y := z + (r / 2) • unitVecDeg (N i)
  have hy_mem : y ∈ circumPoly N := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [y, add_sub_cancel_left, norm_smul, unitVecDeg_norm, mul_one,
      Real.norm_of_nonneg (by positivity : 0 ≤ r / 2)]
    linarith
  have hle := hy_mem i
  rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, unitVecDeg_norm,
    one_pow, mul_one, hi] at hle
  linarith

private lemma circumPoly_isConvexBody {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 180)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin k, cycNextAngle (by omega) N i - N i ≤ 180 - φ) :
    IsConvexBody (circumPoly N) := by
  have hk0 : 0 < k := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab i
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith [hx i, hy i]
  · have hclosed : IsClosed (circumPoly N) := by
      have : circumPoly N = ⋂ i : Fin k, {x : Euc 2 | inner ℝ (unitVecDeg (N i)) x ≤ 1} := by
        ext x; simp [circumPoly]
      rw [this]
      exact isClosed_iInter fun i =>
        isClosed_le (continuous_const.inner continuous_id) continuous_const
    let c₀ := Real.cos (degToRad ((180 - φ) / 2))
    have hc₀ : 0 < c₀ := cos_deg_pos_of_Ioo (by linarith) (by linarith)
    refine (isCompact_closedBall (0 : Euc 2) c₀⁻¹).of_isClosed_subset hclosed ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_norm : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    obtain ⟨θ₀, _, hθ₀⟩ := exists_angle_unitVecDeg hu_norm
    let m : ℤ := ⌊(θ₀ - N ⟨0, hk0⟩) / 360⌋
    let θ : ℝ := θ₀ - 360 * (m : ℝ)
    have hθ_eq : unitVecDeg θ = ‖x‖⁻¹ • x := by
      rw [hθ₀]; have := angle_period θ m; simpa [θ, sub_add_cancel] using this.symm
    have hθ_lo : N ⟨0, hk0⟩ ≤ θ := by
      have := Int.floor_le ((θ₀ - N ⟨0, hk0⟩) / 360)
      dsimp [θ, m]; linarith
    have hθ_hi : θ < N ⟨0, hk0⟩ + 360 := by
      have := Int.lt_floor_add_one ((θ₀ - N ⟨0, hk0⟩) / 360)
      dsimp [θ, m]; linarith
    let S := Finset.univ.filter fun i : Fin k => N i ≤ θ
    have hSne : S.Nonempty := ⟨⟨0, hk0⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ_lo⟩⟩
    let i := S.max' hSne
    have hi_le : N i ≤ θ := (Finset.mem_filter.mp (S.max'_mem hSne)).2
    have hi_lt : θ < cycNextAngle hk0 N i := by
      unfold cycNextAngle
      split_ifs with h
      · by_contra! hge
        have hmem : (⟨i.val + 1, h⟩ : Fin k) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
        have hle := S.le_max' _ hmem
        exact Nat.not_succ_le_self i.val hle
      · exact hθ_hi
    have hcos_ge : ∃ j : Fin k, c₀ ≤ inner ℝ (unitVecDeg (N j)) (unitVecDeg θ) := by
      have hgi := hgap i
      by_cases hhalf : θ - N i ≤ (180 - φ) / 2
      · refine ⟨i, ?_⟩
        rw [unitVecDeg_inner]
        have heq : Real.cos (degToRad (N i - θ)) = Real.cos (degToRad (θ - N i)) := by
          rw [show degToRad (N i - θ) = -degToRad (θ - N i) by unfold degToRad; ring, Real.cos_neg]
        rw [heq]
        exact Real.antitoneOn_cos
          ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
          ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
          (by unfold degToRad; nlinarith [Real.pi_pos])
      · refine ⟨cycNext hk0 i, ?_⟩
        rw [← unitVecDeg_cycNextAngle hk0 N i, unitVecDeg_inner]
        exact Real.antitoneOn_cos
          ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
          ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
          (by unfold degToRad; nlinarith [Real.pi_pos])
    obtain ⟨j, hj⟩ := hcos_ge
    rw [hθ_eq, inner_smul_right] at hj
    have hxj : inner ℝ (unitVecDeg (N j)) x ≤ 1 := hx j
    have hmul : ‖x‖ * c₀ ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hj hxn.le
      rw [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul] at h1
      linarith
    rw [← one_div]
    exact (le_div_iff₀ hc₀).mpr (by linarith)
  · refine ⟨0, circumPoly_open_inner_subset N ?_⟩
    intro i
    simp

private lemma circumPoly_illuminates_of_strict {k : ℕ} (N : Fin k → ℝ)
    {z v : Euc 2} (hz : z ∈ circumPoly N) (hv : v ≠ 0)
    (hstrict : ∀ i : Fin k, inner ℝ (unitVecDeg (N i)) z = 1 →
      inner ℝ (unitVecDeg (N i)) v < 0) :
    Illuminates (circumPoly N) v z := by
  let r : Fin k → ℝ := fun i =>
    if inner ℝ (unitVecDeg (N i)) z = 1 then 1
    else (1 - inner ℝ (unitVecDeg (N i)) z) / (|inner ℝ (unitVecDeg (N i)) v| + 1)
  have hr_pos : ∀ i : Fin k, 0 < r i := by
    intro i; dsimp [r]; split_ifs with h
    · exact one_pos
    · have hlt : inner ℝ (unitVecDeg (N i)) z < 1 := lt_of_le_of_ne (hz i) h
      exact div_pos (sub_pos.mpr hlt) (by positivity)
  have hs_ex : ∃ s : ℝ, 0 < s ∧ ∀ i : Fin k, s < r i := by
    by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
    · refine ⟨(Finset.univ.inf' hk r) / 2, ?_, ?_⟩
      · have hpos : 0 < Finset.univ.inf' hk r := (Finset.lt_inf'_iff hk).mpr fun i _ => hr_pos i
        linarith
      · intro i
        have hle := Finset.inf'_le r (Finset.mem_univ i)
        have hpos : 0 < Finset.univ.inf' hk r := (Finset.lt_inf'_iff hk).mpr fun j _ => hr_pos j
        linarith
    · exact ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ hk⟩
  obtain ⟨s, hs, hsr⟩ := hs_ex
  refine ⟨hv, s, hs, circumPoly_open_inner_subset N fun i => ?_⟩
  rw [inner_add_right, inner_smul_right]
  by_cases hi : inner ℝ (unitVecDeg (N i)) z = 1
  · rw [hi]; linarith [mul_neg_of_pos_of_neg hs (hstrict i hi)]
  · have hsi : s < (1 - inner ℝ (unitVecDeg (N i)) z) / (|inner ℝ (unitVecDeg (N i)) v| + 1) := by
      simpa [r, hi] using hsr i
    have hmul := (lt_div_iff₀ (by positivity : 0 < |inner ℝ (unitVecDeg (N i)) v| + 1)).mp hsi
    have habs : inner ℝ (unitVecDeg (N i)) v ≤ |inner ℝ (unitVecDeg (N i)) v| := le_abs_self _
    nlinarith

private lemma circumPoly_no_skip {k : ℕ} (N : Fin k → ℝ)
    {z : Euc 2} (hz : z ∈ circumPoly N)
    {i j m : Fin k} {θi θm θj : ℝ}
    (hi_eq : unitVecDeg θi = unitVecDeg (N i))
    (hm_eq : unitVecDeg θm = unitVecDeg (N m))
    (hj_eq : unitVecDeg θj = unitVecDeg (N j))
    (h1 : θi < θm) (h2 : θm < θj) (h3 : θj < θi + 180)
    (hi : inner ℝ (unitVecDeg (N i)) z = 1)
    (hj : inner ℝ (unitVecDeg (N j)) z = 1) : False := by
  obtain ⟨ha, hb, hc, hlt, hcomb⟩ := unitVecDeg_between_comb h1 h2 h3
  have hin := congrArg (fun u : Euc 2 => inner ℝ u z) hcomb
  simp only [inner_add_left, inner_smul_left, conj_trivial, hi_eq, hm_eq, hj_eq, hi, hj,
    mul_one] at hin
  have hm_le : inner ℝ (unitVecDeg (N m)) z ≤ 1 := hz m
  nlinarith

private lemma circumPoly_no_three {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    {z : Euc 2} (hzP : z ∈ circumPoly N)
    (x y w : Fin k) (hx : inner ℝ (unitVecDeg (N x)) z = 1)
    (hy : inner ℝ (unitVecDeg (N y)) z = 1) (hw : inner ℝ (unitVecDeg (N w)) z = 1)
    (hxy : x < y) (hyw : y < w) : False := by
  have hk0 : 0 < k := by omega
  have h1' : N x < N y := hinc x y hxy
  have h2' : N y < N w := hinc y w hyw
  have h3' : N w < N x + 360 := by
    have ha1 : N ⟨0, hk0⟩ ≤ N x := by
      rcases (show (⟨0, hk0⟩ : Fin k) ≤ x from Nat.zero_le x.val).eq_or_lt with h | h
      · rw [h]
      · exact (hinc _ _ h).le
    have ha2 : N w ≤ N ⟨k - 1, by omega⟩ := by
      rcases (show w ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt w.isLt).eq_or_lt with h | h
      · rw [h]
      · exact (hinc _ _ h).le
    linarith
  by_cases hxw : N w < N x + 180
  · exact circumPoly_no_skip N hzP rfl rfl rfl h1' h2' hxw hx hw
  by_cases hxy' : N x + 360 < N y + 180
  · exact circumPoly_no_skip N hzP rfl rfl (unitVecDeg_periodic _) h2' h3' hxy' hy hx
  by_cases hyw' : N y + 360 < N w + 180
  · exact circumPoly_no_skip N hzP rfl (unitVecDeg_periodic _)
      (unitVecDeg_periodic _) h3' (by linarith) hyw' hw hy
  push Not at hxw hxy' hyw'
  have hne1 : N x + 180 ≠ N w := by
    intro heq
    have hneg : unitVecDeg (N w) = -unitVecDeg (N x) := by
      rw [← heq]; ext r; fin_cases r <;>
        simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
    rw [hneg, inner_neg_left, hx] at hw; linarith
  have hne2 : N x + 180 ≠ N y := by
    intro heq
    have hneg : unitVecDeg (N y) = -unitVecDeg (N x) := by
      rw [← heq]; ext r; fin_cases r <;>
        simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
    rw [hneg, inner_neg_left, hx] at hy; linarith
  have hne3 : N y + 180 ≠ N w := by
    intro heq
    have hneg : unitVecDeg (N w) = -unitVecDeg (N y) := by
      rw [← heq]; ext r; fin_cases r <;>
        simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
    rw [hneg, inner_neg_left, hy] at hw; linarith
  have hlt1 : N y < N x + 180 := lt_of_le_of_ne (by linarith) (Ne.symm hne2)
  have hlt2 : N x + 180 < N w := lt_of_le_of_ne hxw hne1
  have hlt3 : N w < N y + 180 := lt_of_le_of_ne (by linarith) (Ne.symm hne3)
  obtain ⟨ha, hb, hc, _, hcomb⟩ := unitVecDeg_between_comb hlt1 hlt2 hlt3
  have hneg : unitVecDeg (N x + 180) = -unitVecDeg (N x) := by
    ext r; fin_cases r <;>
      simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
  have hin := congrArg (fun u : Euc 2 => inner ℝ u z) hcomb
  simp only [inner_add_left, inner_smul_left, conj_trivial, hneg, inner_neg_left,
    hx, hy, hw, mul_one] at hin
  linarith

private lemma circumPoly_active_adjacent {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    {z : Euc 2} (hz : z ∈ frontier (circumPoly N)) :
    ∃ i : Fin k, ∀ j : Fin k, inner ℝ (unitVecDeg (N j)) z = 1 →
      j = i ∨ j = cycNext (by omega) i := by
  have hk0 : 0 < k := by omega
  have hclosed : IsClosed (circumPoly N) := by
    have : circumPoly N = ⋂ i : Fin k, {x : Euc 2 | inner ℝ (unitVecDeg (N i)) x ≤ 1} := by
      ext x; simp [circumPoly]
    rw [this]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hzP : z ∈ circumPoly N := hclosed.closure_eq ▸ hz.1
  have hactive_ex : ∃ i : Fin k, inner ℝ (unitVecDeg (N i)) z = 1 := by
    by_contra! h
    have hint : z ∈ interior (circumPoly N) :=
      circumPoly_open_inner_subset N fun i => lt_of_le_of_ne (hzP i) (h i)
    exact hz.2 hint
  obtain ⟨i₀, hi₀⟩ := hactive_ex
  have h0le : ∀ a : Fin k, N ⟨0, hk0⟩ ≤ N a := fun a => by
    rcases (show (⟨0, hk0⟩ : Fin k) ≤ a from Nat.zero_le a.val).eq_or_lt with h | h
    · rw [h]
    · exact (hinc _ _ h).le
  have hlelast : ∀ a : Fin k, N a ≤ N ⟨k - 1, by omega⟩ := fun a => by
    rcases (show a ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt a.isLt).eq_or_lt with h | h
    · rw [h]
    · exact (hinc _ _ h).le
  by_cases hother : ∃ j : Fin k, j ≠ i₀ ∧ inner ℝ (unitVecDeg (N j)) z = 1
  · obtain ⟨j₀, hj₀ne, hj₀⟩ := hother
    have hpair : ∀ (a b : Fin k), a < b →
        inner ℝ (unitVecDeg (N a)) z = 1 → inner ℝ (unitVecDeg (N b)) z = 1 →
        b = cycNext hk0 a ∨ a = cycNext hk0 b := by
      intro a b hab ha hb
      have hlt : N a < N b := hinc a b hab
      have hspan_ab : N b < N a + 360 := by linarith [h0le a, hlelast b]
      have hne180 : N b ≠ N a + 180 := by
        intro heq
        have hneg : unitVecDeg (N b) = -unitVecDeg (N a) := by
          rw [heq]; ext r; fin_cases r <;>
            simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
        rw [hneg, inner_neg_left, ha] at hb
        linarith
      rcases lt_or_gt_of_ne hne180 with hshort | hlong
      · left
        have hno_between : ∀ m : Fin k, ¬ (a < m ∧ m < b) := by
          intro m ⟨ham, hmb⟩
          exact circumPoly_no_skip N hzP rfl rfl rfl (hinc a m ham) (hinc m b hmb)
            hshort ha hb
        have hval : b.val = a.val + 1 := by
          by_contra hne
          have hlt2 : a.val + 1 < b.val := by omega
          exact hno_between ⟨a.val + 1, by omega⟩ ⟨Nat.lt_succ_self _, hlt2⟩
        unfold cycNext
        have hlt_k : a.val + 1 < k := by omega
        simp [hlt_k]; exact Fin.ext hval
      · right
        have hno_out : ∀ m : Fin k, ¬ (m < a ∨ b < m) := by
          intro m hm
          rcases hm with hma | hbm
          · exact circumPoly_no_skip N hzP rfl (unitVecDeg_periodic (N m))
              (unitVecDeg_periodic (N a))
              (by linarith [hspan, h0le m, hlelast b])
              (by linarith [hinc m a hma])
              (by linarith) hb ha
          · exact circumPoly_no_skip N hzP rfl rfl (unitVecDeg_periodic (N a))
              (hinc b m hbm)
              (by linarith [hspan, h0le a, hlelast m])
              (by linarith) hb ha
        have ha0 : a.val = 0 := by
          by_contra hne
          exact hno_out ⟨0, hk0⟩ (Or.inl (show (⟨0, hk0⟩ : Fin k) < a from Nat.pos_of_ne_zero hne))
        have hbk : b.val = k - 1 := by
          by_contra hne
          exact hno_out ⟨k - 1, by omega⟩
            (Or.inr (show b < ⟨k - 1, by omega⟩ from Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt b.isLt) hne))
        unfold cycNext
        have hnot : ¬ b.val + 1 < k := by omega
        simp [hnot]; exact Fin.ext ha0
    have hpair_sym : ∀ (a b : Fin k), a ≠ b →
        inner ℝ (unitVecDeg (N a)) z = 1 → inner ℝ (unitVecDeg (N b)) z = 1 →
        b = cycNext hk0 a ∨ a = cycNext hk0 b := by
      intro a b hab ha hb
      rcases lt_or_gt_of_ne hab with h | h
      · exact hpair a b h ha hb
      · exact (hpair b a h hb ha).symm
    have hdistinct_false : ∀ m : Fin k, m ≠ i₀ → m ≠ j₀ →
        inner ℝ (unitVecDeg (N m)) z = 1 → False := by
      intro m hmi hmj hm
      rcases lt_or_gt_of_ne hj₀ne with hji | hij
      · rcases lt_or_gt_of_ne hmi with hmi' | him'
        · rcases lt_or_gt_of_ne hmj with hmj' | hjm'
          · exact circumPoly_no_three hk N hinc hspan hzP m j₀ i₀ hm hj₀ hi₀ hmj' hji
          · exact circumPoly_no_three hk N hinc hspan hzP j₀ m i₀ hj₀ hm hi₀ hjm' hmi'
        · exact circumPoly_no_three hk N hinc hspan hzP j₀ i₀ m hj₀ hi₀ hm hji him'
      · rcases lt_or_gt_of_ne hmi with hmi' | him'
        · exact circumPoly_no_three hk N hinc hspan hzP m i₀ j₀ hm hi₀ hj₀ hmi' hij
        · rcases lt_or_gt_of_ne hmj with hmj' | hjm'
          · exact circumPoly_no_three hk N hinc hspan hzP i₀ m j₀ hi₀ hm hj₀ him' hmj'
          · exact circumPoly_no_three hk N hinc hspan hzP i₀ j₀ m hi₀ hj₀ hm hij hjm'
    rcases hpair_sym i₀ j₀ hj₀ne.symm hi₀ hj₀ with h1 | h1
    · refine ⟨i₀, fun m hm => ?_⟩
      by_cases hmi : m = i₀
      · exact Or.inl hmi
      by_cases hmj : m = j₀
      · exact Or.inr (hmj.trans h1)
      exact False.elim (hdistinct_false m hmi hmj hm)
    · refine ⟨j₀, fun m hm => ?_⟩
      by_cases hmj : m = j₀
      · exact Or.inl hmj
      by_cases hmi : m = i₀
      · exact Or.inr (hmi.trans h1)
      exact False.elim (hdistinct_false m hmi hmj hm)
  · push Not at hother
    refine ⟨i₀, fun j hj => ?_⟩
    by_contra hne
    push Not at hne
    exact hother j hne.1 hj

private lemma circumPoly_hasMinLightAngle {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ) {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 180)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin k, cycNextAngle (by omega) N i - N i ≤ 180 - φ) :
    HasMinLightAngle (circumPoly N) φ := by
  have hk0 : 0 < k := by omega
  have hbody := circumPoly_isConvexBody hk N hφ hφ' hinc hspan hgap
  intro z hz
  obtain ⟨i, hi⟩ := circumPoly_active_adjacent hk N hinc hspan hz
  refine ⟨cycNextAngle hk0 N i + 90, ?_⟩
  rintro v ⟨ψ, ⟨hψ1, hψ2⟩, rfl⟩
  refine ⟨unitVecDeg_norm ψ, circumPoly_illuminates_of_strict N (hbody.frontier_subset hz)
    (by intro h0; have := unitVecDeg_norm ψ; rw [h0, norm_zero] at this; norm_num at this) ?_⟩
  intro j hj
  have hgi := hgap i
  have hni_lt : N i < cycNextAngle hk0 N i := by
    unfold cycNextAngle
    split_ifs with h
    · exact hinc i ⟨i.val + 1, h⟩ (Nat.lt_succ_self _)
    · have : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [this]; exact hspan
  rcases hi j hj with hji | hji
  · rw [hji, unitVecDeg_inner]
    have heq : Real.cos (degToRad (N i - ψ)) = Real.cos (degToRad (ψ - N i)) := by
      rw [show degToRad (N i - ψ) = -degToRad (ψ - N i) by unfold degToRad; ring, Real.cos_neg]
    rw [heq]
    exact cos_deg_neg_of_Ioo (by linarith) (by linarith)
  · rw [hji, ← unitVecDeg_cycNextAngle hk0 N i, unitVecDeg_inner]
    have heq : Real.cos (degToRad (cycNextAngle hk0 N i - ψ)) =
        Real.cos (degToRad (ψ - cycNextAngle hk0 N i)) := by
      rw [show degToRad (cycNextAngle hk0 N i - ψ) = -degToRad (ψ - cycNextAngle hk0 N i) by
        unfold degToRad; ring, Real.cos_neg]
    rw [heq]
    exact cos_deg_neg_of_Ioo (by linarith) (by linarith)

private lemma circumPoly_corner_must_hit {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    (i : Fin k) (hgi : cycNextAngle (by omega) N i - N i < 180) :
    ∃ z ∈ frontier (circumPoly N), ∀ v : Euc 2, ‖v‖ = 1 →
      Illuminates (circumPoly N) v z →
      v ∈ openArcDeg (cycNextAngle (by omega) N i + 90)
        (180 - (cycNextAngle (by omega) N i - N i)) := by
  have hk0 : 0 < k := by omega
  have hni_lt : N i < cycNextAngle hk0 N i := by
    unfold cycNextAngle
    split_ifs with h
    · exact hinc i ⟨i.val + 1, h⟩ (Nat.lt_succ_self _)
    · have : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
      rw [this]; exact hspan
  let m := (N i + cycNextAngle hk0 N i) / 2
  let h := (cycNextAngle hk0 N i - N i) / 2
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hh90 : h < 90 := by dsimp [h]; linarith
  have hcos_pos : 0 < Real.cos (degToRad h) := cos_deg_pos_of_Ioo (by linarith) hh90
  let z : Euc 2 := (Real.cos (degToRad h))⁻¹ • unitVecDeg m
  have hz_i : inner ℝ (unitVecDeg (N i)) z = 1 := by
    simp only [z, inner_smul_right, unitVecDeg_inner]
    have : N i - m = -h := by dsimp [m, h]; ring
    rw [this, show degToRad (-h) = -degToRad h by unfold degToRad; ring, Real.cos_neg,
      inv_mul_cancel₀ hcos_pos.ne']
  have hz_next : inner ℝ (unitVecDeg (N (cycNext hk0 i))) z = 1 := by
    rw [← unitVecDeg_cycNextAngle hk0 N i]
    simp only [z, inner_smul_right, unitVecDeg_inner]
    have : cycNextAngle hk0 N i - m = h := by dsimp [m, h]; ring
    rw [this, inv_mul_cancel₀ hcos_pos.ne']
  have hzP : z ∈ circumPoly N := by
    intro j
    by_cases hji : j = i
    · rw [hji, hz_i]
    by_cases hjn : j = cycNext hk0 i
    · rw [hjn, hz_next]
    simp only [z, inner_smul_right, unitVecDeg_inner]
    rw [inv_mul_le_iff₀ hcos_pos, mul_one]
    let q : ℤ := ⌊(N j - (m - 180)) / 360⌋
    let θ : ℝ := N j - 360 * (q : ℝ)
    have hθ_lo : m - 180 ≤ θ := by
      have := Int.floor_le ((N j - (m - 180)) / 360); dsimp [θ, q]; linarith
    have hθ_hi : θ < m + 180 := by
      have := Int.lt_floor_add_one ((N j - (m - 180)) / 360); dsimp [θ, q]; linarith
    have hcos_eq : Real.cos (degToRad (N j - m)) = Real.cos (degToRad (θ - m)) := by
      have harg : degToRad (N j - m) = degToRad (θ - m) + (q : ℝ) * (2 * Real.pi) := by
        dsimp [θ, degToRad]; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
    rw [hcos_eq, ← Real.cos_abs (degToRad (θ - m))]
    have habs_ge : h ≤ |θ - m| := by
      by_contra! hlt
      rw [abs_lt] at hlt
      have h1 : N i < θ := by dsimp [m, h] at hlt; linarith
      have h2 : θ < cycNextAngle hk0 N i := by dsimp [m, h] at hlt; linarith
      have h0_le : N ⟨0, hk0⟩ ≤ N j := by
        rcases (show (⟨0, hk0⟩ : Fin k) ≤ j from Nat.zero_le j.val).eq_or_lt with h' | h'
        · rw [h']
        · exact (hinc _ _ h').le
      have hj_le : N j ≤ N ⟨k - 1, by omega⟩ := by
        rcases (show j ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt j.isLt).eq_or_lt with h' | h'
        · rw [h']
        · exact (hinc _ _ h').le
      have h0_le_i : N ⟨0, hk0⟩ ≤ N i := by
        rcases (show (⟨0, hk0⟩ : Fin k) ≤ i from Nat.zero_le i.val).eq_or_lt with h' | h'
        · rw [h']
        · exact (hinc _ _ h').le
      have hi_le : N i ≤ N ⟨k - 1, by omega⟩ := by
        rcases (show i ≤ ⟨k - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt).eq_or_lt with h' | h'
        · rw [h']
        · exact (hinc _ _ h').le
      unfold cycNextAngle at h2
      split_ifs at h2 with hi_lt
      · have hnext_le : N ⟨i.val + 1, hi_lt⟩ ≤ N ⟨k - 1, by omega⟩ := by
          rcases (show (⟨i.val + 1, hi_lt⟩ : Fin k) ≤ ⟨k - 1, by omega⟩ from
            Nat.le_sub_one_of_lt hi_lt).eq_or_lt with h' | h'
          · rw [h']
          · exact (hinc _ _ h').le
        have hq0 : q = 0 := by
          have : -1 < (q : ℝ) ∧ (q : ℝ) < 1 := by
            dsimp [θ] at h1 h2
            constructor <;> linarith
          have hq1 : (-1 : ℤ) < q := by exact_mod_cast this.1
          have hq2 : q < (1 : ℤ) := by exact_mod_cast this.2
          omega
        dsimp [θ] at h1 h2; rw [hq0] at h1 h2; simp only [Int.cast_zero, mul_zero, sub_zero] at h1 h2
        have hlt1 : i < j := by
          by_contra! hle
          rcases hle.eq_or_lt with rfl | hlt'
          · exact hji rfl
          · linarith [hinc j i hlt']
        have hlt2 : j < ⟨i.val + 1, hi_lt⟩ := by
          by_contra! hle
          rcases hle.eq_or_lt with h' | hlt'
          · exact hjn (by rw [← h']; unfold cycNext; simp [hi_lt])
          · linarith [hinc _ j hlt']
        have : i.val < j.val ∧ j.val < i.val + 1 := ⟨hlt1, hlt2⟩
        omega
      · have hi_last : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [hi_last] at h1
        have hq01 : q = 0 ∨ q = -1 := by
          have : -2 < (q : ℝ) ∧ (q : ℝ) < 1 := by
            dsimp [θ] at h1 h2; constructor <;> linarith
          have hq1 : (-2 : ℤ) < q := by exact_mod_cast this.1
          have hq2 : q < (1 : ℤ) := by exact_mod_cast this.2
          omega
        dsimp [θ] at h1 h2
        rcases hq01 with hq0 | hq1
        · rw [hq0] at h1; simp only [Int.cast_zero, mul_zero, sub_zero] at h1; linarith
        · rw [hq1] at h2; simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            sub_neg_eq_add] at h2; linarith
    have hrad_ge : degToRad h ≤ |degToRad (θ - m)| := by
      have hpi : 0 < Real.pi / 180 := by positivity
      rw [show degToRad (θ - m) = (θ - m) * (Real.pi / 180) from rfl, abs_mul, abs_of_pos hpi]
      unfold degToRad; nlinarith
    have hrad_le : |degToRad (θ - m)| ≤ Real.pi := by
      rw [abs_le]; unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
    exact Real.antitoneOn_cos
      ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, hrad_le⟩ hrad_ge
  refine ⟨z, ⟨subset_closure hzP, circumPoly_not_interior_of_eq N hz_i⟩, ?_⟩
  intro v hv hill
  obtain ⟨_, s, hs, hzs⟩ := hill
  have hlt_i : inner ℝ (unitVecDeg (N i)) (z + s • v) < 1 := by
    have hle : inner ℝ (unitVecDeg (N i)) (z + s • v) ≤ 1 := interior_subset hzs i
    exact lt_of_le_of_ne hle fun heq => circumPoly_not_interior_of_eq N heq hzs
  have hlt_next : inner ℝ (unitVecDeg (N (cycNext hk0 i))) (z + s • v) < 1 := by
    have hle : inner ℝ (unitVecDeg (N (cycNext hk0 i))) (z + s • v) ≤ 1 :=
      interior_subset hzs (cycNext hk0 i)
    exact lt_of_le_of_ne hle fun heq => circumPoly_not_interior_of_eq N heq hzs
  have heq_i : inner ℝ (unitVecDeg (N i)) (z + s • v) =
      1 + s * inner ℝ (unitVecDeg (N i)) v := by
    rw [inner_add_right, hz_i, inner_smul_right]
  have heq_next : inner ℝ (unitVecDeg (N (cycNext hk0 i))) (z + s • v) =
      1 + s * inner ℝ (unitVecDeg (N (cycNext hk0 i))) v := by
    rw [inner_add_right, hz_next, inner_smul_right]
  rw [heq_i] at hlt_i
  rw [heq_next] at hlt_next
  have hvi : inner ℝ (unitVecDeg (N i)) v < 0 := by nlinarith
  have hvn : inner ℝ (unitVecDeg (N (cycNext hk0 i))) v < 0 := by nlinarith
  obtain ⟨ψ₀, _, rfl⟩ := exists_angle_unitVecDeg hv
  let q : ℤ := ⌊(ψ₀ - (N i - 90)) / 360⌋
  let ψ : ℝ := ψ₀ - 360 * (q : ℝ)
  have hψ_eq : unitVecDeg ψ = unitVecDeg ψ₀ := by
    have := angle_period ψ q; simpa [ψ, sub_add_cancel] using this.symm
  have hψ_lo : N i - 90 ≤ ψ := by
    have := Int.floor_le ((ψ₀ - (N i - 90)) / 360); dsimp [ψ, q]; linarith
  have hψ_hi : ψ < N i + 270 := by
    have := Int.lt_floor_add_one ((ψ₀ - (N i - 90)) / 360); dsimp [ψ, q]; linarith
  rw [← hψ_eq, unitVecDeg_inner] at hvi
  rw [← hψ_eq, ← unitVecDeg_cycNextAngle hk0 N i, unitVecDeg_inner] at hvn
  have hψ_gt1 : N i + 90 < ψ := by
    by_contra! hle
    have hnn := cos_deg_nonneg_of_Icc (x := N i - ψ) (by linarith) (by linarith)
    linarith
  have hψ_gt2 : cycNextAngle hk0 N i + 90 < ψ := by
    by_contra! hle
    have hnn := cos_deg_nonneg_of_Icc (x := cycNextAngle hk0 N i - ψ) (by linarith) (by linarith)
    linarith
  exact ⟨ψ, ⟨hψ_gt2, by linarith⟩, hψ_eq.symm⟩

private lemma circumPoly_isTriangle (N : Fin 3 → ℝ)
    (h01 : N 0 < N 1) (h12 : N 1 < N 2) (h20 : N 2 < N 0 + 360)
    (hg0 : N 1 - N 0 < 180) (hg1 : N 2 - N 1 < 180) (hg2 : N 0 + 360 - N 2 < 180) :
    IsTriangle (circumPoly N) := by
  have hinc : ∀ i j : Fin 3, i < j → N i < N j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hspan : N ⟨3 - 1, by omega⟩ < N ⟨0, by omega⟩ + 360 := h20
  let corner : Fin 3 → Euc 2 := fun i =>
    let m := (N i + cycNextAngle (by omega) N i) / 2
    let h := (cycNextAngle (by omega) N i - N i) / 2
    (Real.cos (degToRad h))⁻¹ • unitVecDeg m
  have hcorner_eq : ∀ i : Fin 3,
      inner ℝ (unitVecDeg (N i)) (corner i) = 1 ∧
      inner ℝ (unitVecDeg (N (cycNext (by omega) i))) (corner i) = 1 := by
    intro i
    have hgi : cycNextAngle (by omega) N i - N i < 180 := by
      fin_cases i <;> simp [cycNextAngle] <;> linarith
    have hni : N i < cycNextAngle (by omega) N i := by
      fin_cases i <;> simp [cycNextAngle] <;> linarith
    have hcos : 0 < Real.cos (degToRad ((cycNextAngle (by omega) N i - N i) / 2)) :=
      cos_deg_pos_of_Ioo (by linarith) (by linarith)
    constructor
    · simp only [corner, inner_smul_right, unitVecDeg_inner]
      have : N i - (N i + cycNextAngle (by omega) N i) / 2 =
          -((cycNextAngle (by omega) N i - N i) / 2) := by ring
      rw [this, show degToRad (-((cycNextAngle (by omega) N i - N i) / 2)) =
          -degToRad ((cycNextAngle (by omega) N i - N i) / 2) by unfold degToRad; ring,
        Real.cos_neg, inv_mul_cancel₀ hcos.ne']
    · rw [← unitVecDeg_cycNextAngle (by omega) N i]
      simp only [corner, inner_smul_right, unitVecDeg_inner]
      have : cycNextAngle (by omega) N i - (N i + cycNextAngle (by omega) N i) / 2 =
          (cycNextAngle (by omega) N i - N i) / 2 := by ring
      rw [this, inv_mul_cancel₀ hcos.ne']
  obtain ⟨ha, hb, hc, _, hcomb⟩ := unitVecDeg_between_comb
    (show N 1 < N 0 + 180 by linarith) (show N 0 + 180 < N 2 by linarith)
    (show N 2 < N 1 + 180 by linarith)
  set a := Real.sin (degToRad (N 2 - (N 0 + 180)))
  set b := Real.sin (degToRad (N 0 + 180 - N 1))
  set c := Real.sin (degToRad (N 2 - N 1))
  have hneg : unitVecDeg (N 0 + 180) = -unitVecDeg (N 0) := by
    ext r; fin_cases r <;>
      simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
  have hzero : c • unitVecDeg (N 0) + a • unitVecDeg (N 1) + b • unitVecDeg (N 2) = 0 := by
    have h1 : c • unitVecDeg (N 0) + (a • unitVecDeg (N 1) + b • unitVecDeg (N 2)) = 0 := by
      rw [hcomb, hneg, smul_neg, add_neg_cancel]
    rwa [← add_assoc] at h1
  have hzero_inner : ∀ y : Euc 2,
      c * inner ℝ (unitVecDeg (N 0)) y + a * inner ℝ (unitVecDeg (N 1)) y +
        b * inner ℝ (unitVecDeg (N 2)) y = 0 := by
    intro y
    have h := congrArg (fun u : Euc 2 => inner ℝ u y) hzero
    simpa only [inner_add_left, inner_smul_left, conj_trivial, inner_zero_left] using h
  have hz0_0 : inner ℝ (unitVecDeg (N 0)) (corner 0) = 1 := (hcorner_eq 0).1
  have hz0_1 : inner ℝ (unitVecDeg (N 1)) (corner 0) = 1 := by
    simpa [cycNext] using (hcorner_eq 0).2
  have hz1_1 : inner ℝ (unitVecDeg (N 1)) (corner 1) = 1 := (hcorner_eq 1).1
  have hz1_2 : inner ℝ (unitVecDeg (N 2)) (corner 1) = 1 := by
    simpa [cycNext] using (hcorner_eq 1).2
  have hz2_2 : inner ℝ (unitVecDeg (N 2)) (corner 2) = 1 := (hcorner_eq 2).1
  have hz2_0 : inner ℝ (unitVecDeg (N 0)) (corner 2) = 1 := by
    simpa [cycNext] using (hcorner_eq 2).2
  have hz0_2 : inner ℝ (unitVecDeg (N 2)) (corner 0) = -(c + a) / b := by
    have := hzero_inner (corner 0); rw [hz0_0, hz0_1] at this
    field_simp [hb.ne']; linarith
  have hz1_0 : inner ℝ (unitVecDeg (N 0)) (corner 1) = -(a + b) / c := by
    have := hzero_inner (corner 1); rw [hz1_1, hz1_2] at this
    field_simp [hc.ne']; linarith
  have hz2_1 : inner ℝ (unitVecDeg (N 1)) (corner 2) = -(b + c) / a := by
    have := hzero_inner (corner 2); rw [hz2_2, hz2_0] at this
    field_simp [ha.ne']; linarith
  have hmem_corner : ∀ i : Fin 3, corner i ∈ circumPoly N := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only
    · exact hz0_0.le
    · exact hz0_1.le
    · change inner ℝ (unitVecDeg (N 2)) (corner 0) ≤ 1
      rw [hz0_2]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le) zero_le_one
    · change inner ℝ (unitVecDeg (N 0)) (corner 1) ≤ 1
      rw [hz1_0]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le) zero_le_one
    · exact hz1_1.le
    · exact hz1_2.le
    · exact hz2_0.le
    · change inner ℝ (unitVecDeg (N 1)) (corner 2) ≤ 1
      rw [hz2_1]; exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le) zero_le_one
    · exact hz2_2.le
  have hconv : Convex ℝ (circumPoly N) := by
    intro x hx y hy s t hs ht hst j
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    nlinarith [hx j, hy j]
  refine ⟨corner 0, corner 1, corner 2, ?_⟩
  apply Set.Subset.antisymm
  · intro x hx
    let S := a + b + c
    have hS : 0 < S := by positivity
    let α₀ := b * (1 - inner ℝ (unitVecDeg (N 2)) x) / S
    let α₁ := c * (1 - inner ℝ (unitVecDeg (N 0)) x) / S
    let α₂ := a * (1 - inner ℝ (unitVecDeg (N 1)) x) / S
    have hα₀ : 0 ≤ α₀ := div_nonneg (mul_nonneg hb.le (sub_nonneg.mpr (hx 2))) hS.le
    have hα₁ : 0 ≤ α₁ := div_nonneg (mul_nonneg hc.le (sub_nonneg.mpr (hx 0))) hS.le
    have hα₂ : 0 ≤ α₂ := div_nonneg (mul_nonneg ha.le (sub_nonneg.mpr (hx 1))) hS.le
    have hsum : α₀ + α₁ + α₂ = 1 := by
      dsimp [α₀, α₁, α₂]
      have hz := hzero_inner x
      field_simp [hS.ne']
      dsimp [S]; linarith
    let w := α₀ • corner 0 + α₁ • corner 1 + α₂ • corner 2
    have hw_eq : w = x := by
      apply vec_eq_of_inner_unitVecDeg h01 (by linarith)
      · simp only [w, inner_add_right, inner_smul_right, hz0_0, hz1_0, hz2_0, mul_one]
        have h1 : α₀ + α₁ * (-(a + b) / c) + α₂ = 1 - α₁ * (S / c) := by
          field_simp [hc.ne']; dsimp [S]; nlinarith [hsum]
        rw [h1]
        dsimp [α₁]
        field_simp [hS.ne', hc.ne']
        ring
      · simp only [w, inner_add_right, inner_smul_right, hz0_1, hz1_1, hz2_1, mul_one]
        have h1 : α₀ + α₁ + α₂ * (-(b + c) / a) = 1 - α₂ * (S / a) := by
          field_simp [ha.ne']; dsimp [S]; nlinarith [hsum]
        rw [h1]
        dsimp [α₂]
        field_simp [hS.ne', ha.ne']
        ring
    rw [← hw_eq]
    have h0m : corner 0 ∈ convexHull ℝ ({corner 0, corner 1, corner 2} : Set (Euc 2)) :=
      subset_convexHull ℝ _ (by simp)
    have h1m : corner 1 ∈ convexHull ℝ ({corner 0, corner 1, corner 2} : Set (Euc 2)) :=
      subset_convexHull ℝ _ (by simp)
    have h2m : corner 2 ∈ convexHull ℝ ({corner 0, corner 1, corner 2} : Set (Euc 2)) :=
      subset_convexHull ℝ _ (by simp)
    have hch := convex_convexHull ℝ ({corner 0, corner 1, corner 2} : Set (Euc 2))
    by_cases h01s : α₀ + α₁ = 0
    · have hα₀0 : α₀ = 0 := by linarith
      have hα₁0 : α₁ = 0 := by linarith
      have hα₂1 : α₂ = 1 := by linarith
      simp [w, hα₀0, hα₁0, hα₂1, h2m]
    · have hpos : 0 < α₀ + α₁ := lt_of_le_of_ne (by linarith) (Ne.symm h01s)
      have hmid : (α₀ / (α₀ + α₁)) • corner 0 + (α₁ / (α₀ + α₁)) • corner 1 ∈
          convexHull ℝ ({corner 0, corner 1, corner 2} : Set (Euc 2)) :=
        hch h0m h1m (div_nonneg hα₀ hpos.le) (div_nonneg hα₁ hpos.le)
          (by field_simp [hpos.ne'])
      have hcomb' := hch hmid h2m hpos.le hα₂ hsum
      have hweq : (α₀ + α₁) • ((α₀ / (α₀ + α₁)) • corner 0 + (α₁ / (α₀ + α₁)) • corner 1) +
          α₂ • corner 2 = w := by
        dsimp [w]
        have h1 : (α₀ + α₁) * (α₀ / (α₀ + α₁)) = α₀ := mul_div_cancel₀ _ hpos.ne'
        have h2 : (α₀ + α₁) * (α₁ / (α₀ + α₁)) = α₁ := mul_div_cancel₀ _ hpos.ne'
        generalize corner 0 = c0
        generalize corner 1 = c1
        rw [smul_add, smul_smul, smul_smul, h1, h2]
      rwa [hweq] at hcomb'
  · exact convexHull_min (by
      rintro y (rfl | rfl | rfl)
      · exact hmem_corner 0
      · exact hmem_corner 1
      · exact hmem_corner 2) hconv

private lemma six_tests_miss_of_three_compulsory
    {L : Finset (Euc 2)} (hLcard : L.card ≤ 4)
    {A : Fin 6 → Set (Euc 2)} {I₁ I₂ I₃ : Set (Euc 2)}
    (hd12 : Disjoint I₁ I₂) (hd13 : Disjoint I₁ I₃) (hd23 : Disjoint I₂ I₃)
    (hv1 : ∃ v ∈ L, v ∈ I₁) (hv2 : ∃ v ∈ L, v ∈ I₂) (hv3 : ∃ v ∈ L, v ∈ I₃)
    (h1 : ∀ v ∈ I₁, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1)
    (h2 : ∀ v ∈ I₂, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1)
    (h3 : ∀ v ∈ I₃, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1)
    (hany : ∀ v : Euc 2, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 2) :
    ∃ j : Fin 6, Disjoint (L : Set (Euc 2)) (A j) := by
  obtain ⟨v₁, hv₁L, hv₁I⟩ := hv1
  obtain ⟨v₂, hv₂L, hv₂I⟩ := hv2
  obtain ⟨v₃, hv₃L, hv₃I⟩ := hv3
  have h12 : v₁ ≠ v₂ := fun he => Set.disjoint_left.mp hd12 hv₁I (he ▸ hv₂I)
  have h13 : v₁ ≠ v₃ := fun he => Set.disjoint_left.mp hd13 hv₁I (he ▸ hv₃I)
  have h23 : v₂ ≠ v₃ := fun he => Set.disjoint_left.mp hd23 hv₂I (he ▸ hv₃I)
  let hit : Euc 2 → Finset (Fin 6) := fun v => Finset.univ.filter fun j : Fin 6 => v ∈ A j
  let T : Finset (Euc 2) := {v₁, v₂, v₃}
  have hTsub : T ⊆ L := by
    intro v hv; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hTcard : T.card = 3 := by
    simp [T, h12, h13, h23]
  have hrest_card : (L \ T).card ≤ 1 := by
    have := Finset.card_sdiff_of_subset hTsub
    omega
  have hsum : (L.biUnion hit).card ≤ 5 := by
    calc (L.biUnion hit).card
        ≤ ∑ v ∈ L, (hit v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ T, (hit v).card + ∑ v ∈ L \ T, (hit v).card := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hTsub]
      _ ≤ ((hit v₁).card + (hit v₂).card + (hit v₃).card) + (L \ T).card * 2 := by
          have hTsum : ∑ v ∈ T, (hit v).card = (hit v₁).card + (hit v₂).card + (hit v₃).card := by
            simp [T, h12, h13, h23, add_assoc]
          have hRsum : ∑ v ∈ L \ T, (hit v).card ≤ (L \ T).card * 2 := by
            calc ∑ v ∈ L \ T, (hit v).card ≤ ∑ _v ∈ L \ T, 2 :=
                  Finset.sum_le_sum fun v _ => hany v
              _ = (L \ T).card * 2 := by simp
          linarith
      _ ≤ 5 := by
          have c1 : (hit v₁).card ≤ 1 := h1 v₁ hv₁I
          have c2 : (hit v₂).card ≤ 1 := h2 v₂ hv₂I
          have c3 : (hit v₃).card ≤ 1 := h3 v₃ hv₃I
          omega
  have hlt : (L.biUnion hit).card < (Finset.univ : Finset (Fin 6)).card := by
    simpa using Nat.lt_of_le_of_lt hsum (by decide : 5 < 6)
  obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨j, Set.disjoint_left.mpr fun v hvL hvA => hjnot ?_⟩
  exact Finset.mem_biUnion.mpr ⟨v, hvL, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hvA⟩⟩

private lemma card_filter_le_one_of_pairwise_disjoint {ι : Type*} [Fintype ι]
    {A : ι → Set (Euc 2)} {S : Finset ι}
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (A a) (A b)) (v : Euc 2) :
    (S.filter fun j => v ∈ A j).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  by_contra hab
  exact Set.disjoint_left.mp (hdisj a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hab)
    (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

private lemma card_filter_fin6_le_two_of_even_odd {A : Fin 6 → Set (Euc 2)}
    (heven : Disjoint (A 0) (A 2) ∧ Disjoint (A 0) (A 4) ∧ Disjoint (A 2) (A 4))
    (hodd : Disjoint (A 1) (A 3) ∧ Disjoint (A 1) (A 5) ∧ Disjoint (A 3) (A 5)) (v : Euc 2) :
    (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 2 := by
  let E : Finset (Fin 6) := {0, 2, 4}
  let O : Finset (Fin 6) := {1, 3, 5}
  have huniv : (Finset.univ : Finset (Fin 6)) = E ∪ O := by decide
  rw [huniv, Finset.filter_union]
  have hE : (E.filter fun j => v ∈ A j).card ≤ 1 := by
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp_all [E, Disjoint.symm]
  have hO : (O.filter fun j => v ∈ A j).card ≤ 1 := by
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp_all [O, Disjoint.symm]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hE hO)

private lemma base_triangle {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 45) (a : ℝ) :
    ∃ T : Set (Euc 2), IsTriangle T ∧ IsConvexBody T ∧ HasMinLightAngle T φ ∧
      ∀ L : Finset (Euc 2), IsFourUnitIllum T L →
        (∃ x : ℝ, a < x ∧ x < a + φ ∧ unitVecDeg x ∈ L) ∧
        (∃ y : ℝ, a + 180 - φ < y ∧ y < a + 180 ∧ unitVecDeg y ∈ L) := by
  let N : Fin 3 → ℝ := ![a + φ - 270, a - 90, a + 90 - φ]
  have h01 : N 0 < N 1 := by simp [N]; linarith
  have h12 : N 1 < N 2 := by simp [N]; linarith
  have h20 : N 2 < N 0 + 360 := by simp [N]; linarith
  have hinc : ∀ i j : Fin 3, i < j → N i < N j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hgap : ∀ i : Fin 3, cycNextAngle (by omega) N i - N i ≤ 180 - φ := by
    intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
  refine ⟨circumPoly N,
    circumPoly_isTriangle N h01 h12 h20 (by simp [N]; linarith) (by simp [N]; linarith)
      (by simp [N]; linarith),
    circumPoly_isConvexBody (by omega) N hφ (by linarith) hinc h20 hgap,
    circumPoly_hasMinLightAngle (by omega) N hφ (by linarith) hinc h20 hgap, ?_⟩
  intro L hL
  obtain ⟨z₀, hz₀, hmust₀⟩ := circumPoly_corner_must_hit (by omega) N hinc h20 0
    (by simp [cycNextAngle, N]; linarith)
  obtain ⟨z₁, hz₁, hmust₁⟩ := circumPoly_corner_must_hit (by omega) N hinc h20 1
    (by simp [cycNextAngle, N]; linarith)
  obtain ⟨u₀, hu₀L, hu₀i⟩ := hL.2.2 z₀ hz₀
  obtain ⟨u₁, hu₁L, hu₁i⟩ := hL.2.2 z₁ hz₁
  have hm₀ := hmust₀ u₀ (hL.2.1 u₀ hu₀L) hu₀i
  have hm₁ := hmust₁ u₁ (hL.2.1 u₁ hu₁L) hu₁i
  have h0e : cycNextAngle (by omega) N 0 = a - 90 := by simp [cycNextAngle, N]
  have h1e : cycNextAngle (by omega) N 1 = a + 90 - φ := by simp [cycNextAngle, N]
  have hn0 : N 0 = a + φ - 270 := by simp [N]
  have hn1 : N 1 = a - 90 := by simp [N]
  rw [h0e, hn0] at hm₀
  rw [h1e, hn1] at hm₁
  rcases hm₀ with ⟨x, ⟨hx1, hx2⟩, rfl⟩
  rcases hm₁ with ⟨y, ⟨hy1, hy2⟩, rfl⟩
  exact ⟨⟨x, by linarith, by linarith, hu₀L⟩, ⟨y, by linarith, by linarith, hu₁L⟩⟩

private lemma hit_of_outside {U : Set ℝ} {L : Finset (Euc 2)}
    (hm : ∀ s : ℝ, IsMissedStart90 L s → s ∈ U)
    {s : ℝ} (hs : s ∉ U) :
    ∃ x : ℝ, s < x ∧ x < s + 90 ∧ unitVecDeg x ∈ L := by
  have hn : ¬ Disjoint (L : Set (Euc 2)) (openArcDeg s 90) :=
    fun hd => hs (hm s hd)
  obtain ⟨u, hu, x, hx, he⟩ := Set.not_disjoint_iff.mp hn
  exact ⟨x, hx.1, hx.2, he ▸ hu⟩

private lemma five_rays_impossible {L : Finset (Euc 2)} (hc : L.card ≤ 4)
    {a b c d e : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hde : d < e) (hea : e < a + 360)
    (ha : unitVecDeg a ∈ L) (hb : unitVecDeg b ∈ L)
    (hc' : unitVecDeg c ∈ L) (hd : unitVecDeg d ∈ L)
    (he : unitVecDeg e ∈ L) : False := by
  let f : Fin 5 → ℝ := ![a, b, c, d, e]
  have hf (i : Fin 5) : unitVecDeg (f i) ∈ L := by
    fin_cases i <;> simp [f, ha, hb, hc', hd, he]
  have hmono : StrictMono f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals norm_num [f] <;> linarith
  have hbound (i : Fin 5) : a ≤ f i ∧ f i ≤ e := by
    constructor <;> fin_cases i <;> norm_num [f] <;> linarith
  let g : Fin 5 → ↥L := fun i => ⟨unitVecDeg (f i), hf i⟩
  have hne (i j : Fin 5) (hij : i < j) : g i ≠ g j := by
    intro heq
    have hlt : f j < f i + 360 := by
      linarith [(hbound i).1, (hbound j).2]
    exact angle_ne (hmono hij) hlt (congrArg Subtype.val heq)
  have hinj : Function.Injective g := by
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact False.elim (hne i j hij h)
    · exact hij
    · exact False.elim (hne j i hij h.symm)
  have h := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin, Fintype.card_coe] at h
  omega

private lemma small_triangle_constraint {φ : ℝ} {U : Set ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 45) (htest : TriangleTest φ U)
    (a t : ℝ) (ht : φ ≤ t) (ht' : t ≤ 90 - φ) :
    a + t ∈ U ∨ a + 180 ∈ U ∨ a + 270 ∈ U := by
  obtain ⟨T, hT, hC, ha, hbase⟩ := base_triangle hφ hφ' a
  obtain ⟨L, hL, hm⟩ := htest T hT hC ha
  obtain ⟨⟨x, hx, hx', hxl⟩, ⟨y, hy, hy', hyl⟩⟩ := hbase L hL
  by_contra! hn
  obtain ⟨b, hb, hb', hbl⟩ := hit_of_outside hm hn.1
  obtain ⟨d, hd, hd', hdl⟩ := hit_of_outside hm hn.2.1
  obtain ⟨e, he, he', hel⟩ := hit_of_outside hm hn.2.2
  exact five_rays_impossible hL.1
    (show x < b by linarith) (show b < y by linarith)
    (show y < d by linarith) (show d < e by linarith)
    (show e < x + 360 by linarith) hxl hbl hyl hdl hel

private noncomputable def flag (U : Set ℝ) (x : ℝ) : ℝ :=
  if x ∈ U then 1 else 0

private noncomputable def lifts (U : Set ℝ) (x : ℝ) : ℝ :=
  flag U x + flag U (x + 90) + flag U (x + 180) + flag U (x + 270)

private def few (U : Set ℝ) : Set ℝ := {x | lifts U x ≤ 1}

private lemma flag_nonneg (U : Set ℝ) (x : ℝ) : 0 ≤ flag U x := by
  unfold flag
  split <;> norm_num

private lemma flag_le_one (U : Set ℝ) (x : ℝ) : flag U x ≤ 1 := by
  unfold flag
  split <;> norm_num

private lemma flag_period {U : Set ℝ} (hU : IsOpenCircleSet U) (x : ℝ) :
    flag U (x + 360) = flag U x := by
  simp only [flag, hU.2]

private lemma lifts_period {U : Set ℝ} (hU : IsOpenCircleSet U) (x : ℝ) :
    lifts U (x + 90) = lifts U x := by
  unfold lifts
  rw [show x + 90 + 90 = x + 180 by ring,
    show x + 90 + 180 = x + 270 by ring,
    show x + 90 + 270 = x + 360 by ring, flag_period hU]
  ring

private lemma few_period {U : Set ℝ} (hU : IsOpenCircleSet U) (x : ℝ) :
    x + 90 ∈ few U ↔ x ∈ few U := by
  simp only [few, Set.mem_setOf_eq, lifts_period hU]

private lemma flag_triple {U : Set ℝ} {a b c : ℝ}
    (h : a ∈ U ∨ b ∈ U ∨ c ∈ U) :
    1 ≤ flag U a + flag U b + flag U c := by
  rcases h with h | h | h
  · have ha : flag U a = 1 := if_pos h
    linarith [flag_nonneg U b, flag_nonneg U c]
  · have hb : flag U b = 1 := if_pos h
    linarith [flag_nonneg U a, flag_nonneg U c]
  · have hc : flag U c = 1 := if_pos h
    linarith [flag_nonneg U a, flag_nonneg U b]

private lemma lifts_constraint {φ : ℝ} {U : Set ℝ}
    (hU : IsOpenCircleSet U)
    (h : ∀ a t : ℝ, φ ≤ t → t ≤ 90 - φ →
      a + t ∈ U ∨ a + 180 ∈ U ∨ a + 270 ∈ U)
    (x t : ℝ) (ht : φ ≤ t) (ht' : t ≤ 90 - φ) :
    4 ≤ lifts U (x + t) + 2 * lifts U x := by
  have h₀ := flag_triple (h x t ht ht')
  have h₁ := flag_triple (h (x + 90) t ht ht')
  have h₂ := flag_triple (h (x + 180) t ht ht')
  have h₃ := flag_triple (h (x + 270) t ht ht')
  rw [show x + 90 + t = x + t + 90 by ring,
    show x + 90 + 180 = x + 270 by ring,
    show x + 90 + 270 = x + 360 by ring, flag_period hU] at h₁
  rw [show x + 180 + t = x + t + 180 by ring,
    show x + 180 + 180 = x + 360 by ring,
    show x + 180 + 270 = x + 90 + 360 by ring,
    flag_period hU, flag_period hU] at h₂
  rw [show x + 270 + t = x + t + 270 by ring,
    show x + 270 + 180 = x + 90 + 360 by ring,
    show x + 270 + 270 = x + 180 + 360 by ring,
    flag_period hU, flag_period hU] at h₃
  unfold lifts
  linarith

private lemma lifts_cases (U : Set ℝ) (x : ℝ) :
    lifts U x = 0 ∨ lifts U x = 1 ∨ 2 ≤ lifts U x := by
  unfold lifts flag
  split_ifs <;> norm_num

private lemma few_closed {U : Set ℝ} (hU : IsOpen U) : IsClosed (few U) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hx' : 1 < lifts U x := lt_of_not_ge hx
  have hev (c : ℝ) :
      ∀ᶠ y in 𝓝 x, flag U (x + c) ≤ flag U (y + c) := by
    by_cases hc : x + c ∈ U
    · have hopen : IsOpen {y : ℝ | y + c ∈ U} :=
        hU.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hc] with y hy
      change y + c ∈ U at hy
      simp [flag, hc, hy]
    · filter_upwards with y
      simpa [flag, hc] using flag_nonneg U (y + c)
  have hev₀ := hev 0
  simp only [add_zero] at hev₀
  filter_upwards [hev₀, hev 90, hev 180, hev 270] with y h₀ h₁ h₂ h₃
  change ¬ lifts U y ≤ 1
  unfold lifts at hx' ⊢
  linarith

private lemma few_separated {φ : ℝ} {U : Set ℝ}
    (h : ∀ x t : ℝ, φ ≤ t → t ≤ 90 - φ →
      4 ≤ lifts U (x + t) + 2 * lifts U x)
    {x : ℝ} (hx : x ∈ few U) {t : ℝ} (ht : φ ≤ t) (ht' : t ≤ 90 - φ) :
    x + t ∉ few U := by
  change lifts U x ≤ 1 at hx
  intro hy
  change lifts U (x + t) ≤ 1 at hy
  linarith [h x t ht ht']

private lemma paired_lifts {φ : ℝ} {U : Set ℝ} (hφ : φ ≤ 45)
    (hU : IsOpenCircleSet U)
    (h : ∀ x t : ℝ, φ ≤ t → t ≤ 90 - φ →
      4 ≤ lifts U (x + t) + 2 * lifts U x)
    (x : ℝ) :
    4 ≤ lifts U x + lifts U (x + 45) + flag (few U) x + flag (few U) (x + 45) := by
  have h₁ := h x 45 hφ (by linarith)
  have h₂ := h (x + 45) 45 hφ (by linarith)
  rw [show x + 45 + 45 = x + 90 by ring, lifts_period hU] at h₂
  have hn₁ := flag_nonneg (few U) x
  have hn₂ := flag_nonneg (few U) (x + 45)
  rcases lifts_cases U x with hx | hx | hx
  · linarith
  · have hf : flag (few U) x = 1 := if_pos (show lifts U x ≤ 1 by linarith)
    linarith
  · rcases lifts_cases U (x + 45) with hy | hy | hy
    · linarith
    · have hf : flag (few U) (x + 45) = 1 :=
        if_pos (show lifts U (x + 45) ≤ 1 by linarith)
      linarith
    · linarith

private lemma flag_indicator (A : Set ℝ) :
    flag A = A.indicator (fun _ : ℝ => (1 : ℝ)) := by
  funext x
  simp [flag, Set.indicator]

private lemma flag_integrable {A : Set ℝ} (hA : MeasurableSet A) (a b : ℝ) :
    IntervalIntegrable (flag A) volume a b := by
  rw [flag_indicator]
  have h : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b :=
    intervalIntegrable_const
  exact ⟨Integrable.indicator h.1 hA, Integrable.indicator h.2 hA⟩

private noncomputable def arcMass (A : Set ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b, flag A x

private lemma arcMass_eq {A : Set ℝ} (hA : MeasurableSet A)
    {a b : ℝ} (hab : a ≤ b) :
    arcMass A a b = (volume (A ∩ Set.Ico a b)).toReal := by
  unfold arcMass
  rw [intervalIntegral.integral_of_le hab, ← integral_Ico_eq_integral_Ioc,
    flag_indicator, integral_indicator hA, Measure.restrict_restrict hA,
    setIntegral_const, smul_eq_mul, mul_one] <;> rfl

private lemma arcMass_add {A : Set ℝ} (hA : MeasurableSet A) (a b c : ℝ) :
    arcMass A a b + arcMass A b c = arcMass A a c := by
  exact intervalIntegral.integral_add_adjacent_intervals
    (flag_integrable hA a b) (flag_integrable hA b c)

private lemma flag_shift_integrable {A : Set ℝ} (hA : MeasurableSet A)
    (a b d : ℝ) :
    IntervalIntegrable (fun x => flag A (x + d)) volume a b := by
  have hm : MeasurableSet {x : ℝ | x + d ∈ A} :=
    hA.preimage (measurable_id.add measurable_const)
  have he : (fun x : ℝ => flag A (x + d)) = flag {x : ℝ | x + d ∈ A} := by
    funext x
    simp only [flag, Set.mem_setOf_eq]
  rw [he]
  exact flag_integrable hm a b

private lemma arcMass_shift (A : Set ℝ) (a b d : ℝ) :
    arcMass {x : ℝ | x + d ∈ A} a b = arcMass A (a + d) (b + d) := by
  have he : flag {x : ℝ | x + d ∈ A} = fun x => flag A (x + d) := by
    funext x
    simp only [flag, Set.mem_setOf_eq]
  unfold arcMass
  rw [he, intervalIntegral.integral_comp_add_right]

private lemma arcMass_period {A : Set ℝ} {p : ℝ} (hA : MeasurableSet A)
    (hp : ∀ x : ℝ, x + p ∈ A ↔ x ∈ A) (a : ℝ) :
    arcMass A a (a + p) = arcMass A 0 p := by
  have he : {x : ℝ | x + p ∈ A} = A := by
    ext x
    exact hp x
  have hs := arcMass_shift A 0 a p
  rw [he, zero_add] at hs
  linarith [arcMass_add hA 0 a (a + p), arcMass_add hA 0 p (a + p)]

private lemma arcMass_circle {A : Set ℝ} (hA : IsOpenCircleSet A) (a : ℝ) :
    arcMass A a (a + 360) = circleMeasureDeg A := by
  rw [arcMass_period hA.1.measurableSet hA.2,
    arcMass_eq hA.1.measurableSet (by norm_num : (0 : ℝ) ≤ 360)]
  rfl

private lemma integral_lower_const {f : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x : ℝ, k ≤ f x) :
    (b - a) * k ≤ ∫ x in a..b, f x := by
  have hk : IntervalIntegrable (fun _ : ℝ => k) volume a b :=
    intervalIntegrable_const
  have ht := intervalIntegral.integral_mono_on hab hk hf (fun x _ => h x)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using ht

private lemma integral_upper_const {f : ℝ → ℝ} {a b k : ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b)
    (h : ∀ x ∈ Set.Icc a b, f x ≤ k) :
    (∫ x in a..b, f x) ≤ (b - a) * k := by
  have hk : IntervalIntegrable (fun _ : ℝ => k) volume a b :=
    intervalIntegrable_const
  have ht := intervalIntegral.integral_mono_on hab hf hk h
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using ht

private lemma arcMass_pair_le {A : Set ℝ} (hA : MeasurableSet A)
    {a b d k : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Set.Icc a b, flag A x + flag A (x + d) ≤ k) :
    arcMass A a b + arcMass A (a + d) (b + d) ≤ (b - a) * k := by
  have hf := flag_integrable hA a b
  have hg := flag_shift_integrable hA a b d
  have ht := integral_upper_const hab (hf.add hg) h
  rw [intervalIntegral.integral_add hf hg,
    intervalIntegral.integral_comp_add_right] at ht
  exact ht

private lemma lifts_integrable {U : Set ℝ} (hU : MeasurableSet U) (a b : ℝ) :
    IntervalIntegrable (lifts U) volume a b := by
  exact (((flag_integrable hU a b).add
    (flag_shift_integrable hU a b 90)).add
    (flag_shift_integrable hU a b 180)).add
    (flag_shift_integrable hU a b 270)

private lemma lifts_shift_integrable {U : Set ℝ} (hU : MeasurableSet U)
    (a b d : ℝ) :
    IntervalIntegrable (fun x => lifts U (x + d)) volume a b := by
  have h := (((flag_shift_integrable hU a b d).add
    (flag_shift_integrable hU a b (d + 90))).add
    (flag_shift_integrable hU a b (d + 180))).add
    (flag_shift_integrable hU a b (d + 270))
  simpa only [lifts, add_assoc] using h

private lemma integral_lifts {U : Set ℝ} (hU : MeasurableSet U) :
    (∫ x in (0 : ℝ)..90, lifts U x) = circleMeasureDeg U := by
  have h₀ := flag_integrable hU 0 90
  have h₁ := flag_shift_integrable hU 0 90 90
  have h₂ := flag_shift_integrable hU 0 90 180
  have h₃ := flag_shift_integrable hU 0 90 270
  unfold lifts
  rw [intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂,
    intervalIntegral.integral_add h₀ h₁,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right]
  norm_num only [zero_add, show (90 : ℝ) + 90 = 180 by norm_num,
    show (90 : ℝ) + 180 = 270 by norm_num,
    show (90 : ℝ) + 270 = 360 by norm_num]
  change arcMass U 0 90 + arcMass U 90 180 + arcMass U 180 270 +
    arcMass U 270 360 = circleMeasureDeg U
  rw [arcMass_add hU, arcMass_add hU, arcMass_add hU,
    arcMass_eq hU (by norm_num : (0 : ℝ) ≤ 360)]
  rfl

private lemma integral_halves {f : ℝ → ℝ}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) :
    (∫ x in (0 : ℝ)..45, f x) + (∫ x in (0 : ℝ)..45, f (x + 45)) =
      ∫ x in (0 : ℝ)..90, f x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add,
    show (45 : ℝ) + 45 = 90 by norm_num,
    intervalIntegral.integral_add_adjacent_intervals (hf 0 45) (hf 45 90)]

private lemma periodic_separation_measure {A : Set ℝ} {φ : ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 45)
    (hc : IsClosed A) (hp : ∀ x : ℝ, x + 90 ∈ A ↔ x ∈ A)
    (hsep : ∀ x ∈ A, ∀ t : ℝ, φ ≤ t → t ≤ 90 - φ → x + t ∉ A) :
    (volume (A ∩ Set.Ico (0 : ℝ) 90)).toReal < φ := by
  rcases A.eq_empty_or_nonempty with hA | ⟨a, ha⟩
  · subst A
    simpa using hφ
  have hm := hc.measurableSet
  have hmax : (A ∩ Set.Icc a (a + φ)).Nonempty :=
    ⟨a, ha, le_rfl, by linarith⟩
  have hcomp : IsCompact (A ∩ Set.Icc a (a + φ)) :=
    isCompact_Icc.inter_left hc
  obtain ⟨m, hmA, hmax'⟩ :=
    hcomp.exists_isMaxOn hmax continuous_id.continuousOn
  have ham : a ≤ m := hmA.2.1
  have hma : m < a + φ := by
    refine lt_of_le_of_ne hmA.2.2 ?_
    intro he
    have hn := hsep a ha φ le_rfl (by linarith)
    exact hn (he ▸ hmA.1)
  have hnm : m + -φ ∉ A := by
    intro h
    have hn := hsep (m + -φ) h φ le_rfl (by linarith)
    rw [show m + -φ + φ = m by ring] at hn
    exact hn hmA.1
  let B := {x : ℝ | x + -φ ∈ A}
  have hB : IsClosed B := hc.preimage (continuous_id.add continuous_const)
  have hnB : (B ∩ Set.Icc m (a + φ)).Nonempty := by
    refine ⟨a + φ, ?_, hma.le, le_rfl⟩
    change a + φ + -φ ∈ A
    rwa [show a + φ + -φ = a by ring]
  have hcompB : IsCompact (B ∩ Set.Icc m (a + φ)) :=
    isCompact_Icc.inter_left hB
  obtain ⟨b, hbB, hmin⟩ :=
    hcompB.exists_isMinOn hnB continuous_id.continuousOn
  have hmb : m < b := by
    refine lt_of_le_of_ne hbB.2.1 ?_
    intro he
    apply hnm
    rw [he]
    exact hbB.1
  have hba := hbB.2.2
  obtain ⟨l, hml, hlb⟩ := exists_between hmb
  obtain ⟨r, hlr, hrb⟩ := exists_between hlb
  have hpair (x : ℝ) :
      flag A x + flag A (x + -φ) ≤ 1 := by
    by_cases hx : x ∈ A
    · have hn : x + -φ ∉ A := by
        intro h
        have ht := hsep (x + -φ) h φ le_rfl (by linarith)
        rw [show x + -φ + φ = x by ring] at ht
        exact ht hx
      simp [flag, hx, hn]
    · have hf : flag A x = 0 := if_neg hx
      rw [hf, zero_add]
      exact flag_le_one _ _
  have hzero (x : ℝ) (hx : x ∈ Set.Icc l r) :
      flag A x + flag A (x + -φ) ≤ 0 := by
    have hxA : x ∉ A := by
      intro h
      have hx' : x ≤ m :=
        hmax' (show x ∈ A ∩ Set.Icc a (a + φ) from
          ⟨h, by linarith [hx.1], by linarith [hx.2]⟩)
      linarith [hx.1]
    have hxB : x + -φ ∉ A := by
      intro h
      have hx' : b ≤ x :=
        hmin (show x ∈ B ∩ Set.Icc m (a + φ) from
          ⟨h, by linarith [hx.1], by linarith [hx.2]⟩)
      linarith [hx.2]
    simp [flag, hxA, hxB]
  have h₁ := arcMass_pair_le hm (d := -φ) (k := 1)
    (show a ≤ l by linarith) (fun x _ => hpair x)
  have h₂ := arcMass_pair_le hm (d := -φ) (k := 0) hlr.le hzero
  have h₃ := arcMass_pair_le hm (d := -φ) (k := 1)
    (show r ≤ a + φ by linarith) (fun x _ => hpair x)
  rw [show a + φ + -φ = a by ring] at h₃
  have hgap : arcMass A (a + φ) (a + -φ + 90) ≤ 0 := by
    have ht := integral_upper_const
      (show a + φ ≤ a + -φ + 90 by linarith)
      (flag_integrable hm (a + φ) (a + -φ + 90)) (k := 0)
      (by
        intro x hx
        have hn := hsep a ha (x - a)
          (by linarith [hx.1]) (by linarith [hx.2])
        rw [show a + (x - a) = x by ring] at hn
        simp [flag, hn])
    simpa only [arcMass, mul_zero] using ht
  have hper := arcMass_period hm hp (a + -φ)
  rw [arcMass_eq hm (by norm_num : (0 : ℝ) ≤ 90)] at hper
  linarith [arcMass_add hm a l r, arcMass_add hm a r (a + φ),
    arcMass_add hm (a + -φ) (l + -φ) (r + -φ),
    arcMass_add hm (a + -φ) (r + -φ) a,
    arcMass_add hm (a + -φ) a (a + φ),
    arcMass_add hm (a + -φ) (a + φ) (a + -φ + 90)]

private lemma paired_lifts_measure {U A : Set ℝ}
    (hU : IsOpenCircleSet U) (hc : IsClosed A)
    (hp : ∀ x : ℝ, x + 90 ∈ A ↔ x ∈ A)
    (h : ∀ x : ℝ,
      4 ≤ lifts U x + lifts U (x + 45) + flag A x + flag A (x + 45)) :
    180 ≤ circleMeasureDeg U + (volume (A ∩ Set.Ico (0 : ℝ) 90)).toReal := by
  have hu := hU.1.measurableSet
  have ha := hc.measurableSet
  have h₀ := lifts_integrable hu 0 45
  have h₁ := lifts_shift_integrable hu 0 45 45
  have h₂ := flag_integrable ha 0 45
  have h₃ := flag_shift_integrable ha 0 45 45
  have ht := integral_lower_const (by norm_num : (0 : ℝ) ≤ 45)
    (((h₀.add h₁).add h₂).add h₃) h
  rw [intervalIntegral.integral_add ((h₀.add h₁).add h₂) h₃,
    intervalIntegral.integral_add (h₀.add h₁) h₂,
    intervalIntegral.integral_add h₀ h₁,
    integral_halves (lifts_integrable hu), integral_lifts hu,
    add_assoc, integral_halves (flag_integrable ha)] at ht
  have he : (∫ x in (0 : ℝ)..90, flag A x) =
      (volume (A ∩ Set.Ico (0 : ℝ) 90)).toReal :=
    arcMass_eq ha (by norm_num)
  rw [he] at ht
  linarith

private lemma small_lower {φ : ℝ} {U : Set ℝ}
    (hφ : 0 < φ) (hφ' : φ ≤ 45)
    (hU : IsOpenCircleSet U) (htest : TriangleTest φ U) :
    180 - φ < circleMeasureDeg U := by
  have h := lifts_constraint hU (small_triangle_constraint hφ hφ' htest)
  have hc := few_closed hU.1
  have hp := few_period hU
  have hs : ∀ x ∈ few U, ∀ t : ℝ, φ ≤ t → t ≤ 90 - φ → x + t ∉ few U := by
    intro x hx t ht ht'
    exact few_separated h hx ht ht'
  have hm := periodic_separation_measure hφ hφ' hc hp hs
  have hm' := paired_lifts_measure hU hc hp (paired_lifts hφ' hU h)
  linarith

private def doubled (U : Set ℝ) : Set ℝ :=
  U ∪ {x | x - 90 ∈ U}

private lemma doubled_circle {U : Set ℝ} (hU : IsOpenCircleSet U) :
    IsOpenCircleSet (doubled U) := by
  refine union_circle hU ⟨?_, ?_⟩
  · exact hU.1.preimage (continuous_id.sub continuous_const)
  · intro x
    change x + 360 - 90 ∈ U ↔ x - 90 ∈ U
    rw [show x + 360 - 90 = x - 90 + 360 by ring, hU.2]

private lemma shifted_measure {U : Set ℝ} (hU : IsOpenCircleSet U) :
    circleMeasureDeg {x | x - 90 ∈ U} = circleMeasureDeg U := by
  have he : {x : ℝ | x - 90 ∈ U} = {x : ℝ | x + -90 ∈ U} := by
    ext x
    simp only [Set.mem_setOf_eq, sub_eq_add_neg]
  rw [he]
  have hm : MeasurableSet {x : ℝ | x + -90 ∈ U} :=
    hU.1.measurableSet.preimage (measurable_id.add measurable_const)
  change (volume ({x : ℝ | x + -90 ∈ U} ∩ Set.Ico (0 : ℝ) 360)).toReal =
    circleMeasureDeg U
  rw [← arcMass_eq hm (by norm_num : (0 : ℝ) ≤ 360),
    arcMass_shift, zero_add, show (360 : ℝ) + -90 = -90 + 360 by ring]
  exact arcMass_circle hU (-90)

private lemma doubled_measure {U : Set ℝ} (hU : IsOpenCircleSet U) :
    circleMeasureDeg (doubled U) ≤ 2 * circleMeasureDeg U := by
  have h := circle_union_le U {x | x - 90 ∈ U}
  rw [shifted_measure hU] at h
  unfold doubled
  linarith

private lemma tangent_triangle_constraint {φ : ℝ} {U : Set ℝ}
    (hφ : 45 < φ) (hφ' : φ ≤ 60)
    (hU : IsOpenCircleSet U) (htest : TriangleTest φ U)
    (x y z : ℝ) (hxy : y - x ≤ 180 - φ)
    (hyz : z - y ≤ 180 - φ) (hzx : x + 360 - z ≤ 180 - φ) :
    x ∈ doubled U ∨ y ∈ doubled U ∨ z ∈ doubled U := by
  have hxy90 : 90 < y - x := by linarith
  have hyz90 : 90 < z - y := by linarith
  have hzx90 : 90 < x + 360 - z := by linarith
  let N : Fin 3 → ℝ := ![x, y, z]
  have h01 : N 0 < N 1 := by simp [N]; linarith
  have h12 : N 1 < N 2 := by simp [N]; linarith
  have h20 : N 2 < N 0 + 360 := by simp [N]; linarith
  have hinc : ∀ i j : Fin 3, i < j → N i < N j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  have hgap : ∀ i : Fin 3, cycNextAngle (by omega) N i - N i ≤ 180 - φ := by
    intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
  have hT := circumPoly_isTriangle N h01 h12 h20 (by simp [N]; linarith) (by simp [N]; linarith)
    (by simp [N]; linarith)
  have hC := circumPoly_isConvexBody (by omega) N (by linarith) (by linarith) hinc h20 hgap
  have ha := circumPoly_hasMinLightAngle (by omega) N (by linarith) (by linarith) hinc h20 hgap
  obtain ⟨L, hL, hm⟩ := htest (circumPoly N) hT hC ha
  let I₀ := openArcDeg (y + 90) ((x + 270) - (y + 90))
  let I₁ := openArcDeg (z + 90) ((y + 270) - (z + 90))
  let I₂ := openArcDeg (x + 450) ((z + 270) - (x + 450))
  have hc0 : cycNextAngle (by omega) N 0 = y := by simp [cycNextAngle, N]
  have hc1 : cycNextAngle (by omega) N 1 = z := by simp [cycNextAngle, N]
  have hc2 : cycNextAngle (by omega) N 2 = x + 360 := by simp [cycNextAngle, N]
  have hn0 : N 0 = x := by simp [N]
  have hn1 : N 1 = y := by simp [N]
  have hn2 : N 2 = z := by simp [N]
  have hv₀ : ∃ v ∈ L, v ∈ I₀ := by
    obtain ⟨p, hp, hmust⟩ := circumPoly_corner_must_hit (by omega) N hinc h20 0
      (by rw [hc0, hn0]; linarith)
    obtain ⟨v, hvL, hvi⟩ := hL.2.2 p hp
    have hmem := hmust v (hL.2.1 v hvL) hvi
    rw [hc0, hn0] at hmem
    exact ⟨v, hvL, by dsimp [I₀]; convert hmem using 2; ring⟩
  have hv₁ : ∃ v ∈ L, v ∈ I₁ := by
    obtain ⟨p, hp, hmust⟩ := circumPoly_corner_must_hit (by omega) N hinc h20 1
      (by rw [hc1, hn1]; linarith)
    obtain ⟨v, hvL, hvi⟩ := hL.2.2 p hp
    have hmem := hmust v (hL.2.1 v hvL) hvi
    rw [hc1, hn1] at hmem
    exact ⟨v, hvL, by dsimp [I₁]; convert hmem using 2; ring⟩
  have hv₂ : ∃ v ∈ L, v ∈ I₂ := by
    obtain ⟨p, hp, hmust⟩ := circumPoly_corner_must_hit (by omega) N hinc h20 2
      (by rw [hc2, hn2]; linarith)
    obtain ⟨v, hvL, hvi⟩ := hL.2.2 p hp
    have hmem := hmust v (hL.2.1 v hvL) hvi
    rw [hc2, hn2] at hmem
    exact ⟨v, hvL, by dsimp [I₂]; convert hmem using 2 <;> ring⟩
  have hd01 : Disjoint I₀ I₁ := openArcDeg_disjoint_of_bounds (by linarith) (by linarith)
  have hd12 : Disjoint I₁ I₂ := by
    have hI2 : I₂ = openArcDeg (x + 450) ((z + 270) - (x + 450)) := rfl
    rw [hI2]
    exact openArcDeg_disjoint_of_bounds (by linarith) (by linarith)
  have hd02 : Disjoint I₀ I₂ := by
    have hI0 : I₀ = openArcDeg (y + 450) ((x + 630) - (y + 450)) := by
      have hsh := openArcDeg_shift (y + 90) ((x + 270) - (y + 90)) 1
      dsimp [I₀]
      rw [← hsh]
      congr 1 <;> ring
    rw [hI0]
    exact (openArcDeg_disjoint_of_bounds (a := x + 450) (b := z + 270)
      (c := y + 450) (d := x + 630) (by linarith) (by linarith)).symm
  let sA : Fin 6 → ℝ := ![x - 90, x, y - 90, y, z - 90, z]
  let A : Fin 6 → Set (Euc 2) := fun j => openArcDeg (sA j) 90
  have hpair_disj (a b : ℝ) (h1 : a + 90 ≤ b) (h2 : b + 90 ≤ a + 360) :
      Disjoint (openArcDeg a 90) (openArcDeg b 90) := by
    convert openArcDeg_disjoint_of_bounds (a := a) (b := a + 90) (c := b) (d := b + 90) h1 h2
      using 1 <;> simp
  have hdisj_arc (a b c d : ℝ) (h1 : b ≤ c) (h2 : d ≤ a + 360) :
      Disjoint (openArcDeg a (b - a)) (openArcDeg c (d - c)) :=
    openArcDeg_disjoint_of_bounds h1 h2
  have hA0 : A 0 = openArcDeg (x + 270) ((x + 360) - (x + 270)) := by
    have hsh := openArcDeg_shift (x - 90) 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have hA1 : A 1 = openArcDeg x ((x + 90) - x) := by dsimp [A, sA]; congr 1; ring
  have hA1' : A 1 = openArcDeg (x + 360) ((x + 450) - (x + 360)) := by
    have hsh := openArcDeg_shift x 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have hA2 : A 2 = openArcDeg (y + 270) ((y + 360) - (y + 270)) := by
    have hsh := openArcDeg_shift (y - 90) 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have hA3 : A 3 = openArcDeg y ((y + 90) - y) := by dsimp [A, sA]; congr 1; ring
  have hA3' : A 3 = openArcDeg (y + 360) ((y + 450) - (y + 360)) := by
    have hsh := openArcDeg_shift y 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have hA4 : A 4 = openArcDeg (z + 270) ((z + 360) - (z + 270)) := by
    have hsh := openArcDeg_shift (z - 90) 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have hA5 : A 5 = openArcDeg z ((z + 90) - z) := by dsimp [A, sA]; congr 1; ring
  have hA5' : A 5 = openArcDeg (z + 360) ((z + 450) - (z + 360)) := by
    have hsh := openArcDeg_shift z 90 1
    dsimp [A, sA]; rw [← hsh]; congr 1 <;> ring
  have h1 : ∀ v ∈ I₀, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hnot : ∀ j ∈ ({0, 1, 2, 3} : Finset (Fin 6)), v ∉ A j := by
      intro j hj hmem
      have hdis : Disjoint I₀ (A j) := by
        fin_cases j
        · change Disjoint I₀ (A 0); rw [hA0]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₀ (A 1); rw [hA1']; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₀ (A 2); rw [hA2]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₀ (A 3); rw [hA3]; exact (hdisj_arc _ _ _ _ (by linarith) (by linarith)).symm
        all_goals simp at hj
      exact Set.disjoint_left.mp hdis hv hmem
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆
        (({4, 5} : Finset (Fin 6)).filter fun j => v ∈ A j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      fin_cases j
      · exact absurd hj.2 (hnot 0 (by decide))
      · exact absurd hj.2 (hnot 1 (by decide))
      · exact absurd hj.2 (hnot 2 (by decide))
      · exact absurd hj.2 (hnot 3 (by decide))
      · decide
      · decide
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp at ha hb hab ⊢
    · exact hpair_disj (z - 90) z (by linarith) (by linarith)
    · exact (hpair_disj (z - 90) z (by linarith) (by linarith)).symm
  have h2 : ∀ v ∈ I₁, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hnot : ∀ j ∈ ({2, 3, 4, 5} : Finset (Fin 6)), v ∉ A j := by
      intro j hj hmem
      have hdis : Disjoint I₁ (A j) := by
        fin_cases j
        all_goals try simp at hj
        · change Disjoint I₁ (A 2); rw [hA2]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₁ (A 3); rw [hA3']; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₁ (A 4); rw [hA4]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint I₁ (A 5); rw [hA5]; exact (hdisj_arc _ _ _ _ (by linarith) (by linarith)).symm
      exact Set.disjoint_left.mp hdis hv hmem
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆
        (({0, 1} : Finset (Fin 6)).filter fun j => v ∈ A j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      fin_cases j
      · decide
      · decide
      · exact absurd hj.2 (hnot 2 (by decide))
      · exact absurd hj.2 (hnot 3 (by decide))
      · exact absurd hj.2 (hnot 4 (by decide))
      · exact absurd hj.2 (hnot 5 (by decide))
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp at ha hb hab ⊢
    · exact hpair_disj (x - 90) x (by linarith) (by linarith)
    · exact (hpair_disj (x - 90) x (by linarith) (by linarith)).symm
  have h3 : ∀ v ∈ I₂, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hI2 : I₂ = openArcDeg (x + 90) ((z - 90) - (x + 90)) := by
      have hsh := openArcDeg_shift (x + 90) ((z - 90) - (x + 90)) 1
      dsimp [I₂]; rw [← hsh]; congr 1 <;> ring
    have hv' : v ∈ openArcDeg (x + 90) ((z - 90) - (x + 90)) := hI2 ▸ hv
    have hnot : ∀ j ∈ ({0, 1, 4, 5} : Finset (Fin 6)), v ∉ A j := by
      intro j hj hmem
      have hdis : Disjoint (openArcDeg (x + 90) ((z - 90) - (x + 90))) (A j) := by
        fin_cases j
        · change Disjoint _ (A 0); rw [hA0]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint _ (A 1); rw [hA1]; exact (hdisj_arc _ _ _ _ (by linarith) (by linarith)).symm
        · simp at hj
        · simp at hj
        · have hA4' : A 4 = openArcDeg (z - 90) (z - (z - 90)) := by dsimp [A, sA]; congr 1; ring
          change Disjoint _ (A 4); rw [hA4']; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
        · change Disjoint _ (A 5); rw [hA5]; exact hdisj_arc _ _ _ _ (by linarith) (by linarith)
      exact Set.disjoint_left.mp hdis hv' hmem
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆
        (({2, 3} : Finset (Fin 6)).filter fun j => v ∈ A j) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨?_, hj.2⟩
      fin_cases j
      · exact absurd hj.2 (hnot 0 (by decide))
      · exact absurd hj.2 (hnot 1 (by decide))
      · decide
      · decide
      · exact absurd hj.2 (hnot 4 (by decide))
      · exact absurd hj.2 (hnot 5 (by decide))
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    fin_cases a <;> fin_cases b <;> simp at ha hb hab ⊢
    · exact hpair_disj (y - 90) y (by linarith) (by linarith)
    · exact (hpair_disj (y - 90) y (by linarith) (by linarith)).symm
  have hany : ∀ v : Euc 2, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 2 := by
    apply card_filter_fin6_le_two_of_even_odd
    · exact ⟨hpair_disj (x - 90) (y - 90) (by linarith) (by linarith),
        hpair_disj (x - 90) (z - 90) (by linarith) (by linarith),
        hpair_disj (y - 90) (z - 90) (by linarith) (by linarith)⟩
    · exact ⟨hpair_disj x y (by linarith) (by linarith),
        hpair_disj x z (by linarith) (by linarith),
        hpair_disj y z (by linarith) (by linarith)⟩
  obtain ⟨j, hj⟩ := six_tests_miss_of_three_compulsory hL.1 hd01 hd02 hd12 hv₀ hv₁ hv₂ h1 h2 h3 hany
  have hmem : sA j ∈ U := hm (sA j) hj
  fin_cases j
  · exact Or.inl (Or.inr hmem)
  · exact Or.inl (Or.inl hmem)
  · exact Or.inr (Or.inl (Or.inr hmem))
  · exact Or.inr (Or.inl (Or.inl hmem))
  · exact Or.inr (Or.inr (Or.inr hmem))
  · exact Or.inr (Or.inr (Or.inl hmem))

private lemma missing_orientation {U : Set ℝ} (hU : IsOpenCircleSet U)
    (hm : circleMeasureDeg U < 90) :
    ∃ x : ℝ, x ∉ U ∧ x + 90 ∉ U ∧ x + 180 ∉ U ∧ x + 270 ∉ U := by
  by_contra hbad
  have hlow (x : ℝ) : 1 ≤ lifts U x := by
    have hn : ¬ (x ∉ U ∧ x + 90 ∉ U ∧ x + 180 ∉ U ∧ x + 270 ∉ U) :=
      fun hx => hbad ⟨x, hx⟩
    by_cases hx : x ∈ U
    · have he : flag U x = 1 := if_pos hx
      unfold lifts
      linarith [flag_nonneg U (x + 90), flag_nonneg U (x + 180),
        flag_nonneg U (x + 270)]
    by_cases hy : x + 90 ∈ U
    · have he : flag U (x + 90) = 1 := if_pos hy
      unfold lifts
      linarith [flag_nonneg U x, flag_nonneg U (x + 180),
        flag_nonneg U (x + 270)]
    by_cases hz : x + 180 ∈ U
    · have he : flag U (x + 180) = 1 := if_pos hz
      unfold lifts
      linarith [flag_nonneg U x, flag_nonneg U (x + 90),
        flag_nonneg U (x + 270)]
    have hw : x + 270 ∈ U := by
      by_contra hw
      exact hn ⟨hx, hy, hz, hw⟩
    have he : flag U (x + 270) = 1 := if_pos hw
    unfold lifts
    linarith [flag_nonneg U x, flag_nonneg U (x + 90),
      flag_nonneg U (x + 180)]
  have ht := integral_lower_const (by norm_num : (0 : ℝ) ≤ 90)
    (lifts_integrable hU.1.measurableSet 0 90) hlow
  rw [integral_lifts hU.1.measurableSet] at ht
  linarith

private lemma doubled_missing_orientation {U : Set ℝ} (hU : IsOpenCircleSet U)
    (hm : circleMeasureDeg U < 90) :
    ∃ x : ℝ, x ∉ doubled U ∧ x + 90 ∉ doubled U ∧
      x + 180 ∉ doubled U ∧ x + 270 ∉ doubled U := by
  obtain ⟨x, h₀, h₁, h₂, h₃⟩ := missing_orientation hU hm
  have h₄ : x - 90 ∉ U := by
    intro h
    have h' := (hU.2 (x - 90)).mpr h
    rw [show x - 90 + 360 = x + 270 by ring] at h'
    exact h₃ h'
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · exact fun h => h.elim h₀ h₄
  · rintro (h | h)
    · exact h₁ h
    · change x + 90 - 90 ∈ U at h
      rw [show x + 90 - 90 = x by ring] at h
      exact h₀ h
  · rintro (h | h)
    · exact h₂ h
    · change x + 180 - 90 ∈ U at h
      rw [show x + 180 - 90 = x + 90 by ring] at h
      exact h₁ h
  · rintro (h | h)
    · exact h₃ h
    · change x + 270 - 90 ∈ U at h
      rw [show x + 270 - 90 = x + 180 by ring] at h
      exact h₂ h

private lemma circle_translate {V : Set ℝ} (hV : IsOpenCircleSet V)
    (x : ℝ) (n : ℤ) : x + (n : ℝ) * 360 ∈ V ↔ x ∈ V := by
  have hp : Function.Periodic (fun t : ℝ => t ∈ V) 360 :=
    fun t => propext (hV.2 t)
  have he := hp.zsmul n x
  rw [zsmul_eq_mul] at he
  exact Iff.of_eq he

private lemma circle_reduce (a x : ℝ) :
    ∃ n : ℤ, x + (n : ℝ) * 360 ∈ Set.Ico a (a + 360) := by
  let n : ℤ := ⌊(x - a) / 360⌋
  have hn : (n : ℝ) ≤ (x - a) / 360 := Int.floor_le _
  have hn' : (x - a) / 360 < (n : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨-n, ?_, ?_⟩ <;> push_cast <;> linarith

private lemma enlarge_triple_bound {V : Set ℝ} {r : ℝ}
    (hr : 30 ≤ r) (hr' : r < 45) (hV : IsOpenCircleSet V)
    {a : ℝ} (ha : a ∉ V)
    (hcover : ∀ x y z : ℝ, y - x ≤ 90 + r → z - y ≤ 90 + r →
      x + 360 - z ≤ 90 + r → x ∈ V ∨ y ∈ V ∨ z ∈ V) :
    ∃ q : ℝ, 90 + r < q ∧ q < 135 ∧
      ∀ x y z : ℝ, x ∉ V → y ∉ V → z ∉ V →
        y - x ≤ q → z - y ≤ q → z < x + 360 - q := by
  let S : Set (ℝ × ℝ × ℝ) :=
    (Set.Icc (0 : ℝ) 720 ×ˢ Set.Icc (0 : ℝ) 720 ×ˢ Set.Icc (0 : ℝ) 720) ∩
      {p | p.1 ∉ V ∧ p.2.1 ∉ V ∧ p.2.2 ∉ V}
  have h₁ : IsClosed {p : ℝ × ℝ × ℝ | p.1 ∉ V} :=
    hV.1.isClosed_compl.preimage continuous_fst
  have h₂ : IsClosed {p : ℝ × ℝ × ℝ | p.2.1 ∉ V} :=
    hV.1.isClosed_compl.preimage continuous_snd.fst
  have h₃ : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ∉ V} :=
    hV.1.isClosed_compl.preimage continuous_snd.snd
  have hS : IsCompact S :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (h₁.inter (h₂.inter h₃))
  obtain ⟨n, hn⟩ := circle_reduce 0 a
  let t := a + (n : ℝ) * 360
  have ht : t ∈ Set.Icc (0 : ℝ) 720 :=
    ⟨hn.1, by dsimp [t]; linarith [hn.2]⟩
  have htn : t ∉ V := fun h => ha ((circle_translate hV a n).mp h)
  have hne : S.Nonempty :=
    ⟨(t, t, t), ⟨ht, ht, ht⟩, htn, htn, htn⟩
  let g : ℝ × ℝ × ℝ → ℝ := fun p =>
    max (p.2.1 - p.1) (max (p.2.2 - p.2.1) (p.1 + 360 - p.2.2))
  have hg : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hg.continuousOn
  have hgp : 90 + r < g p := by
    by_contra! h
    obtain ⟨hxy, hyz, hzx⟩ := (show p.2.1 - p.1 ≤ 90 + r ∧
        p.2.2 - p.2.1 ≤ 90 + r ∧ p.1 + 360 - p.2.2 ≤ 90 + r by
      simpa only [g, max_le_iff] using h)
    rcases hcover p.1 p.2.1 p.2.2 hxy hyz hzx with h | h | h
    · exact hp.2.1 h
    · exact hp.2.2.1 h
    · exact hp.2.2.2 h
  obtain ⟨q, hq, hq'⟩ := exists_between
    (lt_min hgp (show 90 + r < 135 by linarith))
  have hqg := lt_of_lt_of_le hq' (min_le_left (g p) 135)
  have hq135 := lt_of_lt_of_le hq' (min_le_right (g p) 135)
  refine ⟨q, hq, hq135, ?_⟩
  intro x y z hx hy hz hxy hyz
  by_contra! hzx
  obtain ⟨j, hj⟩ := circle_reduce 0 x
  let d := (j : ℝ) * 360
  have hx₀ : 0 ≤ x + d := hj.1
  have hx₁ : x + d < 360 := by
    dsimp [d]
    linarith [hj.2]
  have hmem : (x + d, y + d, z + d) ∈ S := by
    refine ⟨⟨⟨hx₀, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, ?_, ?_, ?_⟩
    · exact fun h => hx ((circle_translate hV x j).mp h)
    · exact fun h => hy ((circle_translate hV y j).mp h)
    · exact fun h => hz ((circle_translate hV z j).mp h)
  have hle : g (x + d, y + d, z + d) ≤ q := by
    simp only [g, max_le_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  exact (not_le.mpr hqg) ((hmin hmem).trans hle)

private lemma preceding_outside {V : Set ℝ} (hV : IsOpenCircleSet V)
    {a : ℝ} (h₀ : a ∉ V) (h₁ : a + 90 ∉ V)
    (h₂ : a + 180 ∉ V) (h₃ : a + 270 ∉ V) (z : ℝ) :
    ∃ y : ℝ, z - 90 ≤ y ∧ y ≤ z ∧ y ∉ V ∧
      ∀ t : ℝ, y < t → t ≤ z → t ∈ V := by
  obtain ⟨n, hn⟩ := circle_reduce a z
  have hnear : ∃ t : ℝ, t ∉ V ∧ z + (n : ℝ) * 360 - 90 ≤ t ∧
      t ≤ z + (n : ℝ) * 360 := by
    by_cases h : z + (n : ℝ) * 360 < a + 90
    · exact ⟨a, h₀, by linarith, hn.1⟩
    by_cases h' : z + (n : ℝ) * 360 < a + 180
    · exact ⟨a + 90, h₁, by linarith, by linarith⟩
    by_cases h'' : z + (n : ℝ) * 360 < a + 270
    · exact ⟨a + 180, h₂, by linarith, by linarith⟩
    exact ⟨a + 270, h₃, by linarith [hn.2], by linarith⟩
  obtain ⟨t, ht, ht₀, ht₁⟩ := hnear
  have hne : (Set.Icc (z - 90) z ∩ Vᶜ).Nonempty := by
    refine ⟨t + ((-n : ℤ) : ℝ) * 360,
      ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
    exact fun h => ht ((circle_translate hV t (-n)).mp h)
  have hc : IsCompact (Set.Icc (z - 90) z ∩ Vᶜ) :=
    isCompact_Icc.inter_right hV.1.isClosed_compl
  obtain ⟨y, hy, hmax⟩ := hc.exists_isMaxOn hne continuous_id.continuousOn
  refine ⟨y, hy.1.1, hy.1.2, hy.2, ?_⟩
  intro u hu hu'
  by_contra hn'
  have hle : u ≤ y := hmax (show u ∈ Set.Icc (z - 90) z ∩ Vᶜ from
    ⟨⟨by linarith [hy.1.1], hu'⟩, hn'⟩)
  linarith

private lemma pack_orbit_gaps {V : Set ℝ} (hV : IsOpenCircleSet V)
    (a q : ℝ) (x w : ℕ → ℝ)
    (hw : ∀ j, w j ∈ Set.Ico a (a + 360) ∧ w j ∉ V)
    (hd : ∀ j, x (j + 1) ≤ x j + q)
    (hg : ∀ j t, w (j + 1) < t →
      t < w (j + 1) + (x j + q - x (j + 1)) → t ∈ V)
    (ha : a ∉ V)
    (i n : ℕ)
    (hinj : Function.Injective (fun j : Fin n => w (i + j.val + 1))) :
    x i + (n : ℝ) * q - x (i + n) ≤ circleMeasureDeg V := by
  let D : ℕ → ℝ := fun j => x j + q - x (j + 1)
  let B : ℕ → Set ℝ := fun j => Set.Ioo (w (j + 1)) (w (j + 1) + D j)
  have hD (j : ℕ) : 0 ≤ D j := sub_nonneg.mpr (hd j)
  have hB (j : ℕ) : B j ⊆ V ∩ Set.Ico a (a + 360) := by
    intro t ht
    have htV := hg j t ht.1 ht.2
    refine ⟨htV, le_trans (hw (j + 1)).1.1 ht.1.le, ?_⟩
    by_contra! h
    have hmem := hg j (a + 360) (hw (j + 1)).1.2
      (lt_of_le_of_lt h ht.2)
    exact ha ((hV.2 a).mp hmem)
  let F : Fin n → Set ℝ := fun j => B (i + j.val)
  have hdis : Pairwise (fun j k => Disjoint (F j) (F k)) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro t hj hk
    have hne : w (i + j.val + 1) ≠ w (i + k.val + 1) :=
      fun h => hjk (hinj h)
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hw (i + k.val + 1)).2
        (hg (i + j.val) _ h (lt_trans hk.1 hj.2))
    · exact (hw (i + j.val + 1)).2
        (hg (i + k.val) _ h (lt_trans hj.1 hk.2))
  have hsub : (⋃ j : Fin n, F j) ⊆ V ∩ Set.Ico a (a + 360) := by
    intro t ht
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ht
    exact hB (i + j.val) hj
  have hsum (m : ℕ) :
      (∑ j : Fin m, D (i + j.val)) = x i + (m : ℝ) * q - x (i + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      change (∑ j : Fin m, D (i + j.val)) + D (i + m) =
        x i + ((m + 1 : ℕ) : ℝ) * q - x (i + m + 1)
      rw [ih, Nat.cast_add, Nat.cast_one]
      dsimp [D]
      ring
  have hvol (j : Fin n) : volume (F j) = ENNReal.ofReal (D (i + j.val)) := by
    unfold F B
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hle := measure_mono (μ := volume) hsub
  rw [measure_iUnion hdis (fun _ => measurableSet_Ioo), tsum_fintype] at hle
  simp_rw [hvol] at hle
  have hf : volume (V ∩ Set.Ico a (a + 360)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp [Real.volume_Ico])
      (measure_mono Set.inter_subset_right)
  have ht := ENNReal.toReal_mono hf hle
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at ht
  simp_rw [ENNReal.toReal_ofReal (hD _)] at ht
  rw [hsum] at ht
  rw [← arcMass_circle hV a,
    arcMass_eq hV.1.measurableSet (by linarith : a ≤ a + 360)]
  exact ht

private lemma forbidden_triple_measure {V : Set ℝ} {r : ℝ}
    (hr : 30 ≤ r) (hr' : r < 45)
    (hV : IsOpenCircleSet V)
    (hmiss : ∃ x : ℝ, x ∉ V ∧ x + 90 ∉ V ∧ x + 180 ∉ V ∧ x + 270 ∉ V)
    (hcover : ∀ x y z : ℝ, y - x ≤ 90 + r → z - y ≤ 90 + r →
      x + 360 - z ≤ 90 + r → x ∈ V ∨ y ∈ V ∨ z ∈ V) :
    4 * r < circleMeasureDeg V := by
  obtain ⟨a, ha, ha₁, ha₂, ha₃⟩ := hmiss
  obtain ⟨q, hq, hq', htriple⟩ := enlarge_triple_bound hr hr' hV ha hcover
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < 3 * q - 360 := by linarith
  choose F hF using preceding_outside hV ha ha₁ ha₂ ha₃
  let x : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) a (fun _ t => F (t + q))
  have hs (j : ℕ) : x j + q - 90 ≤ x (j + 1) ∧ x (j + 1) ≤ x j + q ∧
      x (j + 1) ∉ V ∧ ∀ t : ℝ, x (j + 1) < t → t ≤ x j + q → t ∈ V :=
    hF (x j + q)
  have hx (j : ℕ) : x j ∉ V := by
    cases j with
    | zero => exact ha
    | succ j => exact (hs j).2.2.1
  have hmono : StrictMono x := by
    apply strictMono_nat_of_lt_succ
    intro j
    linarith [(hs j).1]
  have hthree (j : ℕ) : x (j + 3) < x j + 360 := by
    have h := htriple (x j) (x (j + 1)) (x (j + 2))
      (hx j) (hx (j + 1)) (hx (j + 2))
      (by linarith [(hs j).2.1]) (by linarith [(hs (j + 1)).2.1])
    linarith [(hs (j + 2)).2.1]
  have hiter (i m : ℕ) : x (i + 3 * m) ≤ x i + (m : ℝ) * 360 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
      linarith [hthree (i + 3 * m)]
  have hiter' (i m : ℕ) (hm : 0 < m) :
      x (i + 3 * m) < x i + (m : ℝ) * 360 := by
    cases m with
    | zero => omega
    | succ m =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
      linarith [hiter i m, hthree (i + 3 * m)]
  choose k hk using fun j : ℕ => circle_reduce a (x j)
  let w : ℕ → ℝ := fun j => x j + (k j : ℝ) * 360
  have hw (j : ℕ) : w j ∈ Set.Ico a (a + 360) ∧ w j ∉ V :=
    ⟨hk j, fun h => hx j ((circle_translate hV (x j) (k j)).mp h)⟩
  have hg (j : ℕ) (t : ℝ) (ht : w (j + 1) < t)
      (ht' : t < w (j + 1) + (x j + q - x (j + 1))) : t ∈ V := by
    apply (circle_translate hV t (-(k (j + 1)))).mp
    apply (hs j).2.2.2
    · dsimp [w] at ht
      push_cast
      linarith
    · dsimp [w] at ht'
      push_cast
      linarith
  by_contra! hsmall
  have hall (n : ℕ) : ∀ i : ℕ,
      x i + (n : ℝ) * q - x (i + n) ≤ circleMeasureDeg V ∧
      (0 < n → w i ≠ w (i + n)) := by
    refine Nat.strong_induction_on n ?_
    intro m ih i
    have hne (s t : ℕ) (hst : s < t) (hd : t - s < m) : w s ≠ w t := by
      have h := (ih (t - s) hd s).2 (by omega)
      rwa [show s + (t - s) = t by omega] at h
    have hinj : Function.Injective (fun j : Fin m => w (i + j.val + 1)) := by
      intro j l he
      change w (i + j.val + 1) = w (i + l.val + 1) at he
      rcases lt_trichotomy j.val l.val with h | h | h
      · exact False.elim (hne (i + j.val + 1) (i + l.val + 1)
          (by omega) (by omega) he)
      · exact Fin.ext h
      · exact False.elim (hne (i + l.val + 1) (i + j.val + 1)
          (by omega) (by omega) he.symm)
    have hcost := pack_orbit_gaps hV a q x w hw (fun j => (hs j).2.1)
      hg ha i m hinj
    refine ⟨hcost, ?_⟩
    intro hm he
    let p := k i - k (i + m)
    have heq : x (i + m) = x i + (p : ℝ) * 360 := by
      dsimp [w] at he
      dsimp [p]
      push_cast
      linarith
    have hp : 0 < p := by
      have hp' : 0 < (p : ℝ) := by
        linarith [hmono (show i < i + m by omega)]
      exact_mod_cast hp'
    let b := p.toNat
    have hb : 0 < b := by dsimp [b]; omega
    have hcast : (b : ℝ) = (p : ℝ) := by
      dsimp [b]
      exact_mod_cast Int.toNat_of_nonneg hp.le
    rw [← hcast] at heq
    have hlen : 3 * b < m := by
      by_contra! h
      have hle := hmono.monotone (show i + m ≤ i + 3 * b by omega)
      linarith [hiter' i b hb]
    have hlen' : 3 * (b : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (show 3 * b + 1 ≤ m by omega)
    have hb' : 1 ≤ (b : ℝ) := by
      exact_mod_cast (show 1 ≤ b by omega)
    have hmul := mul_le_mul_of_nonneg_right hlen' hq₀.le
    have hslack := mul_nonneg (sub_nonneg.mpr hb') hq₁.le
    nlinarith only [hcost, heq, hsmall, hmul, hslack, hq]
  obtain ⟨m, hm⟩ := exists_nat_gt (circleMeasureDeg V / (3 * q - 360))
  have hbig := (div_lt_iff₀ hq₁).mp hm
  have hcost := (hall (3 * m) 0).1
  have hle := hiter 0 m
  push_cast at hcost
  nlinarith only [hbig, hcost, hle]

private lemma middle_lower {φ : ℝ} {U : Set ℝ}
    (hφ : 45 < φ) (hφ' : φ ≤ 60)
    (hU : IsOpenCircleSet U) (htest : TriangleTest φ U) :
    180 - 2 * φ < circleMeasureDeg U := by
  by_contra! hm
  have h90 : circleMeasureDeg U < 90 := by linarith
  have hmiss := doubled_missing_orientation hU h90
  have hcover : ∀ x y z : ℝ, y - x ≤ 90 + (90 - φ) →
      z - y ≤ 90 + (90 - φ) → x + 360 - z ≤ 90 + (90 - φ) →
      x ∈ doubled U ∨ y ∈ doubled U ∨ z ∈ doubled U := by
    intro x y z hxy hyz hzx
    exact tangent_triangle_constraint hφ hφ' hU htest x y z
      (by linarith) (by linarith) (by linarith)
  have hv := forbidden_triple_measure
    (show 30 ≤ 90 - φ by linarith) (show 90 - φ < 45 by linarith)
    (doubled_circle hU) hmiss hcover
  linarith [doubled_measure hU]

private lemma triangle_strict {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 60)
    {U : Set ℝ} (hU : IsOpenCircleSet U) (htest : TriangleTest φ U) :
    target φ < circleMeasureDeg U := by
  unfold target
  by_cases h : φ ≤ 45
  · rw [if_pos h]
    exact small_lower hφ h hU htest
  · rw [if_neg h, if_pos hφ']
    exact middle_lower (lt_of_not_ge h) hφ' hU htest

private lemma witness_body_90 {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) :
    ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ := by
  let N : Fin 4 → ℝ := ![0, 90, 180, 270]
  have hinc : ∀ i j : Fin 4, i < j → N i < N j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [N] at hij ⊢ <;> norm_num
  have hspan : N ⟨4 - 1, by omega⟩ < N ⟨0, by omega⟩ + 360 := by simp [N]; norm_num
  have hgap : ∀ i : Fin 4, cycNextAngle (by omega) N i - N i ≤ 180 - φ := by
    intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
  exact ⟨circumPoly N,
    circumPoly_isConvexBody (by omega) N hφ (by linarith) hinc hspan hgap,
    circumPoly_hasMinLightAngle (by omega) N hφ (by linarith) hinc hspan hgap⟩

private lemma three_arc_cover {k N : ℕ} {l : ℝ} (hN : 1 ≤ N) (hNk : N < k) (hl : 0 < l)
    (hl_gt : ∀ m : ℕ, 1 ≤ m → m < k → 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < l)
    (x : Fin N → ℝ) (hmono : StrictMono x) (hmem : ∀ i : Fin N, 0 ≤ x i ∧ x i < 90) :
    ∃ s₀ s₁ s₂ : ℝ, ∀ i : Fin N,
      (∃ q : ℤ, s₀ + (q : ℝ) * 90 ≤ x i ∧ x i ≤ s₀ + l + (q : ℝ) * 90) ∨
      (∃ q : ℤ, s₁ + (q : ℝ) * 90 ≤ x i ∧ x i ≤ s₁ + l + (q : ℝ) * 90) ∨
      (∃ q : ℤ, s₂ + (q : ℝ) * 90 ≤ x i ∧ x i ≤ s₂ + l + (q : ℝ) * 90) := by
  have hN0 : 0 < N := by omega
  let xc : ℕ → ℝ := fun t => x ⟨t % N, Nat.mod_lt t hN0⟩ + 90 * ((t / N : ℕ) : ℝ)
  have hxc_per : ∀ t : ℕ, xc (t + N) = xc t + 90 := by
    intro t; dsimp [xc]
    have h1 : (t + N) % N = t % N := Nat.add_mod_right t N
    have h2 : (t + N) / N = t / N + 1 := Nat.add_div_right t hN0
    simp only [h1, h2, Nat.cast_add, Nat.cast_one]; ring
  have hxc_per_mul : ∀ t p : ℕ, xc (t + p * N) = xc t + 90 * (p : ℝ) := by
    intro t p; induction p with
    | zero => simp
    | succ p ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hxc_per, ih, Nat.cast_succ]; ring
  have hxc_mono : StrictMono xc := by
    apply strictMono_nat_of_lt_succ
    intro t; dsimp [xc]
    by_cases h : t % N + 1 < N
    · have h1 : (t + 1) % N = t % N + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < N by omega), Nat.mod_eq_of_lt h]
      have h2 : (t + 1) / N = t / N := by
        have hdiv1 := Nat.div_add_mod t N
        have hdiv2 := Nat.div_add_mod (t + 1) N
        rw [h1] at hdiv2
        have hmul : N * ((t + 1) / N) = N * (t / N) := by omega
        exact Nat.eq_of_mul_eq_mul_left hN0 hmul
      simp only [h1, h2]
      have hlt : x ⟨t % N, Nat.mod_lt t hN0⟩ < x ⟨t % N + 1, h⟩ :=
        hmono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      linarith
    · have hm : t % N = N - 1 := by have := Nat.mod_lt t hN0; omega
      have hsucc : t + 1 = N * (t / N + 1) := by
        have hdiv := Nat.div_add_mod t N
        rw [Nat.mul_succ]; omega
      have h1 : (t + 1) % N = 0 := by rw [hsucc, Nat.mul_mod_right]
      have h2 : (t + 1) / N = t / N + 1 := by rw [hsucc, Nat.mul_div_cancel_left _ hN0]
      simp only [h1, h2, Nat.cast_add, Nat.cast_one]
      linarith [(hmem ⟨0, hN0⟩).1, (hmem ⟨t % N, Nat.mod_lt t hN0⟩).2]
  have hexF' : ∀ i : ℕ, ∃ t : ℕ, i < t ∧ xc i + l < xc t := fun i => by
    obtain ⟨q, hq⟩ := exists_nat_gt (l / 90)
    have hq1 : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_trans (by positivity) hq
      exact_mod_cast this
    have hq90 : l < 90 * (q : ℝ) := by linarith [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 90)).mp hq]
    exact ⟨i + q * N, by nlinarith, by rw [hxc_per_mul]; linarith⟩
  let F : ℕ → ℕ := fun i => Nat.find (hexF' i)
  have hF_spec : ∀ i : ℕ, i < F i ∧ xc i + l < xc (F i) := fun i => Nat.find_spec (hexF' i)
  have hF_min : ∀ i t : ℕ, i ≤ t → t < F i → xc t ≤ xc i + l := by
    intro i t hit htf
    rcases hit.eq_or_lt with rfl | hlt
    · linarith
    · by_contra! hgt
      exact (Nat.find_min (hexF' i) htf) ⟨hlt, hgt⟩
  have hF_mono : Monotone F := by
    intro i j hij
    apply Nat.find_min' (hexF' i)
    refine ⟨lt_of_le_of_lt hij (hF_spec j).1, ?_⟩
    have := hxc_mono.monotone hij
    linarith [(hF_spec j).2]
  have hF_per : ∀ i : ℕ, F (i + N) = F i + N := by
    intro i
    apply le_antisymm
    · apply Nat.find_min' (hexF' (i + N))
      refine ⟨by have := (hF_spec i).1; omega, ?_⟩
      rw [hxc_per, hxc_per]; linarith [(hF_spec i).2]
    · have hgt : N ≤ F (i + N) := by have := (hF_spec (i + N)).1; omega
      have hle : F i ≤ F (i + N) - N := by
        apply Nat.find_min' (hexF' i)
        have hspec := hF_spec (i + N)
        refine ⟨by omega, ?_⟩
        have heq : (F (i + N) - N) + N = F (i + N) := Nat.sub_add_cancel hgt
        have h1 := hxc_per (F (i + N) - N)
        rw [heq] at h1
        rw [hxc_per] at hspec
        linarith
      omega
  have hF_per_mul : ∀ i p : ℕ, F (i + p * N) = F i + p * N := by
    intro i p; induction p with
    | zero => simp
    | succ p ih => rw [Nat.succ_mul, ← Nat.add_assoc, hF_per, ih, Nat.add_assoc]
  by_cases hwin : ∃ i : ℕ, i + N ≤ F (F (F i))
  · obtain ⟨i, hi⟩ := hwin
    refine ⟨xc i, xc (F i), xc (F (F i)), fun j => ?_⟩
    let t : ℕ := if j.val < i % N then (i / N + 1) * N + j.val else (i / N) * N + j.val
    have ht_lo : i ≤ t := by
      have hdiv := Nat.div_add_mod i N
      have hmul : (i / N) * N = N * (i / N) := Nat.mul_comm _ _
      dsimp [t]; split_ifs with h
      · rw [Nat.succ_mul, hmul]; have := Nat.mod_lt i hN0; omega
      · rw [hmul]; omega
    have ht_hi : t < i + N := by
      have hdiv := Nat.div_add_mod i N
      have hmul : (i / N) * N = N * (i / N) := Nat.mul_comm _ _
      have hjlt := j.isLt
      dsimp [t]; split_ifs with h
      · rw [Nat.succ_mul, hmul]; omega
      · rw [hmul]; omega
    have ht_mod : t % N = j.val := by
      dsimp [t]; split_ifs with h <;>
        (rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt])
    have ht_xc : xc t = x j + 90 * ((t / N : ℕ) : ℝ) := by
      dsimp [xc]; congr 2; exact Fin.ext ht_mod
    by_cases h1 : t < F i
    · left
      refine ⟨-(((t / N : ℕ) : ℤ)), ?_, ?_⟩
      · have := hxc_mono.monotone ht_lo; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
      · have := hF_min i t ht_lo h1; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
    by_cases h2 : t < F (F i)
    · right; left
      have hge : F i ≤ t := not_lt.mp h1
      refine ⟨-(((t / N : ℕ) : ℤ)), ?_, ?_⟩
      · have := hxc_mono.monotone hge; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
      · have := hF_min (F i) t hge h2; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
    · right; right
      have hge : F (F i) ≤ t := not_lt.mp h2
      have hlt3 : t < F (F (F i)) := lt_of_lt_of_le ht_hi hi
      refine ⟨-(((t / N : ℕ) : ℤ)), ?_, ?_⟩
      · have := hxc_mono.monotone hge; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
      · have := hF_min (F (F i)) t hge hlt3; rw [ht_xc] at this; rw [Int.cast_neg, Int.cast_natCast]; linarith
  · exfalso
    push Not at hwin
    have hF3 : ∀ i : ℕ, F (F (F i)) ≤ i + (N - 1) := fun i => by have := hwin i; omega
    let g : Fin N → Fin N := fun u => ⟨F u.val % N, Nat.mod_lt _ hN0⟩
    have hF_mod : ∀ n i : ℕ, (F^[n] i) % N = (g^[n] ⟨i % N, Nat.mod_lt i hN0⟩).val := by
      intro n; induction n with
      | zero => intro i; simp
      | succ n ih =>
        intro i
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have hstep : ∀ u : ℕ, F u % N = F (u % N) % N := by
          intro u
          have hdiv := (Nat.div_add_mod u N).symm
          conv_lhs => rw [hdiv, add_comm, mul_comm, hF_per_mul, Nat.add_mul_mod_self_right]
        rw [hstep, ih i]
    have hpig : ∃ a b : Fin (N + 1), a ≠ b ∧
        g^[a.val] ⟨0, hN0⟩ = g^[b.val] ⟨0, hN0⟩ := by
      apply Fintype.exists_ne_map_eq_of_card_lt (f := fun a : Fin (N + 1) => g^[a.val] ⟨0, hN0⟩)
      simp
    obtain ⟨a, b, hab, heq_ab⟩ := hpig
    wlog hlt_ab : a < b generalizing a b
    · exact this b a hab.symm heq_ab.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hab.symm)
    let m : ℕ := b.val - a.val
    have hm1 : 1 ≤ m := by dsimp [m]; have : a.val < b.val := hlt_ab; omega
    have hmk : m < k := by dsimp [m]; have := b.isLt; omega
    let i₀ : ℕ := (g^[a.val] ⟨0, hN0⟩).val
    have hi₀_lt : i₀ < N := (g^[a.val] ⟨0, hN0⟩).isLt
    have hper_m : (F^[m] i₀) % N = i₀ := by
      rw [hF_mod m i₀]
      have h1 : (⟨i₀ % N, Nat.mod_lt i₀ hN0⟩ : Fin N) = g^[a.val] ⟨0, hN0⟩ :=
        Fin.ext (by dsimp [i₀]; exact Nat.mod_eq_of_lt hi₀_lt)
      rw [h1, ← Function.iterate_add_apply, show m + a.val = b.val by dsimp [m]; omega, ← heq_ab]
    have hF_iter_gt : ∀ n i : ℕ, 1 ≤ n → i < F^[n] i := by
      intro n; induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro i _
        rw [Function.iterate_succ_apply']
        by_cases hn0 : n = 0
        · subst hn0; simpa using (hF_spec i).1
        · exact lt_trans (ih i (by omega)) (hF_spec _).1
    have hFm_gt : i₀ < F^[m] i₀ := hF_iter_gt m i₀ hm1
    have hdiv_m : N ∣ (F^[m] i₀ - i₀) := by
      have h1 := Nat.div_add_mod (F^[m] i₀) N
      rw [hper_m] at h1
      exact ⟨F^[m] i₀ / N, by omega⟩
    obtain ⟨p, hp_eq⟩ := hdiv_m
    have hFm_eq : F^[m] i₀ = i₀ + p * N := by rw [Nat.mul_comm p N]; omega
    have hp1 : 1 ≤ p := by nlinarith
    have hFm_per : ∀ n i q : ℕ, F^[n] (i + q * N) = F^[n] i + q * N := by
      intro n; induction n with
      | zero => intro i q; simp
      | succ n ih =>
        intro i q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hF_per_mul]
    have hF3m_eq : F^[3 * m] i₀ = i₀ + 3 * p * N := by
      have h1 : F^[m + m] i₀ = i₀ + 2 * p * N := by
        rw [Function.iterate_add_apply, hFm_eq, hFm_per, hFm_eq]; ring
      have h2 : F^[m + (m + m)] i₀ = i₀ + 3 * p * N := by
        rw [Function.iterate_add_apply, h1, hFm_per, hFm_eq]; ring
      rwa [show m + (m + m) = 3 * m by omega] at h2
    have hF3_iter : ∀ n i : ℕ, F^[3 * n] i ≤ i + n * (N - 1) := by
      intro n; induction n with
      | zero => intro i; simp
      | succ n ih =>
        intro i
        rw [show 3 * (n + 1) = 3 + 3 * n by omega, Function.iterate_add_apply]
        have hstep : F^[3] (F^[3 * n] i) ≤ F^[3 * n] i + (N - 1) := hF3 _
        have hle := ih i
        linarith
    have h3p_lt_m : 3 * p < m := by
      have h1 := hF3_iter m i₀
      rw [hF3m_eq] at h1
      have h2 : 3 * p * N ≤ m * (N - 1) := by omega
      have h3 : m * (N - 1) < m * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      nlinarith
    have hp_le : p ≤ (m - 1) / 3 := by omega
    have hxc_step : ∀ n i : ℕ, 1 ≤ n → xc i + (n : ℝ) * l < xc (F^[n] i) := by
      intro n; induction n with
      | zero => intro _ h; omega
      | succ n ih =>
        intro i _
        rw [Function.iterate_succ_apply']
        by_cases hn0 : n = 0
        · subst hn0; simpa using (hF_spec i).2
        · have h1 := ih i (by omega)
          have h2 := (hF_spec (F^[n] i)).2
          push_cast; linarith
    have hml_lt : (m : ℝ) * l < 90 * (p : ℝ) := by
      have h1 := hxc_step m i₀ hm1
      rw [hFm_eq, hxc_per_mul] at h1
      linarith
    have hcontra := hl_gt m hm1 hmk
    have hm_pos : 0 < (m : ℝ) := by positivity
    have h1 := (div_lt_iff₀ hm_pos).mp hcontra
    have hp_r : (p : ℝ) ≤ (((m - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast hp_le
    nlinarith

private lemma push_three_arcs {v₀ v₁ v₂ l₁ : ℝ}
    (hv01 : v₀ ≤ v₁) (hv12 : v₁ ≤ v₂) (hv20 : v₂ < v₀ + 90)
    (hl1 : 0 < l₁) (h3l : 3 * l₁ < 90) :
    let t₀ := max v₀ (max (v₂ - 90 + l₁) (v₁ - 90 + 2 * l₁))
    let t₁ := max v₁ (max (v₀ + l₁) (v₂ - 90 + 2 * l₁))
    let t₂ := max v₂ (max (v₁ + l₁) (v₀ + 2 * l₁))
    t₀ + l₁ ≤ t₁ ∧ t₁ + l₁ ≤ t₂ ∧ t₂ + l₁ ≤ t₀ + 90 ∧
    ∀ x : ℝ,
      ((∃ q : ℤ, v₀ + (q : ℝ) * 90 ≤ x ∧ x ≤ v₀ + l₁ + (q : ℝ) * 90) ∨
       (∃ q : ℤ, v₁ + (q : ℝ) * 90 ≤ x ∧ x ≤ v₁ + l₁ + (q : ℝ) * 90) ∨
       (∃ q : ℤ, v₂ + (q : ℝ) * 90 ≤ x ∧ x ≤ v₂ + l₁ + (q : ℝ) * 90)) →
      (∃ q : ℤ, t₀ + (q : ℝ) * 90 ≤ x ∧ x ≤ t₀ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₁ + (q : ℝ) * 90 ≤ x ∧ x ≤ t₁ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₂ + (q : ℝ) * 90 ≤ x ∧ x ≤ t₂ + l₁ + (q : ℝ) * 90) := by
  intro t₀ t₁ t₂
  have h01 : t₀ + l₁ ≤ t₁ := by
    dsimp [t₀, t₁]
    rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (le_trans (by linarith : v₂ - 90 + l₁ + l₁ ≤ v₂ - 90 + 2 * l₁)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
        (le_trans (by linarith : v₁ - 90 + 2 * l₁ + l₁ ≤ v₁) (le_max_left _ _)))
  have h12 : t₁ + l₁ ≤ t₂ := by
    dsimp [t₁, t₂]
    rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (max_le (le_trans (by linarith : v₀ + l₁ + l₁ ≤ v₀ + 2 * l₁)
        (le_trans (le_max_right _ _) (le_max_right _ _)))
        (le_trans (by linarith : v₂ - 90 + 2 * l₁ + l₁ ≤ v₂) (le_max_left _ _)))
  have h20 : t₂ + l₁ ≤ t₀ + 90 := by
    dsimp [t₂, t₀]
    rw [← max_add_add_right, ← max_add_add_right]
    refine max_le (le_trans (by linarith : v₂ + l₁ ≤ (v₂ - 90 + l₁) + 90)
        (add_le_add (le_trans (le_max_left _ _) (le_max_right _ _)) le_rfl))
      (max_le (le_trans (by linarith : v₁ + l₁ + l₁ ≤ (v₁ - 90 + 2 * l₁) + 90)
        (add_le_add (le_trans (le_max_right _ _) (le_max_right _ _)) le_rfl))
        (le_trans (by linarith : v₀ + 2 * l₁ + l₁ ≤ v₀ + 90)
          (add_le_add (le_max_left _ _) le_rfl)))
  refine ⟨h01, h12, h20, ?_⟩
  intro x hx
  -- Let's prove each of the 3 branches directly with `hv01, hv12, hv20`!
  rcases hx with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
  · let y := x - (q : ℝ) * 90
    have hy1 : v₀ ≤ y := by dsimp [y]; linarith
    have hy2 : y ≤ v₀ + l₁ := by dsimp [y]; linarith
    have hvt0 : v₀ ≤ t₀ := le_max_left _ _
    by_cases hc : t₀ ≤ y
    · exact Or.inl ⟨q, by dsimp [y] at hc; linarith, by dsimp [y] at hy2; linarith⟩
    push Not at hc
    rcases max_choice v₀ (max (v₂ - 90 + l₁) (v₁ - 90 + 2 * l₁)) with h | h
    · exfalso; have : t₀ = v₀ := h; linarith
    · rcases max_choice (v₂ - 90 + l₁) (v₁ - 90 + 2 * l₁) with h' | h'
      · have ht0 : t₀ = v₂ - 90 + l₁ := h.trans h'
        have ht2 : t₂ = v₂ := le_antisymm (by linarith) (le_max_left _ _)
        exact Or.inr (Or.inr ⟨q - 1, by dsimp [y] at hy1; push_cast; linarith,
          by dsimp [y] at hc; push_cast; linarith⟩)
      · have ht0 : t₀ = v₁ - 90 + 2 * l₁ := h.trans h'
        have ht2 : t₂ = v₁ + l₁ :=
          le_antisymm (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        have ht1 : t₁ = v₁ := le_antisymm (by linarith) (le_max_left _ _)
        by_cases h2' : t₂ - 90 ≤ y
        · exact Or.inr (Or.inr ⟨q - 1, by dsimp [y] at h2'; push_cast; linarith,
            by dsimp [y] at hc; push_cast; linarith⟩)
        · exact Or.inr (Or.inl ⟨q - 1, by dsimp [y] at hy1; push_cast; linarith,
            by dsimp [y] at h2'; push_cast; linarith⟩)
  · let y := x - (q : ℝ) * 90
    have hy1 : v₁ ≤ y := by dsimp [y]; linarith
    have hy2 : y ≤ v₁ + l₁ := by dsimp [y]; linarith
    have hvt1 : v₁ ≤ t₁ := le_max_left _ _
    by_cases hc : t₁ ≤ y
    · exact Or.inr (Or.inl ⟨q, by dsimp [y] at hc; linarith, by dsimp [y] at hy2; linarith⟩)
    push Not at hc
    rcases max_choice v₁ (max (v₀ + l₁) (v₂ - 90 + 2 * l₁)) with h | h
    · exfalso; have : t₁ = v₁ := h; linarith
    · rcases max_choice (v₀ + l₁) (v₂ - 90 + 2 * l₁) with h' | h'
      · have ht1 : t₁ = v₀ + l₁ := h.trans h'
        have ht0 : t₀ = v₀ := le_antisymm (by linarith) (le_max_left _ _)
        exact Or.inl ⟨q, by dsimp [y] at hy1; linarith, by dsimp [y] at hc; linarith⟩
      · have ht1 : t₁ = v₂ - 90 + 2 * l₁ := h.trans h'
        have ht0 : t₀ = v₂ - 90 + l₁ :=
          le_antisymm (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        have ht2 : t₂ = v₂ := le_antisymm (by linarith) (le_max_left _ _)
        by_cases h2' : t₀ ≤ y
        · exact Or.inl ⟨q, by dsimp [y] at h2'; linarith, by dsimp [y] at hc; linarith⟩
        · exact Or.inr (Or.inr ⟨q - 1, by dsimp [y] at hy1; push_cast; linarith,
            by dsimp [y] at h2'; push_cast; linarith⟩)
  · let y := x - (q : ℝ) * 90
    have hy1 : v₂ ≤ y := by dsimp [y]; linarith
    have hy2 : y ≤ v₂ + l₁ := by dsimp [y]; linarith
    have hvt2 : v₂ ≤ t₂ := le_max_left _ _
    by_cases hc : t₂ ≤ y
    · exact Or.inr (Or.inr ⟨q, by dsimp [y] at hc; linarith, by dsimp [y] at hy2; linarith⟩)
    push Not at hc
    rcases max_choice v₂ (max (v₁ + l₁) (v₀ + 2 * l₁)) with h | h
    · exfalso; have : t₂ = v₂ := h; linarith
    · rcases max_choice (v₁ + l₁) (v₀ + 2 * l₁) with h' | h'
      · have ht2 : t₂ = v₁ + l₁ := h.trans h'
        have ht1 : t₁ = v₁ := le_antisymm (by linarith) (le_max_left _ _)
        exact Or.inr (Or.inl ⟨q, by dsimp [y] at hy1; linarith, by dsimp [y] at hc; linarith⟩)
      · have ht2 : t₂ = v₀ + 2 * l₁ := h.trans h'
        have ht1 : t₁ = v₀ + l₁ :=
          le_antisymm (by linarith) (le_trans (le_max_left _ _) (le_max_right _ _))
        have ht0 : t₀ = v₀ := le_antisymm (by linarith) (le_max_left _ _)
        by_cases h2' : t₁ ≤ y
        · exact Or.inr (Or.inl ⟨q, by dsimp [y] at h2'; linarith, by dsimp [y] at hc; linarith⟩)
        · exact Or.inl ⟨q, by dsimp [y] at hy1; linarith, by dsimp [y] at h2'; linarith⟩

private lemma sort3_reals (a b c : ℝ) :
    ∃ u₀ u₁ u₂ : ℝ, u₀ ≤ u₁ ∧ u₁ ≤ u₂ ∧
      min a (min b c) = u₀ ∧ max a (max b c) = u₂ ∧
      (∀ x : ℝ, (x = a ∨ x = b ∨ x = c) → (x = u₀ ∨ x = u₁ ∨ x = u₂)) := by
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact ⟨a, b, c, hab, hbc, by rw [min_eq_left hbc, min_eq_left hab],
        by rw [max_eq_right hbc, max_eq_right (le_trans hab hbc)], fun x h => h⟩
    · rcases le_total a c with hac | hca
      · exact ⟨a, c, b, hac, hcb, by rw [min_eq_right hcb, min_eq_left hac],
          by rw [max_eq_left hcb, max_eq_right hab],
          fun x h => by rcases h with rfl | rfl | rfl <;> simp⟩
      · exact ⟨c, a, b, hca, hab, by rw [min_eq_right hcb, min_eq_right hca],
          by rw [max_eq_left hcb, max_eq_right hab],
          fun x h => by rcases h with rfl | rfl | rfl <;> simp⟩
  · rcases le_total a c with hac | hca
    · exact ⟨b, a, c, hba, hac, by rw [min_eq_left (le_trans hba hac), min_eq_right hba],
        by rw [max_eq_right (le_trans hba hac), max_eq_right hac],
        fun x h => by rcases h with rfl | rfl | rfl <;> simp⟩
    · rcases le_total b c with hbc | hcb
      · exact ⟨b, c, a, hbc, hca, by rw [min_eq_left hbc, min_eq_right hba],
          by rw [max_eq_right hbc, max_eq_left hca],
          fun x h => by rcases h with rfl | rfl | rfl <;> simp⟩
      · exact ⟨c, b, a, hcb, hba, by rw [min_eq_right hcb, min_eq_right hca],
          by rw [max_eq_left hcb, max_eq_left hba],
          fun x h => by rcases h with rfl | rfl | rfl <;> simp⟩

private lemma hexagon_blocks_near_cross {φ l₁ ε₀ a₀ a₁ a₂ : ℝ}
    (hφ : 60 < φ) (hφ' : φ < 90) (hl1 : 0 < l₁) (hl1r : l₁ < 90 - φ) (hε₀ : 0 < ε₀)
    (ha01 : l₁ < a₁ - a₀) (ha12 : l₁ < a₂ - a₁) (ha20 : l₁ < a₀ + 90 - a₂) :
    ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ ∧
      ∀ (L : Finset (Euc 2)) (θ : ℝ), IsFourUnitIllum C L →
        ((∃ q : ℤ, a₀ + ε₀ < θ - (q : ℝ) * 90 ∧ θ - (q : ℝ) * 90 < a₀ + l₁ - ε₀) ∨
         (∃ q : ℤ, a₁ + ε₀ < θ - (q : ℝ) * 90 ∧ θ - (q : ℝ) * 90 < a₁ + l₁ - ε₀) ∨
         (∃ q : ℤ, a₂ + ε₀ < θ - (q : ℝ) * 90 ∧ θ - (q : ℝ) * 90 < a₂ + l₁ - ε₀)) →
        ¬ ∀ u ∈ L, ∃ (n : ℤ) (ψ : ℝ), u = unitVecDeg ψ ∧ |ψ - (θ + (n : ℝ) * 90)| < ε₀ := by
  let N6 : Fin 6 → ℝ := ![a₀, a₀ + 90 + l₁, a₁ + 90, a₁ + 180 + l₁, a₂ + 180, a₂ + 270 + l₁]
  have hinc6 : ∀ i j : Fin 6, i < j → N6 i < N6 j := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [N6] at hij ⊢ <;> linarith
  have hspan6 : N6 ⟨6 - 1, by omega⟩ < N6 ⟨0, by omega⟩ + 360 := by simp [N6]; linarith
  have hgap6 : ∀ i : Fin 6, cycNextAngle (by omega) N6 i - N6 i ≤ 180 - φ := by
    intro i; fin_cases i <;> simp [cycNextAngle, N6] <;> linarith
  refine ⟨circumPoly N6,
    circumPoly_isConvexBody (by omega) N6 (by linarith) (by linarith) hinc6 hspan6 hgap6,
    circumPoly_hasMinLightAngle (by omega) N6 (by linarith) (by linarith) hinc6 hspan6 hgap6, ?_⟩
  intro L θ hL hθ_in hnear
  have hbad_corner : ∀ (am : ℝ) (cidx : Fin 6),
      N6 cidx = am + (cidx.val / 2 : ℕ) * 90 →
      cycNextAngle (by omega) N6 cidx = am + (cidx.val / 2 : ℕ) * 90 + 90 + l₁ →
      (∃ q : ℤ, am + ε₀ < θ - (q : ℝ) * 90 ∧ θ - (q : ℝ) * 90 < am + l₁ - ε₀) → False := by
    intro am cidx hN_eq hc_eq ⟨q, hq1, hq2⟩
    obtain ⟨z, hz, hmust⟩ := circumPoly_corner_must_hit (by omega) N6 hinc6 hspan6 cidx
      (by rw [hN_eq, hc_eq]; linarith)
    obtain ⟨u, huL, hui⟩ := hL.2.2 z hz
    have hmem := hmust u (hL.2.1 u huL) hui
    rw [hN_eq, hc_eq] at hmem
    obtain ⟨γ, ⟨hγ1, hγ2⟩, hu_γ⟩ := hmem
    obtain ⟨n, ψ, hu_ψ, hclose⟩ := hnear u huL
    rw [abs_lt] at hclose
    have hunit_eq : unitVecDeg γ = unitVecDeg ψ := hu_γ.symm.trans hu_ψ
    have hmod360 : ∃ m : ℤ, γ - ψ = 360 * (m : ℝ) := by
      have hinner : inner ℝ (unitVecDeg γ) (unitVecDeg ψ) = 1 := by
        rw [hunit_eq, real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
      rw [unitVecDeg_inner, Real.cos_eq_one_iff] at hinner
      obtain ⟨m, hm⟩ := hinner
      refine ⟨m, ?_⟩
      unfold degToRad at hm
      have hpi := Real.pi_ne_zero
      field_simp [hpi] at hm ⊢; linarith
    obtain ⟨m, hm⟩ := hmod360
    let d : ℕ := cidx.val / 2
    let t : ℤ := (d : ℤ) + 2 - (4 * m + n + q)
    have ht_r : (t : ℝ) = (d : ℝ) + 2 - (4 * (m : ℝ) + (n : ℝ) + (q : ℝ)) := by
      dsimp [t]; push_cast; ring
    have h1' : l₁ < (γ - (am + (d : ℝ) * 90 + 180)) := by dsimp [d]; linarith
    have h2' : γ - (am + (d : ℝ) * 90 + 180) < 90 := by dsimp [d]; linarith
    have h3' : 0 < (γ - (am + (d : ℝ) * 90 + 180)) + (t : ℝ) * 90 := by
      rw [ht_r]; linarith
    have h4' : (γ - (am + (d : ℝ) * 90 + 180)) + (t : ℝ) * 90 < l₁ := by
      rw [ht_r]; linarith
    have ht0 : t = 0 := by
      have hlt1 : (-1 : ℝ) < (t : ℝ) := by linarith
      have hlt2 : (t : ℝ) < 0 := by linarith
      have : (-1 : ℤ) < t := by exact_mod_cast hlt1
      have : t < (0 : ℤ) := by exact_mod_cast hlt2
      omega
    rw [ht0] at h4'; simp at h4'; linarith
  rcases hθ_in with h0 | h1 | h2
  · exact hbad_corner a₀ 0 (by simp [N6]) (by simp [cycNextAngle, N6]) h0
  · exact hbad_corner a₁ 2 (by simp [N6]) (by simp [cycNextAngle, N6]; ring) h1
  · exact hbad_corner a₂ 4 (by simp [N6]; ring) (by simp [cycNextAngle, N6]; ring) h2

private lemma shift_and_space_three_arcs {k : ℕ} {l₁ δ₁ ρ₀ t₀ t₁ t₂ : ℝ} {θ : Fin (k - 1) → ℝ}
    (hk1 : 1 < k) (hl1 : 0 < l₁) (hl1_30 : l₁ < 30) (hδ₁ : 0 < δ₁) (hδ30 : δ₁ < 30)
    (hρ_def : ρ₀ = δ₁ / (25 * (k : ℝ)))
    (ht01 : t₀ + l₁ ≤ t₁) (ht12 : t₁ + l₁ ≤ t₂) (ht20 : t₂ + l₁ ≤ t₀ + 90)
    (hθ_ball_cov : ∀ (j : Fin (k - 1)) (w : ℝ), |w| < δ₁ / 4 →
      (∃ q : ℤ, t₀ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₀ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₁ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₁ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₂ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₂ + l₁ + (q : ℝ) * 90)) :
    ∃ a₀ a₁ a₂ : ℝ, l₁ < a₁ - a₀ ∧ l₁ < a₂ - a₁ ∧ l₁ < a₀ + 90 - a₂ ∧
      ∀ j : Fin (k - 1),
        (∃ q : ℤ, a₀ + ρ₀ / 2 < θ j - (q : ℝ) * 90 ∧ θ j - (q : ℝ) * 90 < a₀ + l₁ - ρ₀ / 2) ∨
        (∃ q : ℤ, a₁ + ρ₀ / 2 < θ j - (q : ℝ) * 90 ∧ θ j - (q : ℝ) * 90 < a₁ + l₁ - ρ₀ / 2) ∨
        (∃ q : ℤ, a₂ + ρ₀ / 2 < θ j - (q : ℝ) * 90 ∧ θ j - (q : ℝ) * 90 < a₂ + l₁ - ρ₀ / 2) := by
  have hk_r : 0 < (k : ℝ) := by positivity
  have hρ₀ : 0 < ρ₀ := by rw [hρ_def]; positivity
  let endpts : Fin 6 → ℝ := ![t₀, t₀ + l₁, t₁, t₁ + l₁, t₂, t₂ + l₁]
  let badShift (p : Fin (k - 1) × Fin 6) : Set ℝ :=
    {w ∈ Set.Ioo (-(δ₁ / 4)) (δ₁ / 4) | ∃ q : ℤ, |w - (θ p.1 - endpts p.2 + (q : ℝ) * 90)| < ρ₀}
  have hbad_vol : ∀ p : Fin (k - 1) × Fin 6, volume (badShift p) ≤ ENNReal.ofReal (2 * ρ₀) := by
    intro p
    let c := θ p.1 - endpts p.2
    let q₀ : ℤ := ⌊(-(δ₁ / 4) - ρ₀ - c) / 90⌋ + 1
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hρ_lt1 : ρ₀ < 1 := by
      rw [hρ_def]; apply (div_lt_one (by positivity)).mpr; linarith
    have hsub : badShift p ⊆ Set.Ioo (c + (q₀ : ℝ) * 90 - ρ₀) (c + (q₀ : ℝ) * 90 + ρ₀) := by
      rintro w ⟨⟨hw1, hw2⟩, q, hq⟩
      rw [abs_lt] at hq
      have hq_eq : q = q₀ := by
        have hlo : (-(δ₁ / 4) - ρ₀ - c) / 90 < (q : ℝ) := by
          apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 90)).mpr; linarith
        have hge : q₀ ≤ q := by
          have : ⌊(-(δ₁ / 4) - ρ₀ - c) / 90⌋ < q := Int.floor_lt.mpr hlo
          dsimp [q₀]; omega
        have hle : q ≤ q₀ := by
          have hfl := Int.lt_floor_add_one ((-(δ₁ / 4) - ρ₀ - c) / 90)
          have hlt1 : (q : ℝ) < (q₀ : ℝ) + 1 := by dsimp [q₀]; push_cast; linarith
          have : q < q₀ + 1 := by exact_mod_cast hlt1
          omega
        omega
      subst hq_eq
      exact ⟨by linarith, by linarith⟩
    calc volume (badShift p) ≤ volume (Set.Ioo (c + (q₀ : ℝ) * 90 - ρ₀) (c + (q₀ : ℝ) * 90 + ρ₀)) :=
          measure_mono hsub
      _ = ENNReal.ofReal (2 * ρ₀) := by rw [Real.volume_Ioo]; congr 1; ring
  have hex_w : ∃ w ∈ Set.Ioo (-(δ₁ / 4)) (δ₁ / 4), ∀ p : Fin (k - 1) × Fin 6, w ∉ badShift p := by
    by_contra! hall
    have hcov : Set.Ioo (-(δ₁ / 4)) (δ₁ / 4) ⊆ ⋃ p : Fin (k - 1) × Fin 6, badShift p := by
      intro w hw; obtain ⟨p, hp⟩ := hall w hw; exact Set.mem_iUnion.mpr ⟨p, hp⟩
    have hvol : volume (Set.Ioo (-(δ₁ / 4)) (δ₁ / 4)) ≤
        ENNReal.ofReal (((k - 1 : ℕ) : ℝ) * 6 * (2 * ρ₀)) := by
      calc volume (Set.Ioo (-(δ₁ / 4)) (δ₁ / 4))
          ≤ volume (⋃ p : Fin (k - 1) × Fin 6, badShift p) := measure_mono hcov
        _ ≤ ∑' p : Fin (k - 1) × Fin 6, volume (badShift p) := measure_iUnion_le _
        _ ≤ ∑ _p : Fin (k - 1) × Fin 6, ENNReal.ofReal (2 * ρ₀) := by
          rw [tsum_fintype]; exact Finset.sum_le_sum fun p _ => hbad_vol p
        _ = ENNReal.ofReal (((Fintype.card (Fin (k - 1) × Fin 6) : ℕ) : ℝ) * (2 * ρ₀)) :=
          sum_ofReal_const _
        _ = ENNReal.ofReal (((k - 1 : ℕ) : ℝ) * 6 * (2 * ρ₀)) := by
          simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.volume_Ioo] at hvol
    have hle := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol
    have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
    have hprod : ((k - 1 : ℕ) : ℝ) * 6 * (2 * ρ₀) ≤ (k : ℝ) * 12 * ρ₀ := by nlinarith
    have hkrho : (k : ℝ) * ρ₀ = δ₁ / 25 := by rw [hρ_def]; field_simp [hk_r.ne']
    nlinarith
  obtain ⟨w, ⟨hw1, hw2⟩, hw_good⟩ := hex_w
  have hw_abs : |w| < δ₁ / 4 := abs_lt.mpr ⟨hw1, hw2⟩
  let t'₀ := t₀ + w; let t'₁ := t₁ + w; let t'₂ := t₂ + w
  let lam : ℝ := min (1 / 2) (ρ₀ / 360)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam_half : lam ≤ 1 / 2 := min_le_left _ _
  have hlam_rho : lam ≤ ρ₀ / 360 := min_le_right _ _
  let a₀ := t'₀
  let a₁ := (1 - lam) * t'₁ + lam * (t'₀ + 30)
  let a₂ := (1 - lam) * t'₂ + lam * (t'₀ + 60)
  have ha01 : l₁ < a₁ - a₀ := by
    dsimp [a₀, a₁, t'₀, t'₁]; nlinarith [mul_pos hlam0 (show 0 < 30 - l₁ by linarith)]
  have ha12 : l₁ < a₂ - a₁ := by
    dsimp [a₁, a₂, t'₀, t'₁, t'₂]; nlinarith [mul_pos hlam0 (show 0 < 30 - l₁ by linarith)]
  have ha20 : l₁ < a₀ + 90 - a₂ := by
    dsimp [a₀, a₂, t'₀, t'₂]; nlinarith [mul_pos hlam0 (show 0 < 30 - l₁ by linarith)]
  have hmove1 : |a₁ - t'₁| ≤ ρ₀ / 4 := by
    have hdiff : a₁ - t'₁ = lam * (t'₀ + 30 - t'₁) := by dsimp [a₁]; ring
    rw [hdiff, abs_mul, abs_of_pos hlam0]
    have hbd : |t'₀ + 30 - t'₁| ≤ 90 := by
      rw [abs_le]; dsimp [t'₀, t'₁]; constructor <;> linarith
    nlinarith
  have hmove2 : |a₂ - t'₂| ≤ ρ₀ / 4 := by
    have hdiff : a₂ - t'₂ = lam * (t'₀ + 60 - t'₂) := by dsimp [a₂]; ring
    rw [hdiff, abs_mul, abs_of_pos hlam0]
    have hbd : |t'₀ + 60 - t'₂| ≤ 90 := by
      rw [abs_le]; dsimp [t'₀, t'₂]; constructor <;> linarith
    nlinarith
  refine ⟨a₀, a₁, a₂, ha01, ha12, ha20, fun j => ?_⟩
  have hsep : ∀ (eidx : Fin 6) (q : ℤ), ρ₀ ≤ |w - (θ j - endpts eidx + (q : ℝ) * 90)| := by
    intro eidx q
    by_contra! hlt
    exact hw_good (j, eidx) ⟨⟨hw1, hw2⟩, q, hlt⟩
  rcases hθ_ball_cov j w hw_abs with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
  · have hs1 := hsep 0 (-q)
    have hs2 := hsep 1 (-q)
    simp only [endpts, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg] at hs1 hs2
    rw [abs_of_nonpos (by linarith)] at hs1
    rw [abs_of_nonneg (by linarith)] at hs2
    exact Or.inl ⟨q, by dsimp [a₀, t'₀]; linarith, by dsimp [a₀, t'₀]; linarith⟩
  · have hs1 := hsep 2 (-q)
    have hs2 := hsep 3 (-q)
    simp only [endpts, Matrix.cons_val, Int.cast_neg] at hs1 hs2
    rw [abs_of_nonpos (by linarith)] at hs1
    rw [abs_of_nonneg (by linarith)] at hs2
    rw [abs_le] at hmove1
    exact Or.inr (Or.inl ⟨q, by dsimp [t'₁] at hmove1 ⊢; linarith,
      by dsimp [t'₁] at hmove1 ⊢; linarith⟩)
  · have hs1 := hsep 4 (-q)
    have hs2 := hsep 5 (-q)
    simp only [endpts, Matrix.cons_val, Int.cast_neg] at hs1 hs2
    rw [abs_of_nonpos (by linarith)] at hs1
    rw [abs_of_nonneg (by linarith)] at hs2
    rw [abs_le] at hmove2
    exact Or.inr (Or.inr ⟨q, by dsimp [t'₂] at hmove2 ⊢; linarith,
      by dsimp [t'₂] at hmove2 ⊢; linarith⟩)

private lemma exists_forcing_hexagon {φ : ℝ} (hφ : 60 < φ) (hφ' : φ < 90)
    (hk1 : 1 < kBody φ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ θ : Fin (kBody φ - 1) → ℝ,
        ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ ∧
          ∀ L : Finset (Euc 2), IsFourUnitIllum C L →
            ∀ j : Fin (kBody φ - 1),
              ¬ ∀ u ∈ L, ∃ (n : ℤ) (ψ : ℝ), u = unitVecDeg ψ ∧ |ψ - (θ j + (n : ℝ) * 90)| < ε₀ := by
  let k := kBody φ
  let r := 90 - φ
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr30 : r < 30 := by dsimp [r]; linarith
  have hm_lt : ∀ m : ℕ, 1 ≤ m → m < k → 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < r := by
    intro m hm1 hmk
    let j' := (m - 1) / 3
    let m' := 3 * j' + 1
    have hm'_pos : 0 < m' := by dsimp [m']; omega
    have hm'_mod : m' % 3 = 1 := by dsimp [m']; omega
    have hm'_le : m' ≤ m := by dsimp [m', j']; omega
    have hm'_lt : m' < k := lt_of_le_of_lt hm'_le hmk
    have hnot : ¬ (30 / (φ - 60) ≤ (m' : ℝ)) := by
      intro hge
      have hmem : m' ∈ {n : ℕ | 0 < n ∧ n % 3 = 1 ∧ 30 / (φ - 60) ≤ (n : ℝ)} :=
        ⟨hm'_pos, hm'_mod, hge⟩
      have hle := Nat.sInf_le hmem
      change k ≤ m' at hle
      omega
    push Not at hnot
    have hφ60 : 0 < φ - 60 := by linarith
    have hm'_r : 0 < (m' : ℝ) := by positivity
    have hm_r : 0 < (m : ℝ) := by positivity
    have h1 : (m' : ℝ) * (φ - 60) < 30 := (lt_div_iff₀ hφ60).mp hnot
    have h2 : (m' : ℝ) = 3 * (j' : ℝ) + 1 := by exact_mod_cast (rfl : m' = 3 * j' + 1)
    have h3 : 90 * (j' : ℝ) < (m' : ℝ) * r := by dsimp [r]; nlinarith
    have h4 : (m' : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'_le
    have h5 : 90 * (j' : ℝ) < r * (m : ℝ) := by nlinarith
    exact (div_lt_iff₀ hm_r).mpr h5
  let I : Finset ℕ := Finset.Ico 1 k
  have hI_ne : I.Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hk1⟩⟩
  let f : ℕ → ℝ := fun m => 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ)
  let M : ℝ := I.sup' hI_ne f
  have hM_lt : M < r := (Finset.sup'_lt_iff hI_ne).mpr fun m hm =>
    hm_lt m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2
  let l : ℝ := (max 0 M + r) / 2
  have hl0 : 0 < l := by dsimp [l]; linarith [le_max_left 0 M]
  have hlr : l < r := by dsimp [l]; linarith [max_lt hr0 hM_lt]
  have hl_gt : ∀ m : ℕ, 1 ≤ m → m < k → 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < l := by
    intro m hm1 hmk
    have hle : f m ≤ M := Finset.le_sup' f (Finset.mem_Ico.mpr ⟨hm1, hmk⟩)
    dsimp [l]; linarith [le_max_right 0 M]
  let l₁ : ℝ := (l + r) / 2
  have hll1 : l < l₁ := by dsimp [l₁]; linarith
  have hl1r : l₁ < r := by dsimp [l₁]; linarith
  let δ₁ : ℝ := l₁ - l
  have hδ₁ : 0 < δ₁ := by dsimp [δ₁]; linarith
  let ρ₀ : ℝ := δ₁ / (25 * (k : ℝ))
  have hk_r : 0 < (k : ℝ) := by positivity
  have hρ₀ : 0 < ρ₀ := by dsimp [ρ₀]; positivity
  let ε₀ : ℝ := ρ₀ / 2
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  refine ⟨ε₀, hε₀, ?_⟩
  intro θ
  let red : ℝ → ℝ := fun y => y - (⌊y / 90⌋ : ℝ) * 90
  have hred_mem : ∀ y : ℝ, 0 ≤ red y ∧ red y < 90 := fun y =>
    ⟨by dsimp [red]; linarith [Int.floor_le (y / 90)],
     by dsimp [red]; linarith [Int.lt_floor_add_one (y / 90)]⟩
  let X : Finset ℝ := Finset.univ.image fun j : Fin (k - 1) => red (θ j)
  have hX_ne : X.Nonempty := ⟨red (θ ⟨0, by omega⟩),
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let N := X.card
  have hN1 : 1 ≤ N := Finset.one_le_card.mpr hX_ne
  have hNk : N < k := by
    have hle : X.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    dsimp [N]; omega
  let e : Fin N ↪o ℝ := X.orderEmbOfFin rfl
  have he_mem : ∀ i : Fin N, 0 ≤ e i ∧ e i < 90 := fun i => by
    have hmem : e i ∈ X := X.orderEmbOfFin_mem rfl i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    rw [← hj]; exact hred_mem (θ j)
  obtain ⟨s₀, s₁, s₂, hcov_s⟩ := three_arc_cover hN1 hNk hl0 hl_gt e e.strictMono he_mem
  let r₀ := red s₀; let r₁ := red s₁; let r₂ := red s₂
  obtain ⟨u₀, u₁, u₂, hu01, hu12, hmin_u, hmax_u, hr_in_u⟩ := sort3_reals r₀ r₁ r₂
  have hu20 : u₂ < u₀ + 90 := by
    have hr0m := hred_mem s₀; have hr1m := hred_mem s₁; have hr2m := hred_mem s₂
    have hu0_ge : 0 ≤ u₀ := hmin_u ▸ le_min hr0m.1 (le_min hr1m.1 hr2m.1)
    have hu2_lt : u₂ < 90 := hmax_u ▸ max_lt hr0m.2 (max_lt hr1m.2 hr2m.2)
    linarith
  let v₀ := u₀ - δ₁ / 2; let v₁ := u₁ - δ₁ / 2; let v₂ := u₂ - δ₁ / 2
  obtain ⟨ht01, ht12, ht20, hpush⟩ := push_three_arcs (v₀ := v₀) (v₁ := v₁) (v₂ := v₂) (l₁ := l₁)
    (by dsimp [v₀, v₁]; linarith) (by dsimp [v₁, v₂]; linarith) (by dsimp [v₀, v₂]; linarith)
    (by linarith) (by linarith)
  let t₀ := max v₀ (max (v₂ - 90 + l₁) (v₁ - 90 + 2 * l₁))
  let t₁ := max v₁ (max (v₀ + l₁) (v₂ - 90 + 2 * l₁))
  let t₂ := max v₂ (max (v₁ + l₁) (v₀ + 2 * l₁))
  have hθ_ball_cov : ∀ (j : Fin (k - 1)) (w : ℝ), |w| < δ₁ / 4 →
      (∃ q : ℤ, t₀ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₀ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₁ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₁ + l₁ + (q : ℝ) * 90) ∨
      (∃ q : ℤ, t₂ + (q : ℝ) * 90 ≤ θ j - w ∧ θ j - w ≤ t₂ + l₁ + (q : ℝ) * 90) := by
    intro j w hw
    rw [abs_lt] at hw
    have hmem : red (θ j) ∈ X := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    have hrange : Set.range e = (X : Set ℝ) := X.range_orderEmbOfFin rfl
    obtain ⟨i, hi⟩ := hrange.symm ▸ Finset.mem_coe.mpr hmem
    have hcov_i := hcov_s i
    rw [hi] at hcov_i
    have hcov_u : ∃ u : ℝ, (u = u₀ ∨ u = u₁ ∨ u = u₂) ∧
        ∃ q : ℤ, u + (q : ℝ) * 90 ≤ θ j ∧ θ j ≤ u + l + (q : ℝ) * 90 := by
      rcases hcov_i with ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩ | ⟨q, h1, h2⟩
      · refine ⟨r₀, hr_in_u r₀ (Or.inl rfl), q + ⌊s₀ / 90⌋ + ⌊θ j / 90⌋, ?_, ?_⟩
        · dsimp [r₀, red] at h1 ⊢; push_cast; linarith
        · dsimp [r₀, red] at h2 ⊢; push_cast; linarith
      · refine ⟨r₁, hr_in_u r₁ (Or.inr (Or.inl rfl)), q + ⌊s₁ / 90⌋ + ⌊θ j / 90⌋, ?_, ?_⟩
        · dsimp [r₁, red] at h1 ⊢; push_cast; linarith
        · dsimp [r₁, red] at h2 ⊢; push_cast; linarith
      · refine ⟨r₂, hr_in_u r₂ (Or.inr (Or.inr rfl)), q + ⌊s₂ / 90⌋ + ⌊θ j / 90⌋, ?_, ?_⟩
        · dsimp [r₂, red] at h1 ⊢; push_cast; linarith
        · dsimp [r₂, red] at h2 ⊢; push_cast; linarith
    obtain ⟨u, hu, q, hq1, hq2⟩ := hcov_u
    apply hpush (θ j - w)
    rcases hu with rfl | rfl | rfl
    · exact Or.inl ⟨q, by dsimp [v₀, δ₁] at hw ⊢; linarith, by dsimp [v₀, δ₁] at hw ⊢; linarith⟩
    · exact Or.inr (Or.inl ⟨q, by dsimp [v₁, δ₁] at hw ⊢; linarith, by dsimp [v₁, δ₁] at hw ⊢; linarith⟩)
    · exact Or.inr (Or.inr ⟨q, by dsimp [v₂, δ₁] at hw ⊢; linarith, by dsimp [v₂, δ₁] at hw ⊢; linarith⟩)
  obtain ⟨a₀, a₁, a₂, ha01, ha12, ha20, hθ_in_a⟩ :=
    shift_and_space_three_arcs hk1 (by linarith) (by linarith) hδ₁ (by dsimp [δ₁]; linarith)
      rfl ht01 ht12 ht20 hθ_ball_cov
  obtain ⟨C, hC_body, hC_ang, hC_block⟩ :=
    hexagon_blocks_near_cross hφ hφ' (by linarith) (by dsimp [r] at hl1r; linarith) hε₀ ha01 ha12 ha20
  exact ⟨C, hC_body, hC_ang, fun L hL j => hC_block L (θ j) hL (hθ_in_a j)⟩

private lemma list_near_cross_of_small_U {φ η b : ℝ} {U : Set ℝ}
    {C : Set (Euc 2)} {L : Finset (Euc 2)}
    (hb1 : b ≤ 1) (hU : IsWorkingSetGain φ η U) (hmU : circleMeasureDeg U < b)
    (hL : IsFourUnitIllum C L) (hsub : ∀ s : ℝ, IsMissedStartGain L η s → s ∈ U) :
    η < b / 4 ∧ ∃ θ : ℝ,
      (∀ u ∈ L, ∃ (n : ℤ) (ψ : ℝ), u = unitVecDeg ψ ∧ |ψ - (θ + (n : ℝ) * 90)| < b) ∧
      (∀ s : ℝ, IsMissedStartGain L η s →
        ∃ (k : ℤ), θ - b < s + (k : ℝ) * 90 ∧ s + (k : ℝ) * 90 < θ + b + η) := by
  have hη : 0 < η := hU.1
  have hη90 : η < 90 := hU.2.1
  -- First show `4 * η ≤ circleMeasureDeg U` via `disjoint_cost` for `k = 1`
  have h4η : 4 * η ≤ circleMeasureDeg U := by
    have h := disjoint_cost (k := 1) hη hη90 (fun _ => C) (fun _ => L)
      (fun _ => hL) (fun _ s hs => hsub s hs) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    simpa using h
  have hηb : η < b / 4 := by linarith
  -- Next show `L.card = 4` (if `L.card ≤ 3`, then `missedWindow L (90 - η / 2)` has measure ≥ 90 > b!)
  have hcard4 : L.card = 4 := by
    by_contra hne
    have hle3 : L.card ≤ 3 := by have := hL.1; omega
    let w := 90 - η / 2
    have hw0 : 0 ≤ w := by dsimp [w]; linarith
    have hw90 : w ≤ 90 := by dsimp [w]; linarith
    have hang (u : ↥L) : ∃ a ∈ Set.Ico (0 : ℝ) 360, u.val = unitVecDeg a :=
      exists_angle_unitVecDeg (hL.2.1 u.val u.property)
    choose a ha hua using hang
    let H : ↥L → Set ℝ := fun u => hitWindow (a u) w
    have hcover : Set.Ico (0 : ℝ) 360 ⊆ missedWindow L w ∪ ⋃ u : ↥L, H u := by
      intro s hs
      by_cases hd : Disjoint (L : Set (Euc 2)) (openArcDeg s w)
      · exact Or.inl ⟨hd, hs⟩
      · obtain ⟨u, hu, hhit⟩ := Set.not_disjoint_iff.mp hd
        let v : ↥L := ⟨u, hu⟩
        exact Or.inr (Set.mem_iUnion.mpr ⟨v, hit_in_window (ha v) hw90 hs (by rwa [← hua v])⟩)
    have hsum : volume (⋃ u : ↥L, H u) ≤ ENNReal.ofReal (3 * w) := by
      calc volume (⋃ u : ↥L, H u)
          ≤ ∑' u : ↥L, volume (H u) := measure_iUnion_le H
        _ ≤ ∑ _u : ↥L, ENNReal.ofReal w := by
          rw [tsum_fintype]; exact Finset.sum_le_sum fun u _ => hitWindow_measure (ha u) hw0
        _ = ENNReal.ofReal ((L.card : ℝ) * w) := by rw [sum_ofReal_const, Fintype.card_coe]
        _ ≤ ENNReal.ofReal (3 * w) := ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hle3) hw0)
    have hvol : volume (Set.Ico (0 : ℝ) 360) ≤ volume (missedWindow L w) + ENNReal.ofReal (3 * w) :=
      (measure_mono hcover).trans ((measure_union_le _ _).trans (add_le_add le_rfl hsum))
    have hmw_sub : missedWindow L w ⊆ U ∩ Set.Ico (0 : ℝ) 360 := by
      rintro s ⟨hdis, hs⟩
      refine ⟨hsub s ⟨η / 2, by linarith, ?_⟩, hs⟩
      convert hdis using 2; dsimp [w]; ring
    have hvol2 : volume (Set.Ico (0 : ℝ) 360) ≤
        volume (U ∩ Set.Ico (0 : ℝ) 360) + ENNReal.ofReal (3 * w) :=
      hvol.trans (add_le_add (measure_mono hmw_sub) le_rfl)
    have hf := circle_finite U
    have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf, ENNReal.ofReal_ne_top⟩) hvol2
    rw [ENNReal.toReal_add hf ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * w), Real.volume_Ico] at ht
    norm_num at ht
    change 360 ≤ circleMeasureDeg U + 3 * w at ht
    dsimp [w] at ht; linarith
  -- Sort the 4 angles of `L` in `[0, 360)`
  have hang (u : ↥L) : ∃ θ ∈ Set.Ico (0 : ℝ) 360, u.val = unitVecDeg θ :=
    exists_angle_unitVecDeg (hL.2.1 u.val u.property)
  choose ang hang_mem hang_eq using hang
  have hang_inj : Function.Injective ang := fun u v h =>
    Subtype.ext (by rw [hang_eq u, hang_eq v, h])
  let A : Finset ℝ := L.attach.image ang
  have hA_card : A.card = 4 := by
    rw [Finset.card_image_of_injective _ hang_inj, Finset.card_attach, hcard4]
  let e : Fin 4 ↪o ℝ := A.orderEmbOfFin hA_card
  have he_mem : ∀ j : Fin 4, e j ∈ Set.Ico (0 : ℝ) 360 := fun j => by
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem hA_card j)
    rw [← hu]; exact hang_mem u
  have hL_eq : L = Finset.univ.image fun j : Fin 4 => unitVecDeg (e j) := by
    ext v; constructor
    · intro hvL
      have hmem : ang ⟨v, hvL⟩ ∈ A := Finset.mem_image_of_mem _ (Finset.mem_attach _ _)
      have hrange : Set.range e = (A : Set ℝ) := A.range_orderEmbOfFin hA_card
      obtain ⟨j, hj⟩ := hrange.symm ▸ Finset.mem_coe.mpr hmem
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj, ← hang_eq ⟨v, hvL⟩]⟩
    · intro hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨⟨u, huL⟩, _, hu⟩ := Finset.mem_image.mp (A.orderEmbOfFin_mem hA_card j)
      rw [← hu, ← hang_eq ⟨u, huL⟩]; exact huL
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have h30 : e 3 < e 0 + 360 := by linarith [(he_mem 0).1, (he_mem 3).2]
  -- Each open interval `(e i, e_{i+1} - 90)` is in `U ∩ Ico (e 0) (e 0 + 360)` and pairwise disjoint!
  let nxt : Fin 4 → ℝ := ![e 1, e 2, e 3, e 0 + 360]
  let G : Fin 4 → Set ℝ := fun i => Set.Ioo (e i) (nxt i - 90)
  have hG_sub : ∀ i : Fin 4, G i ⊆ U ∩ Set.Ico (e 0) (e 0 + 360) := by
    intro i s hs
    have hsi : e i < s := hs.1
    have hsn : s < nxt i - 90 := hs.2
    have hmiss : IsMissedStartGain L η s := by
      refine ⟨η, hη, ?_⟩
      rw [sub_add_cancel, hL_eq, Set.disjoint_left]
      rintro v hvL ⟨γ, ⟨hγ1, hγ2⟩, rfl⟩
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hvL)
      -- `γ ∈ (s, s + 90) ⊂ (e i, nxt i)`, cannot equal `e j` mod 360!
      have he_no : ∀ j : Fin 4, ¬ (e i < e j ∧ e j < nxt i) ∧ ¬ (e i < e j + 360 ∧ e j + 360 < nxt i) := by
        intro j
        refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩ <;>
          fin_cases i <;> fin_cases j <;> simp [nxt] at h1 h2 <;>
          linarith [h01, h12, h23, h30, (he_mem 0).1, (he_mem 3).2]
      have hγ_lo : e i < γ := lt_trans hsi hγ1
      have hγ_hi : γ < nxt i := by linarith
      by_cases hcmp : γ < e j
      · exact angle_ne hcmp (by fin_cases i <;> fin_cases j <;> simp [nxt] at hγ_lo hγ_hi ⊢ <;> linarith) hj.symm
      by_cases heq1 : γ = e j
      · exact (he_no j).1 ⟨heq1 ▸ hγ_lo, heq1 ▸ hγ_hi⟩
      have hgt1 : e j < γ := lt_of_le_of_ne (not_lt.mp hcmp) (Ne.symm heq1)
      by_cases hcmp2 : γ < e j + 360
      · exact angle_ne hgt1 hcmp2 hj
      by_cases heq2 : γ = e j + 360
      · exact (he_no j).2 ⟨heq2 ▸ hγ_lo, heq2 ▸ hγ_hi⟩
      have hgt2 : e j + 360 < γ := lt_of_le_of_ne (not_lt.mp hcmp2) (Ne.symm heq2)
      have hper : unitVecDeg (e j + 360) = unitVecDeg (e j) := unitVecDeg_periodic _
      exact angle_ne hgt2 (by fin_cases i <;> fin_cases j <;> simp [nxt] at hγ_lo hγ_hi ⊢ <;> linarith)
        (hper.trans hj)
    refine ⟨hsub s hmiss, ?_, ?_⟩
    · fin_cases i <;> simp [nxt] at hsi hsn ⊢ <;> linarith
    · fin_cases i <;> simp [nxt] at hsi hsn ⊢ <;> linarith
  have hG_disj : Pairwise fun i j => Disjoint (G i) (G j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro s hi hj
    fin_cases i <;> fin_cases j <;> simp [G, nxt] at hij hi hj <;> linarith
  have hsum_pos :
      max 0 (e 1 - e 0 - 90) + max 0 (e 2 - e 1 - 90) +
      max 0 (e 3 - e 2 - 90) + max 0 (e 0 + 360 - e 3 - 90) ≤ circleMeasureDeg U := by
    have hvol_i : ∀ i : Fin 4, volume (G i) = ENNReal.ofReal (max 0 (nxt i - e i - 90)) := by
      intro i; dsimp [G]; rw [Real.volume_Ioo]
      by_cases h : 0 ≤ nxt i - e i - 90
      · rw [max_eq_right h]; congr 1; ring
      · rw [max_eq_left (le_of_not_ge h), ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos (by linarith)]
    have hle : volume (⋃ i : Fin 4, G i) ≤ volume (U ∩ Set.Ico (e 0) (e 0 + 360)) :=
      measure_mono (Set.iUnion_subset hG_sub)
    rw [measure_iUnion hG_disj (fun _ => measurableSet_Ioo), tsum_fintype] at hle
    simp_rw [hvol_i] at hle
    have hfin : volume (U ∩ Set.Ico (e 0) (e 0 + 360)) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ico]) (measure_mono Set.inter_subset_right)
    have hreal := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)] at hreal
    simp_rw [ENNReal.toReal_ofReal (le_max_left 0 _)] at hreal
    rw [Fin.sum_univ_four] at hreal
    simp only [nxt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hreal
    have hper_vol : (volume (U ∩ Set.Ico (e 0) (e 0 + 360))).toReal = circleMeasureDeg U := by
      rw [← arcMass_eq hU.2.2.1.1.measurableSet (by linarith : e 0 ≤ e 0 + 360),
        arcMass_circle hU.2.2.1]
    linarith
  -- Since `∑ (g_i - 90) = 0`, every partial sum `e j - (e 0 + 90 * j)` has absolute value `< b`!
  let d0 := e 1 - e 0 - 90
  let d1 := e 2 - e 1 - 90
  let d2 := e 3 - e 2 - 90
  let d3 := e 0 + 360 - e 3 - 90
  have hdsum : d0 + d1 + d2 + d3 = 0 := by dsimp [d0, d1, d2, d3]; ring
  have hpos_lt : max 0 d0 + max 0 d1 + max 0 d2 + max 0 d3 < b := lt_of_le_of_lt hsum_pos hmU
  have he_close : ∀ j : Fin 4, |e j - (e 0 + 90 * (j.val : ℝ))| < b := by
    have h0 : 0 ≤ max 0 d0 ∧ d0 ≤ max 0 d0 := ⟨le_max_left _ _, le_max_right _ _⟩
    have h1 : 0 ≤ max 0 d1 ∧ d1 ≤ max 0 d1 := ⟨le_max_left _ _, le_max_right _ _⟩
    have h2 : 0 ≤ max 0 d2 ∧ d2 ≤ max 0 d2 := ⟨le_max_left _ _, le_max_right _ _⟩
    have h3 : 0 ≤ max 0 d3 ∧ d3 ≤ max 0 d3 := ⟨le_max_left _ _, le_max_right _ _⟩
    intro j; fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;> rw [abs_lt] <;>
      dsimp [d0, d1, d2, d3] at hdsum hpos_lt h0 h1 h2 h3 ⊢ <;>
      constructor <;> linarith
  refine ⟨hηb, e 0, ?_, ?_⟩
  · intro u hu
    rw [hL_eq] at hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    refine ⟨(j.val : ℤ), e j, rfl, ?_⟩
    simpa [mul_comm] using he_close j
  · intro s hs
    rw [hL_eq] at hs
    obtain ⟨k, hk⟩ := four_list_missed_in_gap h01 h12 h23 h30 hη hη90 hs
    have hc0 := abs_lt.mp (he_close 0)
    have hc1 := abs_lt.mp (he_close 1)
    have hc2 := abs_lt.mp (he_close 2)
    have hc3 := abs_lt.mp (he_close 3)
    norm_num at hc0 hc1 hc2 hc3
    rcases hk with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · exact ⟨4 * k, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨4 * k - 1, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨4 * k - 2, by push_cast; linarith, by push_cast; linarith⟩
    · exact ⟨4 * k - 3, by push_cast; linarith, by push_cast; linarith⟩

private lemma finite_forcing {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ b : ℝ, 0 < b ∧
      (∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ) ∧
      ∀ (η : ℝ) (U : Set ℝ), IsWorkingSetGain φ η U → circleMeasureDeg U < b →
        ∃ (C : Fin (kBody φ) → Set (Euc 2))
          (L : Fin (kBody φ) → Finset (Euc 2)),
          (∀ i, IsFourUnitIllum (C i) (L i)) ∧
          (∀ i s, IsMissedStartGain (L i) η s → s ∈ U) ∧
          ∀ i j, i ≠ j → ∀ s,
            IsMissedStartGain (L i) η s → ¬ IsMissedStartGain (L j) η s := by
  have hk_pos := kBody_pos φ
  have hwit := witness_body_90 (by linarith) hφ'
  by_cases hk1 : kBody φ = 1
  · refine ⟨1, one_pos, hwit, ?_⟩
    intro η U hU _
    obtain ⟨C₀, hC₀, ha₀⟩ := hwit
    obtain ⟨L₀, hL₀, hm₀⟩ := hU.2.2.2 C₀ hC₀ ha₀
    refine ⟨fun _ => C₀, fun _ => L₀, fun _ => hL₀, fun _ => hm₀, ?_⟩
    intro i j hij
    exact absurd (Fin.ext (by omega : i.val = j.val)) hij
  · have hk_gt1 : 1 < kBody φ := by omega
    have hφ_lt90 : φ < 90 := by
      by_contra! hge
      have h90 : φ = 90 := le_antisymm hφ' hge
      subst h90
      have h1mem : (1 : ℕ) ∈ {k : ℕ | 0 < k ∧ k % 3 = 1 ∧ 30 / ((90 : ℝ) - 60) ≤ (k : ℝ)} := by
        refine ⟨by omega, by omega, ?_⟩; norm_num
      have hle : kBody 90 ≤ 1 := Nat.sInf_le h1mem
      omega
    obtain ⟨ε₀, hε₀, hhex⟩ := exists_forcing_hexagon hφ hφ_lt90 hk_gt1
    let b := min (ε₀ / 4) 1
    have hb : 0 < b := lt_min (by positivity) one_pos
    have hb_le1 : b ≤ 1 := min_le_right _ _
    have h4b : 4 * b ≤ ε₀ := by linarith [min_le_left (ε₀ / 4) 1]
    refine ⟨b, hb, hwit, ?_⟩
    intro η U hU hmU
    -- Build `m` bodies with pairwise disjoint gain-`η` missed-start sets by induction on `m ≤ kBody φ`
    have hind : ∀ m : ℕ, m ≤ kBody φ →
        ∃ (C : Fin m → Set (Euc 2)) (L : Fin m → Finset (Euc 2)) (θ : Fin m → ℝ),
          (∀ i, IsFourUnitIllum (C i) (L i)) ∧
          (∀ i s, IsMissedStartGain (L i) η s → s ∈ U) ∧
          (∀ i s, IsMissedStartGain (L i) η s →
            ∃ k : ℤ, θ i - b < s + (k : ℝ) * 90 ∧ s + (k : ℝ) * 90 < θ i + b + η) ∧
          (∀ i j, i ≠ j → ∀ s, IsMissedStartGain (L i) η s → ¬ IsMissedStartGain (L j) η s) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0,
          fun i => i.elim0, fun i => i.elim0⟩
      | succ m ih =>
        intro hm_le
        obtain ⟨C, L, θ, hL, hsub, hnear_s, hdis⟩ := ih (by omega)
        let θ' : Fin (kBody φ - 1) → ℝ := fun j => if h : j.val < m then θ ⟨j.val, h⟩ else 0
        obtain ⟨Cm, hCm_body, hCm_ang, hCm_forb⟩ := hhex θ'
        obtain ⟨Lm, hLm, hLm_sub⟩ := hU.2.2.2 Cm hCm_body hCm_ang
        obtain ⟨hηb, θm, hLm_rays, hLm_s⟩ := list_near_cross_of_small_U hb_le1 hU hmU hLm hLm_sub
        have hdis_new : ∀ i : Fin m, ∀ s : ℝ,
            IsMissedStartGain (L i) η s → ¬ IsMissedStartGain Lm η s := by
          intro i s hsi hsm
          obtain ⟨k₁, hk1a, hk1b⟩ := hnear_s i s hsi
          obtain ⟨k₂, hk2a, hk2b⟩ := hLm_s s hsm
          -- So `|θm - (θ i + (k₂ - k₁) * 90)| < 2b + η`
          have hθ_close : |θm - (θ i + ((k₂ - k₁ : ℤ) : ℝ) * 90)| < 2 * b + η := by
            rw [abs_lt]; push_cast; constructor <;> linarith
          have hj_lt : i.val < kBody φ - 1 := by omega
          let j : Fin (kBody φ - 1) := ⟨i.val, hj_lt⟩
          have hθ'_eq : θ' j = θ i := by simp [θ', j, i.isLt]
          apply hCm_forb Lm hLm j
          intro u hu
          obtain ⟨n, ψ, rfl, hψ⟩ := hLm_rays u hu
          refine ⟨n + (k₂ - k₁), ψ, rfl, ?_⟩
          rw [hθ'_eq]
          rw [abs_lt] at hψ hθ_close ⊢
          push_cast; constructor <;> linarith
        refine ⟨Fin.snoc C Cm, Fin.snoc L Lm, Fin.snoc θ θm, ?_, ?_, ?_, ?_⟩
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa using hLm
          · intro j; simpa using hL j
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa using hLm_sub
          · intro j; simpa using hsub j
        · intro i; refine Fin.lastCases ?_ ?_ i
          · simpa using hLm_s
          · intro j; simpa using hnear_s j
        · intro i j
          revert j
          refine Fin.lastCases ?_ ?_ i
          · intro j
            refine Fin.lastCases ?_ ?_ j
            · intro hij; exact absurd rfl hij
            · intro j' _ s hsi hsj
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hsi hsj
              exact hdis_new j' s hsj hsi
          · intro i' j
            refine Fin.lastCases ?_ ?_ j
            · intro _ s hsi hsj
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at hsi hsj
              exact hdis_new i' s hsi hsj
            · intro j' hij s hsi hsj
              simp only [Fin.snoc_castSucc] at hsi hsj
              exact hdis i' j' (fun h => hij (congrArg Fin.castSucc h)) s hsi hsj
    obtain ⟨C, L, _, hL, hsub, _, hdis⟩ := hind (kBody φ) le_rfl
    exact ⟨C, L, hL, hsub, hdis⟩

private lemma exact_small_gain {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
      universalStartMeasureGain φ η = 4 * (kBody φ : ℝ) * η := by
  obtain ⟨b, hb, _, hforce⟩ := finite_forcing hφ hφ'
  have hk := kBody_real_pos φ
  let η₀ := min (min 90 (90 / (kBody φ : ℝ))) (b / (4 * (kBody φ : ℝ)))
  have hη₀ : 0 < η₀ := by
    unfold η₀
    exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
  refine ⟨η₀, hη₀, ?_⟩
  intro η hη hη'
  have h₁ := lt_of_lt_of_le hη'
    (min_le_left (min 90 (90 / (kBody φ : ℝ))) (b / (4 * (kBody φ : ℝ))))
  have h₂ := lt_of_lt_of_le hη'
    (min_le_right (min 90 (90 / (kBody φ : ℝ))) (b / (4 * (kBody φ : ℝ))))
  have h90 := lt_of_lt_of_le h₁ (min_le_left 90 (90 / (kBody φ : ℝ)))
  have hd := lt_of_lt_of_le h₁ (min_le_right 90 (90 / (kBody φ : ℝ)))
  have hcost := (lt_div_iff₀ (by positivity : 0 < 4 * (kBody φ : ℝ))).mp h₂
  apply gain_infimum_from_bounds
  · intro U hU
    by_cases hu : circleMeasureDeg U < b
    · obtain ⟨C, L, hL, hs, hd'⟩ := hforce η U hU hu
      exact disjoint_cost hη h90 C L hL hs hd'
    · nlinarith
  · exact grid_gain_upper hφ hφ' hη hd h90

private lemma working_strict {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90)
    (U : Set ℝ) (hU : IsWorkingSet φ U) :
    target φ < circleMeasureDeg U := by
  by_cases h : φ ≤ 60
  · exact triangle_strict hφ h hU.1 (working_triangle hU)
  · have h60 : 60 < φ := lt_of_not_ge h
    have h45 : ¬ φ ≤ 45 := by linarith
    unfold target
    rw [if_neg h45, if_neg h]
    obtain ⟨_, _, ⟨C, hC, ha⟩, _⟩ := finite_forcing h60 hφ'
    exact positive_of_witness hU hC ha

private lemma uniform_upper {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (U : Set ℝ) (η : ℝ),
      IsWorkingSetGain φ η U ∧ circleMeasureDeg U < target φ + ε := by
  unfold target
  by_cases h : φ ≤ 45
  · rw [if_pos h]
    exact small_upper hφ h ε hε
  · rw [if_neg h]
    by_cases h' : φ ≤ 60
    · rw [if_pos h']
      exact middle_upper (lt_of_not_ge h) h' ε hε
    · rw [if_neg h']
      exact large_upper (lt_of_not_ge h') hφ' ε hε

private lemma measure_formula {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) :
    universalStartMeasure φ = target φ :=
  infimum_from_bounds (working_strict hφ hφ') (uniform_upper hφ hφ')

/-- **Theorem 3.4 (`thm:measure`):** Exact universal single-color start measure. -/
theorem thm_measure_proof :
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      universalStartMeasure φ =
        (if φ ≤ 45 then 180 - φ else if φ ≤ 60 then 180 - 2 * φ else 0) ∧
      (∀ U : Set ℝ, IsWorkingSet φ U → universalStartMeasure φ < circleMeasureDeg U) ∧
      (∀ ε : ℝ, 0 < ε → ∃ (U : Set ℝ) (η : ℝ),
        IsWorkingSetGain φ η U ∧ circleMeasureDeg U < universalStartMeasure φ + ε)) ∧
    (∀ φ : ℝ, 0 < φ → φ ≤ 60 → ∀ U : Set ℝ, IsOpenCircleSet U →
      (∀ T : Set (Euc 2), IsTriangle T → IsConvexBody T → HasMinLightAngle T φ →
        ∃ L : Finset (Euc 2), IsFourUnitIllum T L ∧ ∀ s : ℝ, IsMissedStart90 L s → s ∈ U) →
      universalStartMeasure φ ≤ circleMeasureDeg U) ∧
    (∀ φ : ℝ, 60 < φ → φ ≤ 90 →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
        universalStartMeasureGain φ η = 4 * (kBody φ : ℝ) * η) := by
  refine ⟨?_, ?_, ?_⟩
  · intro φ hφ hφ'
    have he := measure_formula hφ hφ'
    refine ⟨he, ?_, ?_⟩
    · intro U hU
      rw [he]
      exact working_strict hφ hφ' U hU
    · intro ε hε
      rw [he]
      exact uniform_upper hφ hφ' ε hε
  · intro φ hφ hφ' U hU htest
    rw [measure_formula hφ (by linarith : φ ≤ 90)]
    exact (triangle_strict hφ hφ' hU htest).le
  · intro φ hφ hφ'
    exact exact_small_gain hφ hφ'

end HadwigerChromatic.Planar
