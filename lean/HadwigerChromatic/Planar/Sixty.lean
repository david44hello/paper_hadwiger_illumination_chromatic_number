-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.FiberTilt
public import HadwigerChromatic.Core.DanzerGrunbaum
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerChromatic.Core.FiberTiltBridge
public import HadwigerChromatic.Planar.KForcing
public import Mathlib.Tactic

/-!
# Theorem 3.3 (`thm:sixty`): General Planar Bodies Above `60°`: Three-Arc Law and Sharp Cliques

Proves Section 7 (`sec:sixty`) of the paper (version 1).
-/

open Set Finset
open scoped RealInnerProductSpace Classical Topology

@[expose] public section

namespace HadwigerChromatic.Planar

section GapBounds

private lemma sixty_empty_zero (L : Finset (Euc 2)) :
    Disjoint (L : Set (Euc 2)) (openArcDeg 0 0) := by
  rw [Set.disjoint_left]
  rintro u _ ⟨x, ⟨hx, hx'⟩, _⟩
  linarith

private lemma sixty_gap_nonneg (L : Finset (Euc 2)) :
    0 ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro x ⟨_, hx, _⟩
    exact hx
  · exact ⟨le_rfl, by norm_num, 0, sixty_empty_zero L⟩

private lemma sixty_gap_le (L : Finset (Euc 2)) :
    circularGapDeg L ≤ 360 := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero L⟩
  · rintro x ⟨_, hx, _⟩
    exact hx

private lemma sixty_gap_of_empty {L : Finset (Euc 2)} {a g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 360)
    (h : Disjoint (L : Set (Euc 2)) (openArcDeg a g)) :
    g ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro x ⟨_, hx, _⟩
    exact hx
  · exact ⟨hg, hg', a, h⟩

private lemma sixty_gap_mono {L M : Finset (Euc 2)} (h : L ⊆ M) :
    circularGapDeg M ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero M⟩
  · rintro g ⟨hg, hg', a, ha⟩
    exact sixty_gap_of_empty hg hg' (ha.mono_left h)

variable {V : Type} {G : SimpleGraph V}

private lemma sixty_edge_le (L : V → Finset (Euc 2)) {u v : V}
    (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro x ⟨a, b, _, rfl⟩
    exact sixty_gap_le _
  · exact ⟨u, v, huv, rfl⟩

private lemma sixty_max_nonneg (he : HasEdge G) (L : V → Finset (Euc 2)) :
    0 ≤ maxEdgeGap G L := by
  obtain ⟨u, v, huv⟩ := he
  exact (sixty_gap_nonneg _).trans (sixty_edge_le L huv)

private lemma sixty_max_le (he : HasEdge G) (L : V → Finset (Euc 2)) {b : ℝ}
    (h : ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ b) :
    maxEdgeGap G L ≤ b := by
  unfold maxEdgeGap
  apply csSup_le
  · obtain ⟨u, v, huv⟩ := he
    exact ⟨_, u, v, huv, rfl⟩
  · rintro x ⟨u, v, huv, rfl⟩
    exact h u v huv

private lemma sixty_max_le_full (he : HasEdge G) (L : V → Finset (Euc 2)) :
    maxEdgeGap G L ≤ 360 :=
  sixty_max_le he L (fun _ _ _ => sixty_gap_le _)

private lemma sixty_union_empty {L M : Finset (Euc 2)} {a g : ℝ}
    (hL : Disjoint (L : Set (Euc 2)) (openArcDeg a g))
    (hM : Disjoint (M : Set (Euc 2)) (openArcDeg a g)) :
    Disjoint (↑(L ∪ M) : Set (Euc 2)) (openArcDeg a g) := by
  rw [Finset.coe_union, Set.disjoint_union_left]
  exact ⟨hL, hM⟩

private lemma sixty_subarc {L : Finset (Euc 2)} {a b c d : ℝ}
    (h : Disjoint (L : Set (Euc 2)) (openArcDeg a b))
    (hac : a ≤ c) (hdb : c + d ≤ a + b) :
    Disjoint (L : Set (Euc 2)) (openArcDeg c d) := by
  apply h.mono_right
  rintro u ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact ⟨x, ⟨by linarith, by linarith⟩, rfl⟩

private lemma sixty_separated_starts (L : V → Finset (Euc 2))
    {u v : V} (huv : G.Adj u v) {a b δ : ℝ}
    (hgap : maxEdgeGap G L ≤ 90 - δ)
    (ha : IsMissedStart90 (L u) a) (hb : IsMissedStart90 (L v) b) :
    δ ≤ |a - b| := by
  by_contra! h
  have hδ : δ ≤ 90 := by
    have := (sixty_gap_nonneg _).trans (sixty_edge_le L huv)
    linarith
  have hg : 0 ≤ 90 - |a - b| := by linarith
  have hg' : 90 - |a - b| ≤ 360 := by linarith [abs_nonneg (a - b)]
  have h₁ : max a b + (90 - |a - b|) ≤ a + 90 := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      linarith
    · rw [max_eq_left hab]
      linarith [abs_nonneg (a - b)]
  have h₂ : max a b + (90 - |a - b|) ≤ b + 90 := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]
      linarith [abs_nonneg (a - b)]
    · rw [max_eq_left hab, abs_of_nonneg (sub_nonneg.mpr hab)]
      linarith
  have he := sixty_union_empty
    (sixty_subarc ha (le_max_left a b) h₁)
    (sixty_subarc hb (le_max_right a b) h₂)
  have := (sixty_gap_of_empty hg hg' he).trans (sixty_edge_le L huv)
  linarith

end GapBounds

section Minimax

private def sixtyScores {V : Type} (G : SimpleGraph V)
    (P : Set (Euc 2) → Finset (Euc 2) → Prop)
    (C : V → Set (Euc 2)) : Set ℝ :=
  {m | ∃ L : V → Finset (Euc 2), (∀ u, P (C u) (L u)) ∧ m = maxEdgeGap G L}

private def sixtyValues {V : Type} (G : SimpleGraph V)
    (P : Set (Euc 2) → Finset (Euc 2) → Prop) (φ : ℝ) : Set ℝ :=
  {t | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
    t = sInf (sixtyScores G P C)}

private noncomputable def sixtyGain {V : Type} (G : SimpleGraph V)
    (P : Set (Euc 2) → Finset (Euc 2) → Prop) (φ : ℝ) : ℝ :=
  90 - sSup (sixtyValues G P φ)

private def sixtyWorks {V : Type} (G : SimpleGraph V)
    (P : Set (Euc 2) → Finset (Euc 2) → Prop) (φ g : ℝ) : Prop :=
  ∀ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) →
    ∃ L : V → Finset (Euc 2), (∀ u, P (C u) (L u)) ∧
      ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ 90 - g

variable {V : Type} {G : SimpleGraph V}
  {P : Set (Euc 2) → Finset (Euc 2) → Prop} {φ g : ℝ}

private lemma sixty_scores_bdd (he : HasEdge G) (C : V → Set (Euc 2)) :
    BddBelow (sixtyScores G P C) := by
  refine ⟨0, ?_⟩
  rintro m ⟨L, _, rfl⟩
  exact sixty_max_nonneg he L

private lemma sixty_lower (he : HasEdge G)
    (hbody : ∃ T : Set (Euc 2), IsConvexBody T ∧ HasMinLightAngle T φ)
    (hw : sixtyWorks G P φ g) :
    g ≤ sixtyGain G P φ := by
  have hne : (sixtyValues G P φ).Nonempty := by
    obtain ⟨T, hT⟩ := hbody
    exact ⟨_, fun _ => T, fun _ => hT, rfl⟩
  have hs : sSup (sixtyValues G P φ) ≤ 90 - g := by
    apply csSup_le hne
    rintro t ⟨C, hC, rfl⟩
    obtain ⟨L, hL, hgap⟩ := hw C hC
    exact (csInf_le (sixty_scores_bdd he C)
      (show maxEdgeGap G L ∈ sixtyScores G P C from ⟨L, hL, rfl⟩)).trans
        (sixty_max_le he L hgap)
  unfold sixtyGain
  linarith

private lemma sixty_upper (he : HasEdge G)
    (C : V → Set (Euc 2))
    (hC : ∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ)
    (hne : ∃ L : V → Finset (Euc 2), ∀ u, P (C u) (L u))
    (hforce : ∀ L : V → Finset (Euc 2), (∀ u, P (C u) (L u)) →
      90 - g ≤ maxEdgeGap G L) :
    sixtyGain G P φ ≤ g := by
  have hb : BddAbove (sixtyValues G P φ) := by
    refine ⟨360, ?_⟩
    rintro t ⟨D, _, rfl⟩
    by_cases h : (sixtyScores G P D).Nonempty
    · obtain ⟨m, hm⟩ := h
      have hle := csInf_le (sixty_scores_bdd he D) hm
      obtain ⟨L, _, rfl⟩ := hm
      exact hle.trans (sixty_max_le_full he L)
    · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty]
      norm_num
  have hs : 90 - g ≤ sInf (sixtyScores G P C) := by
    apply le_csInf
    · obtain ⟨L, hL⟩ := hne
      exact ⟨_, L, hL, rfl⟩
    · rintro m ⟨L, hL, rfl⟩
      exact hforce L hL
  have ht : sInf (sixtyScores G P C) ≤ sSup (sixtyValues G P φ) :=
    le_csSup hb ⟨C, hC, rfl⟩
  unfold sixtyGain
  linarith

private lemma sixty_forget_antipodal (h : sixtyWorks G IsFourUnitIllumAntipodal φ g) :
    sixtyWorks G IsFourUnitIllum φ g := by
  intro C hC
  obtain ⟨L, hL, hgap⟩ := h C hC
  exact ⟨L, fun u => ⟨(hL u).1.le, (hL u).2.1, (hL u).2.2.1⟩, hgap⟩

private lemma sixty_angle_mono {C : Set (Euc 2)} {a b : ℝ}
    (h : HasMinLightAngle C b) (hab : a ≤ b) :
    HasMinLightAngle C a := by
  intro z hz
  obtain ⟨s, hs⟩ := h z hz
  refine ⟨s, ?_⟩
  rintro u ⟨x, ⟨hx, hx'⟩, rfl⟩
  exact hs ⟨x, ⟨hx, by linarith⟩, rfl⟩

end Minimax

section Arithmetic

private lemma sixty_grid_size (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 30)
    (q : ℕ) (hq : 1 ≤ q) :
    ∃ j N : ℕ, N = q + 3 * j ∧
      30 * (q : ℝ) / ε ≤ (N : ℝ) ∧
      (N : ℝ) < 30 * (q : ℝ) / ε + 3 := by
  let a : ℝ := (30 * (q : ℝ) / ε - (q : ℝ)) / 3
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have ha : 0 ≤ a := by
    have hh : (q : ℝ) ≤ 30 * (q : ℝ) / ε := by
      apply (le_div_iff₀ hε).mpr
      nlinarith
    unfold a
    linarith
  let j := ⌈a⌉₊
  have hj : a ≤ (j : ℝ) := Nat.le_ceil a
  have hj' : (j : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  refine ⟨j, q + 3 * j, rfl, ?_, ?_⟩
  · push_cast
    unfold a at hj
    linarith
  · push_cast
    unfold a at hj'
    linarith

private lemma sixty_k_spec {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    1 ≤ kBody φ ∧ kBody φ % 3 = 1 ∧
    30 / (φ - 60) ≤ (kBody φ : ℝ) ∧
    (kBody φ : ℝ) < 30 / (φ - 60) + 3 := by
  obtain ⟨j, N, hN, hN₁, hN₂⟩ :=
    sixty_grid_size (φ - 60) (by linarith) (by linarith) 1 le_rfl
  norm_num at hN₁ hN₂
  let S : Set ℕ := {k | 0 < k ∧ k % 3 = 1 ∧ 30 / (φ - 60) ≤ (k : ℝ)}
  have hmem : N ∈ S := ⟨by omega, by omega, hN₁⟩
  have hmin : sInf S ∈ S := Nat.sInf_mem ⟨N, hmem⟩
  have hle : sInf S ≤ N := Nat.sInf_le hmem
  change 1 ≤ sInf S ∧ sInf S % 3 = 1 ∧
    30 / (φ - 60) ≤ ((sInf S : ℕ) : ℝ) ∧
    ((sInf S : ℕ) : ℝ) < 30 / (φ - 60) + 3
  exact ⟨hmin.1, hmin.2.1, hmin.2.2,
    lt_of_le_of_lt (by exact_mod_cast hle) hN₂⟩

private lemma sixty_k_grid {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ j : ℕ, kBody φ = 1 + 3 * j ∧
      (kBody φ : ℝ) * (90 - φ) ≤ 90 * (j : ℝ) := by
  obtain ⟨hk, hmod, hsize, _⟩ := sixty_k_spec hφ hφ'
  let j := kBody φ / 3
  have heq : kBody φ = 1 + 3 * j := by
    unfold j
    omega
  have heq' : (kBody φ : ℝ) = 1 + 3 * (j : ℝ) := by exact_mod_cast heq
  have hl := (div_le_iff₀ (by linarith : 0 < φ - 60)).mp hsize
  exact ⟨j, heq, by nlinarith⟩

private lemma sixty_k_numerical {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) :
    (φ - 60) / (3 * (q : ℝ)) ≤ 90 / ((q : ℝ) * (kBody φ : ℝ)) := by
  obtain ⟨hk, _, _, hku⟩ := sixty_k_spec hφ hφ'
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hk' : 0 < (kBody φ : ℝ) := by exact_mod_cast hk
  have hε : 0 < φ - 60 := by linarith
  have haux : (kBody φ : ℝ) - 3 < 30 / (φ - 60) := by linarith
  have hprod := (lt_div_iff₀ hε).mp haux
  have hbound : (φ - 60) * (kBody φ : ℝ) ≤ 270 := by nlinarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_left hbound hq'.le]

private lemma sixty_degenerate_numerical {φ : ℝ} (hφ : 60 < φ)
    {q N : ℕ} (hq : 2 ≤ q) (hN : 0 < N)
    (hsize : (N : ℝ) < 30 * (q : ℝ) / (φ - 60) + 3) :
    3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) < 90 / (N : ℝ) := by
  have hε : 0 < φ - 60 := by linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hh : (N : ℝ) - 3 < 30 * (q : ℝ) / (φ - 60) := by linarith
  have hh' := (lt_div_iff₀ hε).mp hh
  apply (div_lt_div_iff₀ (by positivity) hN').mpr
  nlinarith

end Arithmetic

section Crosses

private noncomputable def sixtyRays (a : Fin 4 → ℝ) : Finset (Euc 2) :=
  Finset.univ.image fun i => unitVecDeg (a i)

private noncomputable def sixtyCross (x : ℝ) : Finset (Euc 2) :=
  sixtyRays fun i => x + 90 * (i : ℝ)

private lemma sixty_period (x : ℝ) (n : ℤ) :
    unitVecDeg (x + 360 * (n : ℝ)) = unitVecDeg x := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul, mul_comm] using hp.zsmul n x

private lemma sixty_opposite (x : ℝ) :
    unitVecDeg (x + 180) = -unitVecDeg x := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]

private lemma sixty_angle_ne {x y : ℝ} (hxy : x < y) (h : y < x + 360) :
    unitVecDeg x ≠ unitVecDeg y := by
  intro he
  have hc : Real.cos (degToRad (y - x)) = 1 := by
    rw [← unitVecDeg_inner, he, unitVecDeg_inner, sub_self]
    simp [degToRad]
  have hp : 0 < degToRad (y - x) / 2 := by
    unfold degToRad
    have : 0 < y - x := by linarith
    positivity
  have hlt : degToRad (y - x) / 2 < Real.pi := by
    have hh : y - x < 360 := by linarith
    have hmul := mul_lt_mul_of_pos_right hh (show 0 < Real.pi / 180 by positivity)
    unfold degToRad
    linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hp hlt
  have ht := Real.cos_two_mul (degToRad (y - x) / 2)
  rw [show 2 * (degToRad (y - x) / 2) = degToRad (y - x) by ring, hc] at ht
  nlinarith [Real.sin_sq_add_cos_sq (degToRad (y - x) / 2), sq_pos_of_pos hs]

private lemma sixty_mod_four (n : ℤ) :
    ∃ i : Fin 4, ∃ t : ℤ, (n : ℝ) = (i : ℝ) + 4 * (t : ℝ) := by
  let i : Fin 4 := ⟨(n % 4).toNat, by omega⟩
  refine ⟨i, n / 4, ?_⟩
  have h : n = (i.val : ℤ) + 4 * (n / 4) := by
    unfold i
    simp only
    omega
  exact_mod_cast h

private lemma sixty_cross_mem (x : ℝ) (n : ℤ) :
    unitVecDeg (x + 90 * (n : ℝ)) ∈ sixtyCross x := by
  obtain ⟨i, t, ht⟩ := sixty_mod_four n
  unfold sixtyCross sixtyRays
  apply Finset.mem_image.mpr
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [ht, show x + 90 * ((i : ℝ) + 4 * (t : ℝ)) =
    x + 90 * (i : ℝ) + 360 * (t : ℝ) by ring, sixty_period]

private lemma sixty_next (x s : ℝ) :
    ∃ n : ℤ, s < x + 90 * (n : ℝ) ∧ x + 90 * (n : ℝ) ≤ s + 90 := by
  let a := (s - x) / 90
  refine ⟨⌊a⌋ + 1, ?_, ?_⟩
  · push_cast
    have hh := Int.lt_floor_add_one a
    unfold a at hh
    linarith
  · push_cast
    have hh := Int.floor_le a
    unfold a at hh
    linarith

private lemma sixty_rays_unit (a : Fin 4 → ℝ) :
    ∀ u ∈ sixtyRays a, ‖u‖ = 1 := by
  intro u hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  exact unitVecDeg_norm _

private lemma sixty_rays_card {a : Fin 4 → ℝ} {x e : ℝ}
    (he : e < 40) (ha : ∀ i : Fin 4, |a i - (x + 90 * (i : ℝ))| < e) :
    (sixtyRays a).card = 4 := by
  have hlt : ∀ i j : Fin 4, i < j → unitVecDeg (a i) ≠ unitVecDeg (a j) := by
    intro i j hij
    have hi := abs_lt.mp (ha i)
    have hj := abs_lt.mp (ha j)
    have h₁ : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val by omega)
    have h₂ : (j : ℝ) ≤ 3 := by exact_mod_cast (show j.val ≤ 3 by omega)
    have h₃ : 0 ≤ (i : ℝ) := by positivity
    apply sixty_angle_ne <;> linarith
  have hinj : Function.Injective (fun i : Fin 4 => unitVecDeg (a i)) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (hlt i j h hij)
    · exact h
    · exact False.elim (hlt j i h hij.symm)
  unfold sixtyRays
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma sixty_cross_legal {C : Set (Euc 2)} {x : ℝ}
    (h : IlluminatesSet C (sixtyCross x) (frontier C)) :
    IsFourUnitIllumAntipodal C (sixtyCross x) := by
  refine ⟨?_, sixty_rays_unit _, h, ?_⟩
  · apply sixty_rays_card (x := x) (e := 1) (by norm_num)
    intro i
    simp
  · intro u hu
    unfold sixtyCross sixtyRays at hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    rw [← sixty_opposite]
    have hh := sixty_cross_mem x ((i.val : ℤ) + 2)
    push_cast at hh
    rw [show x + 90 * (i : ℝ) + 180 = x + 90 * ((i : ℝ) + 2) by ring]
    exact hh

private lemma sixty_cross_gap_ordered {x y g : ℝ}
    (hxy : x + g ≤ y) (hyx : y + g ≤ x + 90) :
    circularGapDeg (sixtyCross x ∪ sixtyCross y) ≤ 90 - g := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero _⟩
  · rintro b ⟨_, _, s, hs⟩
    by_contra! hb
    obtain ⟨n, hn, hn'⟩ := sixty_next x s
    rw [Set.disjoint_left] at hs
    by_cases h : x + 90 * (n : ℝ) < s + b
    · exact hs (Finset.mem_union_left _ (sixty_cross_mem x n))
        ⟨_, ⟨hn, h⟩, rfl⟩
    · have h₁ : s < y + 90 * ((n - 1 : ℤ) : ℝ) := by
        push_cast
        linarith
      have h₂ : y + 90 * ((n - 1 : ℤ) : ℝ) < s + b := by
        push_cast
        linarith
      exact hs (Finset.mem_union_right _ (sixty_cross_mem y (n - 1)))
        ⟨_, ⟨h₁, h₂⟩, rfl⟩

private lemma sixty_near_gap {x e : ℝ} {a : Fin 4 → ℝ}
    (ha : ∀ i : Fin 4, |a i - (x + 90 * (i : ℝ))| < e) :
    circularGapDeg (sixtyRays a) ≤ 90 + 2 * e := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero _⟩
  · rintro b ⟨_, _, s, hs⟩
    by_contra! hb
    obtain ⟨n, hn, hn'⟩ := sixty_next x (s + e)
    obtain ⟨i, t, ht⟩ := sixty_mod_four n
    have hi := abs_lt.mp (ha i)
    rw [ht] at hn hn'
    rw [Set.disjoint_left] at hs
    have hm : unitVecDeg (a i) ∈ sixtyRays a :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    apply hs hm
    exact ⟨a i + 360 * (t : ℝ), ⟨by linarith, by linarith⟩,
      (sixty_period _ _).symm⟩

private lemma sixty_approx_body {C : Set (Euc 2)} (hC : IsConvexBody C)
    {e : ℝ} (he : 0 < e) (he' : e < 40) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ circularGapDeg L ≤ 90 + 2 * e := by
  obtain ⟨x, hx⟩ := planar_orthogonal_cross hC
  obtain ⟨a, δ, hδ, ha, hall⟩ := hx e he
  have hill := hall a (by intro i; simpa using hδ)
  exact ⟨sixtyRays a, ⟨(sixty_rays_card he' ha).le, sixty_rays_unit a, hill⟩,
    sixty_near_gap ha⟩

private lemma sixty_pad_four {C : Set (Euc 2)} {L : Finset (Euc 2)}
    (hL : IsFourUnitIllum C L) :
    ∃ L' : Finset (Euc 2), L ⊆ L' ∧ L'.card = 4 ∧ IsFourUnitIllum C L' := by
  have hpool : ∃ S : Finset (Euc 2), S.card = 5 ∧ ∀ u ∈ S, ‖u‖ = 1 := by
    let f : Fin 5 → Euc 2 := fun i => unitVecDeg (60 * (i : ℝ))
    have hinj : Function.Injective f := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exfalso
        have h1 : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show i.val + 1 ≤ j.val by omega)
        have h2 : (j : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
        have h3 : 0 ≤ (i : ℝ) := by positivity
        exact sixty_angle_ne (by linarith) (by linarith) hij
      · exact h
      · exfalso
        have h1 : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show j.val + 1 ≤ i.val by omega)
        have h2 : (i : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
        have h3 : 0 ≤ (j : ℝ) := by positivity
        exact sixty_angle_ne (by linarith) (by linarith) hij.symm
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro u hu; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact unitVecDeg_norm _
  obtain ⟨S, hScard, hSunit⟩ := hpool
  have hstep : ∀ k : ℕ, ∀ M : Finset (Euc 2),
      L ⊆ M → M.card + k = 4 → (∀ u ∈ M, ‖u‖ = 1) →
      ∃ L' : Finset (Euc 2), L ⊆ L' ∧ L'.card = 4 ∧ (∀ u ∈ L', ‖u‖ = 1) := by
    intro k
    induction k with
    | zero => intro M hLM hcard hMunit; exact ⟨M, hLM, by omega, hMunit⟩
    | succ k ih =>
      intro M hLM hcard hMunit
      have hne : (S \ M).Nonempty := by
        apply Finset.card_pos.mp
        have := Finset.card_sdiff_add_card_inter S M
        have hle : (S ∩ M).card ≤ M.card := Finset.card_le_card Finset.inter_subset_right
        omega
      obtain ⟨v, hv⟩ := hne
      obtain ⟨hvS, hvM⟩ := Finset.mem_sdiff.mp hv
      apply ih (insert v M) (hLM.trans (Finset.subset_insert v M))
      · rw [Finset.card_insert_of_notMem hvM]; omega
      · intro u hu
        rcases Finset.mem_insert.mp hu with rfl | huM
        · exact hSunit u hvS
        · exact hMunit u huM
  obtain ⟨L', hLL', hcard, hunit⟩ := hstep (4 - L.card) L (Finset.Subset.refl _) (by have := hL.1; omega) hL.2.1
  refine ⟨L', hLL', hcard, hcard.le, hunit, fun z hz => ?_⟩
  obtain ⟨u, hu, hi⟩ := hL.2.2 z hz
  exact ⟨u, hLL' hu, hi⟩

private lemma sixty_four_exists {C : Set (Euc 2)} (hC : IsConvexBody C) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L := by
  obtain ⟨L, hL, _⟩ := sixty_approx_body hC (e := 1) (by norm_num) (by norm_num)
  exact ⟨L, hL⟩

private lemma sixty_nonneg {V : Type} {G : SimpleGraph V} (he : HasEdge G)
    {φ : ℝ} (hbody : ∃ T : Set (Euc 2), IsConvexBody T ∧ HasMinLightAngle T φ) :
    0 ≤ deltaBodyAngle φ G := by
  by_contra! hneg
  let e := min 1 (-deltaBodyAngle φ G / 4)
  have he₁ : 0 < e := by
    unfold e
    exact lt_min (by norm_num) (by linarith)
  have he₂ : e < 40 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hw : sixtyWorks G IsFourUnitIllum φ (-2 * e) := by
    intro C hC
    choose L hL hg using fun u => sixty_approx_body (hC u).1 he₁ he₂
    refine ⟨L, hL, ?_⟩
    intro u v _
    have hm : L u ⊆ L u ∪ L v := Finset.subset_union_left
    exact (sixty_gap_mono hm).trans (by linarith [hg u])
  have hh : -2 * e ≤ deltaBodyAngle φ G := sixty_lower he hbody hw
  have hsmall : e ≤ -deltaBodyAngle φ G / 4 := min_le_right _ _
  linarith

end Crosses

section Graphs

private lemma sixty_color_by {V A : Type} [Fintype A] (G : SimpleGraph V)
    (f : V → A) (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    G.Colorable (Fintype.card A) := by
  refine ⟨⟨fun u => Fintype.equivFin A (f u), ?_⟩⟩
  intro u v huv
  change Fintype.equivFin A (f u) ≠ Fintype.equivFin A (f v)
  exact fun h => hf u v huv ((Fintype.equivFin A).injective h)

private lemma sixty_chromatic_le {V : Type} {G : SimpleGraph V} {q : ℕ}
    (hc : G.Colorable q) : finChromaticNumber G ≤ q := by
  unfold finChromaticNumber
  exact Nat.sInf_le hc

private lemma sixty_multipartite_edge {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) :
    HasEdge (completeMultipartiteGraph q m) := by
  refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩), ?_⟩
  change (⟨0, _⟩ : Fin q) ≠ ⟨1, _⟩
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma sixty_multipartite_color (q m : ℕ) :
    (completeMultipartiteGraph q m).Colorable q := by
  refine ⟨⟨Prod.fst, ?_⟩⟩
  intro u v huv
  exact huv

private lemma sixty_clique_edge {q : ℕ} (hq : 2 ≤ q) :
    HasEdge (⊤ : SimpleGraph (Fin q)) := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_⟩
  change (⟨0, _⟩ : Fin q) ≠ ⟨1, _⟩
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma sixty_clique_degenerate (q : ℕ) :
    IsDegenerate (⊤ : SimpleGraph (Fin q)) (q - 1) := by
  refine ⟨q, Equiv.refl _, ?_⟩
  intro i
  have hfilt : ∀ (p : Fin q → Prop) (inst : DecidablePred p), (∀ j, p j → j ≠ i) →
      (@Finset.filter _ p inst Finset.univ).card ≤ (Finset.univ.erase i).card := fun p inst hp =>
    Finset.card_le_card fun j hj =>
      Finset.mem_erase.mpr ⟨hp j ((@Finset.mem_filter _ _ inst _ _).mp hj).2, Finset.mem_univ _⟩
  exact (hfilt _ _ (fun j hj => hj.1.ne)).trans (by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin])

private lemma sixty_greedy {V : Type} {G : SimpleGraph V} {q N : ℕ}
    (hq : 2 ≤ q) (hd : IsDegenerate G (q - 1))
    (A : V → Finset (Fin N)) (hA : ∀ v, q ≤ (A v).card) :
    ∃ c : V → Fin N, (∀ v, c v ∈ A v) ∧ ∀ u v, G.Adj u v → c u ≠ c v := by
  obtain ⟨m, e, he⟩ := hd
  have hpartial : ∀ t : ℕ, ∃ c : Fin m → Option (Fin N),
      (∀ i : Fin m, i.val < t → ∃ a ∈ A (e i), c i = some a) ∧
      ∀ i j : Fin m, i.val < t → j.val < t → G.Adj (e i) (e j) → c i ≠ c j := by
    intro t
    induction t with
    | zero =>
      exact ⟨fun _ => none, by intro i hi; omega, by intro i j hi; omega⟩
    | succ t ih =>
      obtain ⟨c, hc, hproper⟩ := ih
      by_cases ht : t < m
      · let i : Fin m := ⟨t, ht⟩
        let B := Finset.univ.filter fun j : Fin m => j < i ∧ G.Adj (e j) (e i)
        have hB : B.card ≤ q - 1 := he i
        have hex : ∃ a ∈ A (e i), some a ∉ B.image c := by
          by_contra! h
          have hsub : (A (e i)).image some ⊆ B.image c := by
            intro x hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            exact h a ha
          have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
          rw [Finset.card_image_of_injective _ (fun _ _ h => Option.some.inj h)] at hcard
          have := hA (e i)
          omega
        obtain ⟨a, ha, hnot⟩ := hex
        let d := Function.update c i (some a)
        have hd₁ : d i = some a := by simp [d]
        have hd₂ : ∀ j, j ≠ i → d j = c j := by
          intro j hj
          simp [d, hj]
        have hnew : ∀ j : Fin m, j.val < t → G.Adj (e j) (e i) → d j ≠ d i := by
          intro j hj hji
          have hne : j ≠ i := by
            intro h
            subst j
            exact (lt_irrefl t) hj
          rw [hd₂ j hne, hd₁]
          intro heq
          apply hnot
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hj, hji⟩, heq⟩
        refine ⟨d, ?_, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · subst j
            exact ⟨a, ha, hd₁⟩
          · have hj' : j.val < t := by
              have hne : j.val ≠ t := fun h => hji (Fin.ext h)
              omega
            rw [hd₂ j hji]
            exact hc j hj'
        · intro j k hj hk hjk
          by_cases hji : j = i
          · subst j
            have hki : k ≠ i := fun h => hjk.ne (congrArg e h.symm)
            have hk' : k.val < t := by
              have hne : k.val ≠ t := fun h => hki (Fin.ext h)
              omega
            exact (hnew k hk' hjk.symm).symm
          · have hj' : j.val < t := by
              have hne : j.val ≠ t := fun h => hji (Fin.ext h)
              omega
            by_cases hki : k = i
            · subst k
              exact hnew j hj' hjk
            · have hk' : k.val < t := by
                have hne : k.val ≠ t := fun h => hki (Fin.ext h)
                omega
              rw [hd₂ j hji, hd₂ k hki]
              exact hproper j k hj' hk' hjk
      · exact ⟨c, fun i _ => hc i (by omega),
          fun i j _ _ hij => hproper i j (by omega) (by omega) hij⟩
  obtain ⟨c, hc, hp⟩ := hpartial m
  choose a ha heq using fun i => hc i i.isLt
  refine ⟨fun v => a (e.symm v), ?_, ?_⟩
  · intro v
    simpa using ha (e.symm v)
  · intro u v huv h
    have h' : G.Adj (e (e.symm u)) (e (e.symm v)) := by simpa using huv
    apply hp _ _ (e.symm u).isLt (e.symm v).isLt h'
    rw [heq, heq]
    exact congrArg some h

end Graphs

section Grid

private def sixtySector (C : Set (Euc 2)) (z : Euc 2) (t : ℝ) : Prop :=
  ∀ s : ℝ, t < s → s < t + 90 →
    ∀ y ∈ C, y ≠ z → 0 < inner ℝ (unitVecDeg s) (y - z)

private lemma sixty_dot_pos {x y : ℝ} (h₁ : -90 < x - y) (h₂ : x - y < 90) :
    0 < inner ℝ (unitVecDeg x) (unitVecDeg y) := by
  rw [unitVecDeg_inner]
  apply Real.cos_pos_of_mem_Ioo
  have hp : 0 < Real.pi / 180 := by positivity
  unfold degToRad
  constructor
  · linarith [mul_lt_mul_of_pos_right h₁ hp]
  · linarith [mul_lt_mul_of_pos_right h₂ hp]

private lemma sixty_axes (t : ℝ) (d : Euc 2) :
    ∃ a b : ℝ, d = a • unitVecDeg t + b • unitVecDeg (t + 90) := by
  refine ⟨d 0 * Real.cos (degToRad t) + d 1 * Real.sin (degToRad t),
    -d 0 * Real.sin (degToRad t) + d 1 * Real.cos (degToRad t), ?_⟩
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_90, Real.cos_add, Real.sin_add,
      smul_eq_mul]
  · linear_combination -(d 0) * Real.sin_sq_add_cos_sq (degToRad t)
  · linear_combination -(d 1) * Real.sin_sq_add_cos_sq (degToRad t)

private lemma sixty_coefficients {a b c d U V : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hw : a * U + b * V < 0) (hV : 0 ≤ V)
    (hy : c * U + d * V ≤ 0) (horder : c * b ≤ d * a) :
    0 ≤ c ∧ 0 ≤ d := by
  have hc : 0 ≤ c := by
    by_contra! hn
    have h₁ := mul_pos_of_neg_of_neg hn hw
    have h₂ := mul_nonneg (sub_nonneg.mpr horder) hV
    have h₃ := mul_nonpos_of_nonneg_of_nonpos ha.le hy
    linarith only [h₁, h₂, h₃]
  have hd : 0 ≤ d := by
    by_contra! hn
    have h₁ := mul_nonneg hc hb.le
    have h₂ := mul_neg_of_neg_of_pos hn ha
    linarith
  exact ⟨hc, hd⟩

set_option maxHeartbeats 600000 in
private lemma sixty_sector_from_axes {C : Set (Euc 2)} {z : Euc 2}
    (hC : IsConvexBody C) (hz : z ∈ frontier C)
    {s t : ℝ} (hs : t < s) (hs' : s < t + 90)
    (hw : Illuminates C (unitVecDeg s) z)
    (hu : ¬ Illuminates C (unitVecDeg t) z)
    (hv : ¬ Illuminates C (unitVecDeg (t + 90)) z) :
    sixtySector C z t := by
  let u := unitVecDeg t
  let v := unitVecDeg (t + 90)
  let w := unitVecDeg s
  have huu : inner ℝ u u = 1 := by
    unfold u
    rw [unitVecDeg_inner, sub_self]
    simp [degToRad]
  have hvv : inner ℝ v v = 1 := by
    unfold v
    rw [unitVecDeg_inner, sub_self]
    simp [degToRad]
  have huv : inner ℝ u v = 0 := by
    unfold u v
    rw [unitVecDeg_inner, show t - (t + 90) = -(90 : ℝ) by ring]
    have hneg : degToRad (-90) = -(Real.pi / 2) := by
      unfold degToRad
      ring
    rw [hneg, Real.cos_neg, Real.cos_pi_div_two]
  have hvu : inner ℝ v u = 0 := by
    unfold u v
    rw [unitVecDeg_inner, show t + 90 - t = (90 : ℝ) by ring,
      degToRad_90, Real.cos_pi_div_two]
  obtain ⟨a, b, hab⟩ := sixty_axes t w
  change w = a • u + b • v at hab
  have ha : 0 < a := by
    have h : 0 < inner ℝ u w := sixty_dot_pos (by linarith) (by linarith)
    rw [hab, inner_add_right, inner_smul_right, inner_smul_right, huu, huv] at h
    simpa using h
  have hb : 0 < b := by
    have h : 0 < inner ℝ v w := sixty_dot_pos (by linarith) (by linarith)
    rw [hab, inner_add_right, inner_smul_right, inner_smul_right, hvu, hvv] at h
    simpa using h
  have hnormal : ∀ r : ℝ, ¬ Illuminates C (unitVecDeg r) z →
      ∃ N : Euc 2 →ₗ[ℝ] ℝ, IsOutwardNormal C z N ∧
        0 ≤ N (unitVecDeg r) ∧ N w < 0 := by
    intro r hr
    have hne : unitVecDeg r ≠ 0 := by
      intro h
      have hh := unitVecDeg_norm r
      rw [h, norm_zero] at hh
      norm_num at hh
    rw [illuminates_iff_forall_outwardNormal_neg hC hz hne] at hr
    push Not at hr
    obtain ⟨N, hN, hn⟩ := hr
    exact ⟨N, hN, hn,
      (illuminates_iff_forall_outwardNormal_neg hC hz hw.1).mp hw N hN⟩
  obtain ⟨N, hN, hNu, hNw⟩ := hnormal t hu
  obtain ⟨M, hM, hMv, hMw⟩ := hnormal (t + 90) hv
  change 0 ≤ N u at hNu
  change 0 ≤ M v at hMv
  rw [hab, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hNw hMw
  intro r hr hr' y hy hyz
  obtain ⟨c, d, hcd⟩ := sixty_axes t (y - z)
  change y - z = c • u + d • v at hcd
  have hNy : N (y - z) ≤ 0 := by
    rw [map_sub]
    exact sub_nonpos.mpr (hN.2.2 y hy)
  have hMy : M (y - z) ≤ 0 := by
    rw [map_sub]
    exact sub_nonpos.mpr (hM.2.2 y hy)
  rw [hcd, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hNy hMy
  have hpos : 0 ≤ c ∧ 0 ≤ d := by
    rcases le_total (c * b) (d * a) with h | h
    · exact sixty_coefficients ha hb hMw hMv hMy h
    · have hh := sixty_coefficients (a := b) (b := a) (c := d) (d := c)
        (U := N v) (V := N u) hb ha (by linarith) hNu (by linarith) h
      exact ⟨hh.2, hh.1⟩
  have hru : 0 < inner ℝ (unitVecDeg r) u :=
    sixty_dot_pos (by linarith) (by linarith)
  have hrv : 0 < inner ℝ (unitVecDeg r) v :=
    sixty_dot_pos (by linarith) (by linarith)
  rw [hcd, inner_add_right, inner_smul_right, inner_smul_right]
  rcases hpos.1.eq_or_lt with hc | hc
  · have hd : 0 < d := by
      refine lt_of_le_of_ne hpos.2 ?_
      intro heq
      apply hyz
      apply sub_eq_zero.mp
      rw [hcd, ← hc, ← heq, zero_smul, zero_smul, add_zero]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hpos.1 hru.le) (mul_pos hd hrv)
  · exact add_pos_of_pos_of_nonneg (mul_pos hc hru) (mul_nonneg hpos.2 hrv.le)

private lemma sixty_cross_failure {C : Set (Euc 2)} {z : Euc 2}
    (hC : IsConvexBody C) (hz : z ∈ frontier C)
    {a φ x : ℝ} (hφ : 60 < φ)
    (ha : openArcDeg a φ ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z})
    (hbad : ∀ u ∈ sixtyCross x, ¬ Illuminates C u z) :
    ∃ n : ℤ, a - (90 - φ) ≤ x + 90 * (n : ℝ) ∧
      x + 90 * (n : ℝ) ≤ a ∧ sixtySector C z (x + 90 * (n : ℝ)) := by
  obtain ⟨n, hn, hn'⟩ := sixty_next x a
  have hmiss : ∀ k : ℤ, ¬ Illuminates C (unitVecDeg (x + 90 * (k : ℝ))) z :=
    fun k => hbad _ (sixty_cross_mem x k)
  have hright : a + φ ≤ x + 90 * (n : ℝ) := by
    by_contra! h
    exact hmiss n (ha ⟨_, ⟨hn, h⟩, rfl⟩).2
  have heq : x + 90 * ((n - 1 : ℤ) : ℝ) + 90 = x + 90 * (n : ℝ) := by
    push_cast
    ring
  refine ⟨n - 1, by linarith, by linarith, ?_⟩
  apply sixty_sector_from_axes hC hz (s := a + φ / 2)
  · linarith
  · linarith
  · exact (ha ⟨a + φ / 2, ⟨by linarith, by linarith⟩, rfl⟩).2
  · exact hmiss _
  · rw [heq]
    exact hmiss n

private lemma sixty_sector_shift {C : Set (Euc 2)} {z : Euc 2} {t : ℝ}
    (h : sixtySector C z t) (n : ℤ) :
    sixtySector C z (t + 360 * (n : ℝ)) := by
  intro s hs hs' y hy hyz
  have hh := h (s - 360 * (n : ℝ)) (by linarith) (by linarith) y hy hyz
  have heq : unitVecDeg (s - 360 * (n : ℝ)) = unitVecDeg s := by
    have hp := sixty_period (s - 360 * (n : ℝ)) n
    rw [sub_add_cancel] at hp
    exact hp.symm
  rwa [heq] at hh

private lemma sixty_sector_unique {C : Set (Euc 2)} {z y : Euc 2} {t p : ℝ}
    (hz : z ∈ C) (hy : y ∈ C)
    (ht : sixtySector C z t) (hp : sixtySector C y p)
    (h₁ : t < p + 90) (h₂ : p < t + 90) :
    z = y := by
  by_contra hne
  let s := (t + p + 90) / 2
  have hleft := ht s (by unfold s; linarith) (by unfold s; linarith) y hy (Ne.symm hne)
  have hright := hp s (by unfold s; linarith) (by unfold s; linarith) z hz hne
  rw [inner_sub_right] at hleft hright
  linarith

set_option maxHeartbeats 500000 in
private lemma sixty_sector_cover {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z₀ : Euc 2} (hz₀ : z₀ ∈ frontier C) {t : ℝ}
    (ht : sixtySector C z₀ t) :
    ∃ z₁ ∈ frontier C, ∃ z₂ ∈ frontier C,
      ∀ z ∈ frontier C, ∀ p : ℝ, sixtySector C z p →
        (∃ n : ℤ, p + 90 * (n : ℝ) = t) ∨ z = z₀ ∨ z = z₁ ∨ z = z₂ := by
  have hbin : ∀ a : ℝ, ∃ y ∈ frontier C,
      ∀ z ∈ frontier C, ∀ p : ℝ, a < p → p < a + 90 →
        sixtySector C z p → z = y := by
    intro a
    by_cases h : ∃ y ∈ frontier C, ∃ b : ℝ,
        a < b ∧ b < a + 90 ∧ sixtySector C y b
    · obtain ⟨y, hy, b, hb, hb', hsec⟩ := h
      refine ⟨y, hy, ?_⟩
      intro z hz p hp hp' hzp
      exact sixty_sector_unique (hC.frontier_subset hz) (hC.frontier_subset hy)
        hzp hsec (by linarith) (by linarith)
    · refine ⟨z₀, hz₀, ?_⟩
      intro z hz p hp hp' hzp
      exact False.elim (h ⟨z, hz, p, hp, hp', hzp⟩)
  obtain ⟨z₁, hz₁, hb₁⟩ := hbin (t + 90)
  obtain ⟨z₂, hz₂, hb₂⟩ := hbin (t + 180)
  refine ⟨z₁, hz₁, z₂, hz₂, ?_⟩
  intro z hz p hp
  let k : ℤ := ⌊(t - p) / 360⌋ + 1
  let u := p + 360 * (k : ℝ)
  have hu : t < u := by
    unfold u k
    push_cast
    linarith [Int.lt_floor_add_one ((t - p) / 360)]
  have hu' : u ≤ t + 360 := by
    unfold u k
    push_cast
    linarith [Int.floor_le ((t - p) / 360)]
  have hs : sixtySector C z u := sixty_sector_shift hp k
  have hsame : ∀ m : ℤ, u = t + 90 * (m : ℝ) →
      ∃ n : ℤ, p + 90 * (n : ℝ) = t := by
    intro m hm
    refine ⟨4 * k - m, ?_⟩
    push_cast
    unfold u at hm
    linarith
  rcases lt_trichotomy u (t + 90) with h | h | h
  · exact Or.inr (Or.inl (sixty_sector_unique (hC.frontier_subset hz)
      (hC.frontier_subset hz₀) hs ht h (by linarith)))
  · exact Or.inl (hsame 1 (by norm_num; linarith))
  rcases lt_trichotomy u (t + 180) with h' | h' | h'
  · exact Or.inr (Or.inr (Or.inl (hb₁ z hz u h (by linarith) hs)))
  · exact Or.inl (hsame 2 (by norm_num; linarith))
  rcases lt_trichotomy u (t + 270) with h'' | h'' | h''
  · exact Or.inr (Or.inr (Or.inr (hb₂ z hz u h' (by linarith) hs)))
  · exact Or.inl (hsame 3 (by norm_num; linarith))
  · have ht' : sixtySector C z₀ (t + 360) := by
      simpa using sixty_sector_shift ht 1
    exact Or.inr (Or.inl (sixty_sector_unique (hC.frontier_subset hz)
      (hC.frontier_subset hz₀) hs ht' (by linarith) (by linarith)))

set_option maxHeartbeats 500000 in
private lemma sixty_lattice_window {N j : ℕ} (hN : 0 < N)
    {r : ℝ} (hr : (N : ℝ) * r ≤ 90 * (j : ℝ)) (a b : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∃ S : Finset (Fin N), S.card ≤ j ∧
      ∀ x : ℝ, 0 < x → x < d → ∀ i : Fin N, ∀ n : ℤ,
        a - r ≤ x + b + (i : ℝ) * (90 / (N : ℝ)) + 90 * (n : ℝ) →
        x + b + (i : ℝ) * (90 / (N : ℝ)) + 90 * (n : ℝ) ≤ a →
        i ∈ S := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  let g := 90 / (N : ℝ)
  have hg : 0 < g := by unfold g; positivity
  have hNg : (N : ℝ) * g = 90 := by
    unfold g
    field_simp
  have hr' : r ≤ (j : ℝ) * g := by
    unfold g
    rw [← mul_div_assoc, le_div_iff₀ hNr]
    linarith
  let m : ℤ := ⌈(a - b) / g⌉ - 1
  have hm : (m : ℝ) * g < a - b := by
    have h1 := Int.ceil_lt_add_one ((a - b) / g)
    have h2 : (m : ℝ) < (a - b) / g := by unfold m; push_cast; linarith
    exact (lt_div_iff₀ hg).mp h2
  have hm' : a - b ≤ ((m : ℝ) + 1) * g := by
    have h1 := Int.le_ceil ((a - b) / g)
    have h2 : (a - b) / g ≤ (m : ℝ) + 1 := by unfold m; push_cast; linarith
    exact (div_le_iff₀ hg).mp h2
  let d := (a - b) - (m : ℝ) * g
  have hd : 0 < d := by unfold d; linarith
  let f : ℕ → Fin N := fun t =>
    ⟨((m - (t : ℤ)) % (N : ℤ)).toNat, by
      have hh := Int.emod_lt_of_pos (m - (t : ℤ)) (show 0 < (N : ℤ) by omega)
      omega⟩
  refine ⟨d, hd, (Finset.range j).image f,
    Finset.card_image_le.trans (by simp), ?_⟩
  intro x hx hx' i n hl hu
  let k : ℤ := (i.val : ℤ) + (N : ℤ) * n
  have heq : x + b + (i : ℝ) * (90 / (N : ℝ)) + 90 * (n : ℝ) =
      x + b + (k : ℝ) * g := by
    change x + b + (i : ℝ) * g + 90 * (n : ℝ) = _
    unfold k
    push_cast
    linear_combination -(n : ℝ) * hNg
  rw [heq] at hl hu
  have hk₁ : (k : ℝ) < (m : ℝ) + 1 := by
    by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hg.le]
  have hk₂ : (m : ℝ) - (j : ℝ) < (k : ℝ) := by
    by_contra! h
    unfold d at hx'
    have hh := mul_le_mul_of_nonneg_right h hg.le
    linarith
  have hk₁' : k < m + 1 := by exact_mod_cast hk₁
  have hk₂' : m - (j : ℤ) < k := by exact_mod_cast hk₂
  have hmod : k % (N : ℤ) = (i.val : ℤ) := by
    have hzero : ((N : ℤ) * n) % (N : ℤ) = 0 :=
      Int.emod_eq_zero_of_dvd (dvd_mul_right _ _)
    unfold k
    rw [Int.add_emod, hzero, add_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  refine Finset.mem_image.mpr
    ⟨(m - k).toNat, Finset.mem_range.mpr (by omega), ?_⟩
  apply Fin.ext
  change ((m - ((m - k).toNat : ℤ)) % (N : ℤ)).toNat = i.val
  rw [show m - ((m - k).toNat : ℤ) = k by omega, hmod]
  simp

private lemma sixty_grid_available {C : Set (Euc 2)} {φ : ℝ}
    (hC : IsConvexBody C) (hangle : HasMinLightAngle C φ)
    (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {N j : ℕ} (hN : 0 < N)
    (hr : (N : ℝ) * (90 - φ) ≤ 90 * (j : ℝ)) (b : ℝ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : ℝ, 0 < x → x < d →
      ∃ A : Finset (Fin N), N ≤ A.card + 3 * j ∧
        ∀ i ∈ A, IlluminatesSet C
          (sixtyCross (x + b + (i : ℝ) * (90 / (N : ℝ)))) (frontier C) := by
  by_cases hall : ∀ z ∈ frontier C, ∀ t : ℝ,
      ∃ u ∈ sixtyCross t, Illuminates C u z
  · refine ⟨1, by norm_num, ?_⟩
    intro x _ _
    refine ⟨Finset.univ, by simp, ?_⟩
    intro i _ z hz
    exact hall z hz _
  push Not at hall
  obtain ⟨z₀, hz₀, t₀, hbad₀⟩ := hall
  obtain ⟨a₀, ha₀⟩ := hangle z₀ hz₀
  obtain ⟨n₀, _, _, hsec₀⟩ := sixty_cross_failure hC hz₀ hφ ha₀ hbad₀
  let t := t₀ + 90 * (n₀ : ℝ)
  obtain ⟨z₁, hz₁, z₂, hz₂, hcover⟩ := sixty_sector_cover hC hz₀ hsec₀
  have hvertex : ∀ z ∈ frontier C,
      ∃ d : ℝ, 0 < d ∧ ∃ S : Finset (Fin N), S.card ≤ j ∧
        ∀ x : ℝ, 0 < x → x < d → ∀ i : Fin N,
          (∀ u ∈ sixtyCross (x + b + (i : ℝ) * (90 / (N : ℝ))),
            ¬ Illuminates C u z) → i ∈ S := by
    intro z hz
    obtain ⟨a, ha⟩ := hangle z hz
    obtain ⟨d, hd, S, hS, hw⟩ := sixty_lattice_window hN hr a b
    refine ⟨d, hd, S, hS, ?_⟩
    intro x hx hx' i hbad
    obtain ⟨n, hn, hn', _⟩ := sixty_cross_failure hC hz hφ ha hbad
    exact hw x hx hx' i n hn hn'
  obtain ⟨d₀, hd₀, S₀, hS₀, hw₀⟩ := hvertex z₀ hz₀
  obtain ⟨d₁, hd₁, S₁, hS₁, hw₁⟩ := hvertex z₁ hz₁
  obtain ⟨d₂, hd₂, S₂, hS₂, hw₂⟩ := hvertex z₂ hz₂
  obtain ⟨d₃, hd₃, S₃, hS₃, hw₃⟩ :=
    sixty_lattice_window (j := 0) (r := 0) hN (by simp) t b
  have hS₃' : S₃ = ∅ := Finset.card_eq_zero.mp (by omega)
  let B := S₀ ∪ S₁ ∪ S₂
  have hB : B.card ≤ 3 * j := by
    have h₁ := Finset.card_union_le S₀ S₁
    have h₂ := Finset.card_union_le (S₀ ∪ S₁) S₂
    unfold B
    omega
  refine ⟨min (min d₀ d₁) (min d₂ d₃),
    lt_min (lt_min hd₀ hd₁) (lt_min hd₂ hd₃), ?_⟩
  intro x hx hx'
  obtain ⟨hx₀₁, hx₂₃⟩ := lt_min_iff.mp hx'
  obtain ⟨hx₀, hx₁⟩ := lt_min_iff.mp hx₀₁
  obtain ⟨hx₂, hx₃⟩ := lt_min_iff.mp hx₂₃
  refine ⟨Finset.univ \ B, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),
      Finset.card_univ, Fintype.card_fin]
    omega
  · intro i hi z hz
    have hnot := (Finset.mem_sdiff.mp hi).2
    by_contra! hbad
    obtain ⟨a, ha⟩ := hangle z hz
    obtain ⟨n, _, _, hs⟩ := sixty_cross_failure hC hz hφ ha hbad
    rcases hcover z hz _ hs with h | h | h | h
    · obtain ⟨m, hm⟩ := h
      have heq : x + b + (i : ℝ) * (90 / (N : ℝ)) +
          90 * ((n + m : ℤ) : ℝ) = t := by
        push_cast
        unfold t
        linarith
      have hi' := hw₃ x hx hx₃ i (n + m) (by linarith) heq.le
      rw [hS₃'] at hi'
      exact Finset.notMem_empty _ hi'
    · subst z
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_left _
        (hw₀ x hx hx₀ i hbad)))
    · subst z
      exact hnot (Finset.mem_union_left _ (Finset.mem_union_right _
        (hw₁ x hx hx₁ i hbad)))
    · subst z
      exact hnot (Finset.mem_union_right _ (hw₂ x hx hx₂ i hbad))

private lemma sixty_common_small {V : Type} [Fintype V] (d : V → ℝ)
    (hd : ∀ v, 0 < d v) :
    ∃ x : ℝ, 0 < x ∧ ∀ v, x < d v := by
  have h : ∀ S : Finset V, ∃ x : ℝ, 0 < x ∧ ∀ v ∈ S, x < d v := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | @insert a S _ ih =>
      obtain ⟨x, hx, hx'⟩ := ih
      refine ⟨min x (d a / 2), lt_min hx (by linarith [hd a]), ?_⟩
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hd v])
      · exact lt_of_le_of_lt (min_le_left _ _) (hx' v hv)
  obtain ⟨x, hx, hx'⟩ := h Finset.univ
  exact ⟨x, hx, fun v => hx' v (Finset.mem_univ _)⟩

private lemma sixty_grid_gap {N : ℕ} (hN : 0 < N) (x : ℝ)
    {i j : ℕ} (hi : i < N) (hj : j < N) (hne : i ≠ j) :
    circularGapDeg
      (sixtyCross (x + (i : ℝ) * (90 / (N : ℝ))) ∪
       sixtyCross (x + (j : ℝ) * (90 / (N : ℝ)))) ≤ 90 - 90 / (N : ℝ) := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hg : 0 < 90 / (N : ℝ) := by positivity
  have hfull : (N : ℝ) * (90 / (N : ℝ)) = 90 := by
    field_simp
  have hordered : ∀ a b : ℕ, a < b → b < N →
      circularGapDeg
        (sixtyCross (x + (a : ℝ) * (90 / (N : ℝ))) ∪
         sixtyCross (x + (b : ℝ) * (90 / (N : ℝ)))) ≤ 90 - 90 / (N : ℝ) := by
    intro a b hab hb
    have h₁ : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
    have h₂ : (b : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hb
    have h₃ : 0 ≤ (a : ℝ) * (90 / (N : ℝ)) := by positivity
    apply sixty_cross_gap_ordered
    · nlinarith [mul_le_mul_of_nonneg_right h₁ hg.le]
    · nlinarith [mul_le_mul_of_nonneg_right h₂ hg.le]
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered i j h hj
  · rw [Finset.union_comm]
    exact hordered j i h hi

private lemma sixty_color_grid {V : Type} [Fintype V] {G : SimpleGraph V}
    {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (hcol : G.Colorable q) :
    sixtyWorks G IsFourUnitIllumAntipodal φ (90 / ((q : ℝ) * (kBody φ : ℝ))) := by
  obtain ⟨c⟩ := hcol
  obtain ⟨j, hj, hr⟩ := sixty_k_grid hφ hφ'
  have hk : 0 < kBody φ := by omega
  have hq' : 0 < q := by omega
  let N := q * kBody φ
  have hN : 0 < N := Nat.mul_pos hq' hk
  let g := 90 / (N : ℝ)
  let b := fun v : V => ((c v).val : ℝ) * g
  intro C hC
  choose d hd hav using fun v =>
    sixty_grid_available (hC v).1 (hC v).2 hφ hφ' hk hr (b v)
  obtain ⟨x, hx, hx'⟩ := sixty_common_small d hd
  choose A hA hgood using fun v => hav v x hx (hx' v)
  have hne : ∀ v, (A v).Nonempty := by
    intro v
    apply Finset.card_pos.mp
    have := hA v
    omega
  choose i hi using hne
  let idx := fun v : V => (c v).val + q * (i v).val
  have hidx : ∀ v, idx v < N := by
    intro v
    have hc := (c v).isLt
    have hm := Nat.mul_le_mul_left q (show (i v).val + 1 ≤ kBody φ from (i v).isLt)
    unfold idx N
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  have hdiff : ∀ u v, G.Adj u v → idx u ≠ idx v := by
    intro u v huv heq
    have hc : c u ≠ c v := c.valid huv
    apply hc
    apply Fin.ext
    have hu := (c u).isLt
    have hv := (c v).isLt
    unfold idx at heq
    rcases lt_trichotomy (i u).val (i v).val with h | h | h
    · have hm := Nat.mul_le_mul_left q (show (i u).val + 1 ≤ (i v).val from h)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
    · rw [h] at heq
      omega
    · have hm := Nat.mul_le_mul_left q (show (i v).val + 1 ≤ (i u).val from h)
      rw [Nat.mul_add, Nat.mul_one] at hm
      omega
  have hangle : ∀ v, x + b v + (i v : ℝ) * (90 / (kBody φ : ℝ)) =
      x + (idx v : ℝ) * (90 / (N : ℝ)) := by
    intro v
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hq'
    have hkR : 0 < (kBody φ : ℝ) := by exact_mod_cast hk
    unfold b g idx N
    push_cast
    field_simp
    <;> ring
  refine ⟨fun v => sixtyCross (x + (idx v : ℝ) * (90 / (N : ℝ))), ?_, ?_⟩
  · intro v
    apply sixty_cross_legal
    rw [← hangle v]
    exact hgood v (i v) (hi v)
  · intro u v huv
    have hh := sixty_grid_gap hN x (hidx u) (hidx v) (hdiff u v huv)
    simpa only [N, Nat.cast_mul] using hh

private lemma sixty_degenerate_grid {V : Type} [Fintype V] {G : SimpleGraph V}
    {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (hd : IsDegenerate G (q - 1)) :
    ∃ g : ℝ, 3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) < g ∧
      sixtyWorks G IsFourUnitIllumAntipodal φ g := by
  obtain ⟨j, N, hN, hl, hu⟩ :=
    sixty_grid_size (φ - 60) (by linarith) (by linarith) q (by omega)
  have hN' : 0 < N := by omega
  have hNr : (N : ℝ) = (q : ℝ) + 3 * (j : ℝ) := by exact_mod_cast hN
  have hr : (N : ℝ) * (90 - φ) ≤ 90 * (j : ℝ) := by
    have hh := (div_le_iff₀ (by linarith : 0 < φ - 60)).mp hl
    nlinarith
  refine ⟨90 / (N : ℝ), sixty_degenerate_numerical hφ hq hN' hu, ?_⟩
  intro C hC
  choose d hpos hav using fun v =>
    sixty_grid_available (hC v).1 (hC v).2 hφ hφ' hN' hr 0
  obtain ⟨x, hx, hx'⟩ := sixty_common_small d hpos
  choose A hA ha using fun v => hav v x hx (hx' v)
  have hcard : ∀ v, q ≤ (A v).card := by
    intro v
    have := hA v
    omega
  obtain ⟨c, hc, hp⟩ := sixty_greedy hq hd A hcard
  refine ⟨fun v => sixtyCross (x + (c v : ℝ) * (90 / (N : ℝ))), ?_, ?_⟩
  · intro v
    apply sixty_cross_legal
    simpa only [add_zero] using ha v (c v) (hc v)
  · intro u v huv
    exact sixty_grid_gap hN' x (c u).isLt (c v).isLt
      (fun h => hp u v huv (Fin.ext h))

end Grid

section TangentPoly

private lemma sixty_angle_eq_iff (a b : ℝ) :
    unitVecDeg a = unitVecDeg b ↔ ∃ k : ℤ, a - b = 360 * (k : ℝ) := by
  constructor
  · intro h
    have hi : inner ℝ (unitVecDeg a) (unitVecDeg b) = 1 := by
      rw [h, real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
    rw [unitVecDeg_inner, Real.cos_eq_one_iff] at hi
    obtain ⟨k, hk⟩ := hi
    refine ⟨k, ?_⟩
    unfold degToRad at hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hk ⊢
    linarith
  · rintro ⟨k, hk⟩
    have : a = b + 360 * (k : ℝ) := by linarith
    rw [this, sixty_period]

private lemma sixty_cos_neg_of_Ioo {θ : ℝ} (h₁ : 90 < θ) (h₂ : θ < 270) :
    Real.cos (degToRad θ) < 0 := by
  have h1 : degToRad θ - Real.pi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    unfold degToRad
    constructor <;> nlinarith [Real.pi_pos]
  have hcos : 0 < Real.cos (degToRad θ - Real.pi) := Real.cos_pos_of_mem_Ioo h1
  rw [Real.cos_sub_pi] at hcos
  linarith

private lemma sixty_Ioo_of_cos_neg {θ : ℝ} (h₀ : -90 < θ) (h₁ : θ < 270)
    (hcos : Real.cos (degToRad θ) < 0) :
    90 < θ := by
  by_contra! hle
  have hnn : 0 ≤ Real.cos (degToRad θ) := by
    apply Real.cos_nonneg_of_mem_Icc
    unfold degToRad
    constructor <;> nlinarith [Real.pi_pos]
  linarith

private lemma sixty_Ioo_of_cos_neg_full {θ : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < 360)
    (hcos : Real.cos (degToRad θ) < 0) :
    90 < θ ∧ θ < 270 := by
  constructor
  · by_contra! hle
    have hnn : 0 ≤ Real.cos (degToRad θ) := by
      apply Real.cos_nonneg_of_mem_Icc
      unfold degToRad
      constructor <;> nlinarith [Real.pi_pos]
    linarith
  · by_contra! hge
    have h2 : degToRad θ - 2 * Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      unfold degToRad
      constructor <;> nlinarith [Real.pi_pos]
    have hnn : 0 ≤ Real.cos (degToRad θ - 2 * Real.pi) := Real.cos_nonneg_of_mem_Icc h2
    rw [Real.cos_sub_two_pi] at hnn
    linarith

private def sixtyPoly {m : ℕ} (α : Fin m → ℝ) : Set (Euc 2) :=
  {x : Euc 2 | ∀ i : Fin m, inner ℝ x (unitVecDeg (α i)) ≤ 1}

private def sixtyNextIdx {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  if h : i.val + 1 < m then ⟨i.val + 1, h⟩ else ⟨0, hm⟩

private def sixtyNextAngle {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) (i : Fin m) : ℝ :=
  if h : i.val + 1 < m then α ⟨i.val + 1, h⟩ else α ⟨0, hm⟩ + 360

private lemma sixty_unitVec_nextAngle {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) (i : Fin m) :
    unitVecDeg (sixtyNextAngle hm α i) = unitVecDeg (α (sixtyNextIdx hm i)) := by
  unfold sixtyNextAngle sixtyNextIdx
  split_ifs with h
  · rfl
  · exact unitVecDeg_periodic _

private lemma sixtyPoly_convex {m : ℕ} (α : Fin m → ℝ) : Convex ℝ (sixtyPoly α) := by
  intro x hx y hy a b ha hb hab i
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  nlinarith [hx i, hy i]

private lemma sixtyPoly_closed {m : ℕ} (α : Fin m → ℝ) : IsClosed (sixtyPoly α) := by
  have heq : sixtyPoly α = ⋂ i : Fin m, {x : Euc 2 | inner ℝ x (unitVecDeg (α i)) ≤ 1} := by
    ext x; simp [sixtyPoly]
  rw [heq]
  exact isClosed_iInter fun i =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

private lemma sixtyPoly_open_subset {m : ℕ} (α : Fin m → ℝ) :
    {x : Euc 2 | ∀ i : Fin m, inner ℝ x (unitVecDeg (α i)) < 1} ⊆ interior (sixtyPoly α) := by
  have heq : {x : Euc 2 | ∀ i : Fin m, inner ℝ x (unitVecDeg (α i)) < 1} =
      ⋂ i : Fin m, {x : Euc 2 | inner ℝ x (unitVecDeg (α i)) < 1} := by
    ext x; simp
  rw [heq]
  apply interior_maximal
  · intro x hx i
    exact (Set.mem_iInter.mp hx i).le
  · exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_id.inner continuous_const) continuous_const

private lemma sixtyPoly_interior_lt {m : ℕ} {α : Fin m → ℝ} {x : Euc 2}
    (hx : x ∈ interior (sixtyPoly α)) (i : Fin m) :
    inner ℝ x (unitVecDeg (α i)) < 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hmem : x + (r / 2) • unitVecDeg (α i) ∈ sixtyPoly α := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), unitVecDeg_norm, mul_one]
    linarith
  have hle := hmem i
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unitVecDeg_norm] at hle
  simp only [conj_trivial, one_pow, mul_one] at hle
  linarith

private lemma sixtyPoly_zero_mem_interior {m : ℕ} (α : Fin m → ℝ) :
    (0 : Euc 2) ∈ interior (sixtyPoly α) :=
  sixtyPoly_open_subset α (fun i => by simp)

private lemma sixty_sector_bracket {m : ℕ} (hm : 0 < m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, hm⟩ + 360)
    (θ : ℝ) (hθ₁ : α ⟨0, hm⟩ ≤ θ) (hθ₂ : θ < α ⟨0, hm⟩ + 360) :
    ∃ i : Fin m, α i ≤ θ ∧ θ < sixtyNextAngle hm α i := by
  let S := Finset.univ.filter fun i : Fin m => α i ≤ θ
  have hne : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ₁⟩⟩
  let i := S.max' hne
  have hiS : i ∈ S := Finset.max'_mem S hne
  have hi_le : α i ≤ θ := (Finset.mem_filter.mp hiS).2
  refine ⟨i, hi_le, ?_⟩
  unfold sixtyNextAngle
  split_ifs with h
  · by_contra! hge
    have hmem : (⟨i.val + 1, h⟩ : Fin m) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
    have hmax := Finset.le_max' S _ hmem
    have : i.val + 1 ≤ i.val := hmax
    omega
  · exact hθ₂

private lemma sixtyPoly_isConvexBody {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180) :
    IsConvexBody (sixtyPoly α) := by
  have hm0 : 0 < m := by omega
  refine ⟨sixtyPoly_convex α, ?_, ⟨0, sixtyPoly_zero_mem_interior α⟩⟩
  let M : ℝ := Finset.univ.sup' ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    (fun i : Fin m => sixtyNextAngle hm0 α i - α i)
  have hMlt : M < 180 := (Finset.sup'_lt_iff _).mpr (fun i _ => hgap i)
  have hMpos : 0 < M := by
    have h0 : 0 < sixtyNextAngle hm0 α ⟨0, hm0⟩ - α ⟨0, hm0⟩ := by
      unfold sixtyNextAngle
      have h1 : 1 < m := by omega
      simp only [h1, ↓reduceDIte]
      linarith [hmono (show (⟨0, hm0⟩ : Fin m) < ⟨1, h1⟩ from by simp [Fin.lt_def])]
    exact lt_of_lt_of_le h0 (Finset.le_sup' (f := fun i : Fin m => sixtyNextAngle hm0 α i - α i)
      (Finset.mem_univ ⟨0, hm0⟩))
  let c : ℝ := Real.cos (degToRad (M / 2))
  have hc : 0 < c := by
    apply Real.cos_pos_of_mem_Ioo
    unfold degToRad
    constructor <;> nlinarith [Real.pi_pos]
  have hbdd : sixtyPoly α ⊆ Metric.closedBall (0 : Euc 2) (1 / c) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · rw [hx0, norm_zero]; positivity
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hunit : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hxn.le), inv_mul_cancel₀ hxn.ne']
    obtain ⟨θ₀, _, hθ₀⟩ := exists_angle_unitVecDeg hunit
    let k : ℤ := ⌊(θ₀ - α ⟨0, hm0⟩) / 360⌋
    let θ : ℝ := θ₀ - 360 * (k : ℝ)
    have hθ_eq : unitVecDeg θ = ‖x‖⁻¹ • x := by
      rw [hθ₀]
      have h1 := sixty_period θ k
      rw [show θ + 360 * (k : ℝ) = θ₀ by unfold θ; ring] at h1
      exact h1.symm
    have hθ₁ : α ⟨0, hm0⟩ ≤ θ := by
      unfold θ k; linarith [Int.floor_le ((θ₀ - α ⟨0, hm0⟩) / 360)]
    have hθ₂ : θ < α ⟨0, hm0⟩ + 360 := by
      unfold θ k; linarith [Int.lt_floor_add_one ((θ₀ - α ⟨0, hm0⟩) / 360)]
    obtain ⟨i, hi₁, hi₂⟩ := sixty_sector_bracket hm0 hmono hwrap θ hθ₁ hθ₂
    have hgi : sixtyNextAngle hm0 α i - α i ≤ M :=
      Finset.le_sup' (f := fun j : Fin m => sixtyNextAngle hm0 α j - α j) (Finset.mem_univ i)
    have hex : ∃ j : Fin m, c ≤ inner ℝ (‖x‖⁻¹ • x) (unitVecDeg (α j)) := by
      rw [← hθ_eq]
      rcases le_total (θ - α i) (sixtyNextAngle hm0 α i - θ) with hside | hside
      · refine ⟨i, ?_⟩
        rw [unitVecDeg_inner]
        have hrad : degToRad (θ - α i) ≤ degToRad (M / 2) := by
          unfold degToRad; nlinarith [Real.pi_pos]
        exact Real.antitoneOn_cos
          ⟨by unfold degToRad; nlinarith [Real.pi_pos], by unfold degToRad; nlinarith [Real.pi_pos]⟩
          ⟨by unfold degToRad; nlinarith [Real.pi_pos], by unfold degToRad; nlinarith [Real.pi_pos]⟩
          hrad
      · refine ⟨sixtyNextIdx hm0 i, ?_⟩
        rw [← sixty_unitVec_nextAngle hm0 α i, unitVecDeg_inner,
          show degToRad (θ - sixtyNextAngle hm0 α i) = -degToRad (sixtyNextAngle hm0 α i - θ) by
            unfold degToRad; ring,
          Real.cos_neg]
        have hrad : degToRad (sixtyNextAngle hm0 α i - θ) ≤ degToRad (M / 2) := by
          unfold degToRad; nlinarith [Real.pi_pos]
        exact Real.antitoneOn_cos
          ⟨by unfold degToRad; nlinarith [Real.pi_pos], by unfold degToRad; nlinarith [Real.pi_pos]⟩
          ⟨by unfold degToRad; nlinarith [Real.pi_pos], by unfold degToRad; nlinarith [Real.pi_pos]⟩
          hrad
    obtain ⟨j, hj⟩ := hex
    rw [inner_smul_left] at hj
    simp only [conj_trivial] at hj
    have hle1 : inner ℝ x (unitVecDeg (α j)) ≤ 1 := hx j
    have hmul : c * ‖x‖ ≤ inner ℝ x (unitVecDeg (α j)) := by
      have := mul_le_mul_of_nonneg_left hj hxn.le
      rwa [← mul_assoc, mul_inv_cancel₀ hxn.ne', one_mul, mul_comm] at this
    rw [le_div_iff₀ hc]
    linarith
  exact (isCompact_closedBall (0 : Euc 2) (1 / c)).of_isClosed_subset (sixtyPoly_closed α) hbdd

private lemma sixtyPoly_illuminates_iff {m : ℕ} {α : Fin m → ℝ} {z d : Euc 2}
    (hz : z ∈ sixtyPoly α) (hd : d ≠ 0) :
    Illuminates (sixtyPoly α) d z ↔
      ∀ i : Fin m, inner ℝ z (unitVecDeg (α i)) = 1 → inner ℝ d (unitVecDeg (α i)) < 0 := by
  constructor
  · rintro ⟨_, s, hs, hzs⟩ i hi
    have hlt := sixtyPoly_interior_lt hzs i
    rw [inner_add_left, inner_smul_left, hi] at hlt
    simp only [conj_trivial] at hlt
    nlinarith
  · intro hall
    have hstep : ∀ i : Fin m, ∃ t : ℝ, 0 < t ∧
        ∀ s : ℝ, 0 < s → s < t → inner ℝ (z + s • d) (unitVecDeg (α i)) < 1 := by
      intro i
      rcases (hz i).eq_or_lt with hi | hi
      · refine ⟨1, one_pos, fun s hs _ => ?_⟩
        rw [inner_add_left, inner_smul_left, hi]
        simp only [conj_trivial]
        nlinarith [hall i hi]
      · refine ⟨(1 - inner ℝ z (unitVecDeg (α i))) / (|inner ℝ d (unitVecDeg (α i))| + 1),
          div_pos (by linarith) (by positivity), fun s hs hst => ?_⟩
        rw [inner_add_left, inner_smul_left]
        simp only [conj_trivial]
        have h1 := (lt_div_iff₀ (by positivity : 0 < |inner ℝ d (unitVecDeg (α i))| + 1)).mp hst
        have h2 : s * inner ℝ d (unitVecDeg (α i)) ≤ s * |inner ℝ d (unitVecDeg (α i))| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hs.le
        nlinarith
    choose t ht hts using hstep
    obtain ⟨s, hs, hst⟩ := sixty_common_small t ht
    refine ⟨hd, s, hs, sixtyPoly_open_subset α (fun i => hts i s hs (hst i))⟩

private lemma sixtyPoly_not_in_gap {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (i k : Fin m) (hki : k ≠ i) (hkn : k ≠ sixtyNextIdx (by omega) i) (t : ℤ) :
    α k + 360 * (t : ℝ) < α i ∨ sixtyNextAngle (by omega) α i < α k + 360 * (t : ℝ) := by
  have hm0 : 0 < m := by omega
  have h0k : α ⟨0, hm0⟩ ≤ α k := hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le k.val))
  have hkm : α k ≤ α ⟨m - 1, by omega⟩ := hmono.monotone (by simp [Fin.le_def]; omega)
  have h0i : α ⟨0, hm0⟩ ≤ α i := hmono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  have him : α i ≤ α ⟨m - 1, by omega⟩ := hmono.monotone (by simp [Fin.le_def]; omega)
  unfold sixtyNextAngle
  unfold sixtyNextIdx at hkn
  split_ifs with h
  · simp only [h, ↓reduceDIte] at hkn
    by_cases ht0 : t = 0
    · subst ht0; simp only [Int.cast_zero, mul_zero, add_zero]
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · exact Or.inl (hmono hlt)
      · have hgt' : (⟨i.val + 1, h⟩ : Fin m) < k := by
          have : k.val ≠ i.val + 1 := fun heq => hkn (Fin.ext heq)
          have : i.val < k.val := hgt
          exact Fin.mk_lt_mk.mpr (by omega)
        exact Or.inr (hmono hgt')
    · rcases lt_or_gt_of_ne ht0 with htneg | htpos
      · have ht1 : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
        exact Or.inl (by linarith)
      · have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
        have hnext_le : α ⟨i.val + 1, h⟩ ≤ α ⟨m - 1, by omega⟩ :=
          hmono.monotone (by simp [Fin.le_def]; omega)
        exact Or.inr (by linarith)
  · simp only [h, ↓reduceDIte] at hkn
    have hilt : i.val < m := i.isLt
    have hi_last : i = ⟨m - 1, by omega⟩ := Fin.ext (by change i.val = m - 1; omega)
    by_cases ht0 : t = 0
    · subst ht0; simp only [Int.cast_zero, mul_zero, add_zero]
      have hlt : k < i := by
        rw [hi_last]
        have hklt : k.val < m := k.isLt
        have : k.val ≠ m - 1 := fun heq => hki (by rw [hi_last]; exact Fin.ext heq)
        exact Fin.mk_lt_mk.mpr (by omega)
      exact Or.inl (hmono hlt)
    · by_cases ht1 : t = 1
      · subst ht1; simp only [Int.cast_one, mul_one]
        have hgt : (⟨0, hm0⟩ : Fin m) < k := by
          have : k.val ≠ 0 := fun heq => hkn (Fin.ext heq)
          exact Fin.mk_lt_mk.mpr (by omega)
        exact Or.inr (by linarith [hmono hgt])
      · rcases lt_or_gt_of_ne ht0 with htneg | htpos
        · have htm : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
          exact Or.inl (by linarith)
        · have htp : 2 ≤ (t : ℝ) := by exact_mod_cast (show 2 ≤ t by omega)
          exact Or.inr (by linarith)

private lemma sixtyPoly_active_adjacent {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180)
    {z : Euc 2} (hz : z ∈ frontier (sixtyPoly α)) :
    ∃ i : Fin m, ∀ k : Fin m, inner ℝ z (unitVecDeg (α k)) = 1 →
      k = i ∨ k = sixtyNextIdx (by omega) i := by
  have hm0 : 0 < m := by omega
  have hbody := sixtyPoly_isConvexBody hm hmono hwrap hgap
  have hzP : z ∈ sixtyPoly α := hbody.frontier_subset hz
  have hz0 : z ≠ 0 := fun h => hz.2 (h ▸ sixtyPoly_zero_mem_interior α)
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hunit : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
  obtain ⟨θ₀, _, hθ₀⟩ := exists_angle_unitVecDeg hunit
  let q : ℤ := ⌊(θ₀ - α ⟨0, hm0⟩) / 360⌋
  let θ : ℝ := θ₀ - 360 * (q : ℝ)
  have hθ_eq : unitVecDeg θ = ‖z‖⁻¹ • z := by
    rw [hθ₀]
    have h1 := sixty_period θ q
    rw [show θ + 360 * (q : ℝ) = θ₀ by unfold θ; ring] at h1
    exact h1.symm
  have hz_eq : z = ‖z‖ • unitVecDeg θ := by
    rw [hθ_eq, smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
  have hθ₁ : α ⟨0, hm0⟩ ≤ θ := by
    unfold θ q; linarith [Int.floor_le ((θ₀ - α ⟨0, hm0⟩) / 360)]
  have hθ₂ : θ < α ⟨0, hm0⟩ + 360 := by
    unfold θ q; linarith [Int.lt_floor_add_one ((θ₀ - α ⟨0, hm0⟩) / 360)]
  obtain ⟨i, hi₁, hi₂⟩ := sixty_sector_bracket hm0 hmono hwrap θ hθ₁ hθ₂
  refine ⟨i, fun k hk => ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hki, hkn⟩ := hnot
  let t : ℤ := ⌈(θ - 180 - α k) / 360⌉
  let φ : ℝ := α k + 360 * (t : ℝ)
  have hφ_gt : θ - 180 < φ := by
    have h1 : (θ - 180 - α k) / 360 ≤ (t : ℝ) := Int.le_ceil _
    have h2 : θ - 180 ≤ φ := by unfold φ; linarith
    rcases h2.eq_or_lt with heq | hlt
    · exfalso
      rw [hz_eq, inner_smul_left, ← sixty_period (α k) t] at hk
      change ‖z‖ * inner ℝ (unitVecDeg θ) (unitVecDeg φ) = 1 at hk
      rw [unitVecDeg_inner, show θ - φ = 180 by linarith, degToRad_180, Real.cos_pi] at hk
      linarith
    · exact hlt
  have hφ_le : φ ≤ θ + 180 := by
    have h1 : (t : ℝ) < (θ - 180 - α k) / 360 + 1 := Int.ceil_lt_add_one _
    unfold φ; linarith
  have hgi := hgap i
  rcases sixtyPoly_not_in_gap hm hmono hwrap i k hki hkn t with hleft | hright
  · have hlt_cos : Real.cos (degToRad (θ - φ)) < Real.cos (degToRad (θ - α i)) := by
      apply Real.strictAntiOn_cos
      · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
      · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
      · unfold degToRad; nlinarith [Real.pi_pos]
    have hi_le : ‖z‖ * Real.cos (degToRad (θ - α i)) ≤ 1 := by
      have := hzP i
      rwa [hz_eq, inner_smul_left, unitVecDeg_inner] at this
    have hk_eq : ‖z‖ * Real.cos (degToRad (θ - φ)) = 1 := by
      rw [hz_eq, inner_smul_left, ← sixty_period (α k) t] at hk
      change ‖z‖ * inner ℝ (unitVecDeg θ) (unitVecDeg φ) = 1 at hk
      rwa [unitVecDeg_inner] at hk
    nlinarith
  · have hlt_cos : Real.cos (degToRad (φ - θ)) < Real.cos (degToRad (sixtyNextAngle hm0 α i - θ)) := by
      apply Real.strictAntiOn_cos
      · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
      · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
      · unfold degToRad; nlinarith [Real.pi_pos]
    have hn_le : ‖z‖ * Real.cos (degToRad (sixtyNextAngle hm0 α i - θ)) ≤ 1 := by
      have := hzP (sixtyNextIdx hm0 i)
      rw [← sixty_unitVec_nextAngle hm0 α i, hz_eq, inner_smul_left, unitVecDeg_inner,
        show degToRad (θ - sixtyNextAngle hm0 α i) = -degToRad (sixtyNextAngle hm0 α i - θ) by
          unfold degToRad; ring, Real.cos_neg] at this
      exact this
    have hk_eq : ‖z‖ * Real.cos (degToRad (φ - θ)) = 1 := by
      rw [hz_eq, inner_smul_left, ← sixty_period (α k) t] at hk
      change ‖z‖ * inner ℝ (unitVecDeg θ) (unitVecDeg φ) = 1 at hk
      rw [unitVecDeg_inner, show degToRad (θ - φ) = -degToRad (φ - θ) by unfold degToRad; ring,
        Real.cos_neg] at hk
      exact hk
    nlinarith

private noncomputable def sixtyVert {m : ℕ} (hm : 0 < m) (α : Fin m → ℝ) (i : Fin m) : Euc 2 :=
  (Real.cos (degToRad ((sixtyNextAngle hm α i - α i) / 2)))⁻¹ •
    unitVecDeg ((α i + sixtyNextAngle hm α i) / 2)

private lemma sixtyPoly_vert_mem {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180) (i : Fin m) :
    sixtyVert (by omega) α i ∈ frontier (sixtyPoly α) ∧
      inner ℝ (sixtyVert (by omega) α i) (unitVecDeg (α i)) = 1 ∧
      inner ℝ (sixtyVert (by omega) α i) (unitVecDeg (α (sixtyNextIdx (by omega) i))) = 1 := by
  have hm0 : 0 < m := by omega
  let μ := (α i + sixtyNextAngle hm0 α i) / 2
  let h := (sixtyNextAngle hm0 α i - α i) / 2
  have hh0 : 0 < h := by
    unfold h sixtyNextAngle
    split_ifs with hlt
    · linarith [hmono (show i < ⟨i.val + 1, hlt⟩ from Fin.mk_lt_mk.mpr (by omega))]
    · have := hmono.monotone (show i ≤ ⟨m - 1, by omega⟩ from by simp [Fin.le_def]; omega)
      linarith
  have hh90 : h < 90 := by unfold h; linarith [hgap i]
  have hcos_pos : 0 < Real.cos (degToRad h) := by
    apply Real.cos_pos_of_mem_Ioo
    unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
  have hvi : inner ℝ (sixtyVert hm0 α i) (unitVecDeg (α i)) = 1 := by
    unfold sixtyVert
    rw [inner_smul_left, unitVecDeg_inner]
    simp only [conj_trivial]
    have heq : (α i + sixtyNextAngle hm0 α i) / 2 - α i = h := by unfold h; ring
    rw [heq]
    exact inv_mul_cancel₀ hcos_pos.ne'
  have hvn : inner ℝ (sixtyVert hm0 α i) (unitVecDeg (α (sixtyNextIdx hm0 i))) = 1 := by
    rw [← sixty_unitVec_nextAngle hm0 α i]
    unfold sixtyVert
    rw [inner_smul_left, unitVecDeg_inner]
    simp only [conj_trivial]
    have heq : degToRad ((α i + sixtyNextAngle hm0 α i) / 2 - sixtyNextAngle hm0 α i) =
        -degToRad h := by unfold h degToRad; ring
    rw [heq, Real.cos_neg]
    exact inv_mul_cancel₀ hcos_pos.ne'
  have hvP : sixtyVert hm0 α i ∈ sixtyPoly α := by
    intro k
    by_cases hki : k = i
    · rw [hki, hvi]
    by_cases hkn : k = sixtyNextIdx hm0 i
    · rw [hkn, hvn]
    let t : ℤ := ⌈(μ - 180 - α k) / 360⌉
    let φ : ℝ := α k + 360 * (t : ℝ)
    have hφ₁ : μ - 180 ≤ φ := by
      have := Int.le_ceil ((μ - 180 - α k) / 360); unfold φ; linarith
    have hφ₂ : φ ≤ μ + 180 := by
      have := Int.ceil_lt_add_one ((μ - 180 - α k) / 360); unfold φ; linarith
    have hdist : h ≤ |μ - φ| := by
      rcases sixtyPoly_not_in_gap hm hmono hwrap i k hki hkn t with hl | hr
      · rw [abs_of_nonneg (by unfold μ h at *; linarith)]; unfold μ h; linarith
      · rw [abs_of_nonpos (by unfold μ h at *; linarith)]; unfold μ h; linarith
    have hle_cos : Real.cos (degToRad (μ - φ)) ≤ Real.cos (degToRad h) := by
      rw [← Real.cos_abs (degToRad (μ - φ))]
      have habs : |degToRad (μ - φ)| = degToRad |μ - φ| := by
        unfold degToRad
        rw [abs_mul, abs_of_pos (show 0 < Real.pi / 180 by positivity)]
      rw [habs]
      apply Real.antitoneOn_cos
      · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
      · unfold degToRad
        have : |μ - φ| ≤ 180 := abs_le.mpr ⟨by linarith, by linarith⟩
        constructor <;> nlinarith [Real.pi_pos, abs_nonneg (μ - φ)]
      · unfold degToRad; nlinarith [Real.pi_pos]
    rw [← sixty_period (α k) t]
    unfold sixtyVert
    rw [inner_smul_left, unitVecDeg_inner]
    simp only [conj_trivial]
    change (Real.cos (degToRad h))⁻¹ * Real.cos (degToRad (μ - φ)) ≤ 1
    have := mul_le_mul_of_nonneg_left hle_cos (inv_nonneg.mpr hcos_pos.le)
    rwa [inv_mul_cancel₀ hcos_pos.ne'] at this
  have hbody := sixtyPoly_isConvexBody hm hmono hwrap hgap
  refine ⟨?_, hvi, hvn⟩
  rw [hbody.frontier_eq_sdiff]
  refine ⟨hvP, fun hint => ?_⟩
  linarith [sixtyPoly_interior_lt hint i]

private lemma sixtyPoly_arc_illuminates {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180)
    {z : Euc 2} (hz : z ∈ frontier (sixtyPoly α))
    {i : Fin m} (hact : ∀ k : Fin m, inner ℝ z (unitVecDeg (α k)) = 1 →
      k = i ∨ k = sixtyNextIdx (by omega) i)
    {θ : ℝ} (hθ₁ : sixtyNextAngle (by omega) α i + 90 < θ) (hθ₂ : θ < α i + 270) :
    Illuminates (sixtyPoly α) (unitVecDeg θ) z := by
  have hm0 : 0 < m := by omega
  have hbody := sixtyPoly_isConvexBody hm hmono hwrap hgap
  have hne : unitVecDeg θ ≠ 0 := by
    intro h; have := unitVecDeg_norm θ; rw [h, norm_zero] at this; norm_num at this
  rw [sixtyPoly_illuminates_iff (hbody.frontier_subset hz) hne]
  intro k hk
  have hgi : 0 < sixtyNextAngle hm0 α i - α i := by
    unfold sixtyNextAngle
    split_ifs with hlt
    · linarith [hmono (show i < ⟨i.val + 1, hlt⟩ from Fin.mk_lt_mk.mpr (by omega))]
    · have := hmono.monotone (show i ≤ ⟨m - 1, by omega⟩ from by simp [Fin.le_def]; omega)
      linarith
  rcases hact k hk with rfl | rfl
  · rw [unitVecDeg_inner]
    exact sixty_cos_neg_of_Ioo (by linarith) (by linarith)
  · rw [← sixty_unitVec_nextAngle hm0 α i, unitVecDeg_inner]
    exact sixty_cos_neg_of_Ioo (by linarith) (by linarith)

private lemma sixtyPoly_hasMinLightAngle {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180)
    {φ : ℝ} (hφ : ∀ i : Fin m, φ ≤ 180 - (sixtyNextAngle (by omega) α i - α i)) :
    HasMinLightAngle (sixtyPoly α) φ := by
  intro z hz
  obtain ⟨i, hact⟩ := sixtyPoly_active_adjacent hm hmono hwrap hgap hz
  refine ⟨sixtyNextAngle (by omega) α i + 90, ?_⟩
  rintro u ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩
  exact ⟨unitVecDeg_norm θ, sixtyPoly_arc_illuminates hm hmono hwrap hgap hz hact hθ₁
    (by linarith [hφ i])⟩

private lemma sixtyPoly_illum_of_hits {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180)
    {L : Finset (Euc 2)}
    (hhits : ∀ i : Fin m, ∃ θ : ℝ,
      sixtyNextAngle (by omega) α i + 90 < θ ∧ θ < α i + 270 ∧ unitVecDeg θ ∈ L) :
    IlluminatesSet (sixtyPoly α) L (frontier (sixtyPoly α)) := by
  intro z hz
  obtain ⟨i, hact⟩ := sixtyPoly_active_adjacent hm hmono hwrap hgap hz
  obtain ⟨θ, hθ₁, hθ₂, hmem⟩ := hhits i
  exact ⟨unitVecDeg θ, hmem, sixtyPoly_arc_illuminates hm hmono hwrap hgap hz hact hθ₁ hθ₂⟩

private lemma sixtyPoly_must_hit_vertex_arc {m : ℕ} (hm : 3 ≤ m) {α : Fin m → ℝ}
    (hmono : StrictMono α) (hwrap : α ⟨m - 1, by omega⟩ < α ⟨0, by omega⟩ + 360)
    (hgap : ∀ i : Fin m, sixtyNextAngle (by omega) α i - α i < 180)
    {L : Finset (Euc 2)} (hLunit : ∀ u ∈ L, ‖u‖ = 1)
    (hLill : IlluminatesSet (sixtyPoly α) L (frontier (sixtyPoly α))) (i : Fin m) :
    ∃ θ : ℝ, sixtyNextAngle (by omega) α i + 90 < θ ∧ θ < α i + 270 ∧ unitVecDeg θ ∈ L := by
  have hm0 : 0 < m := by omega
  have hbody := sixtyPoly_isConvexBody hm hmono hwrap hgap
  obtain ⟨hvfr, hvi, hvn⟩ := sixtyPoly_vert_mem hm hmono hwrap hgap i
  obtain ⟨u, huL, huill⟩ := hLill _ hvfr
  have hneg := (sixtyPoly_illuminates_iff (hbody.frontier_subset hvfr) huill.1).mp huill
  have hi_neg : inner ℝ u (unitVecDeg (α i)) < 0 := hneg i hvi
  have hn_neg : inner ℝ u (unitVecDeg (α (sixtyNextIdx hm0 i))) < 0 := hneg (sixtyNextIdx hm0 i) hvn
  obtain ⟨θ₀, _, rfl⟩ := exists_angle_unitVecDeg (hLunit u huL)
  let k : ℤ := ⌊(θ₀ - α i) / 360⌋
  let θ : ℝ := θ₀ - 360 * (k : ℝ)
  have hθ_eq : unitVecDeg θ = unitVecDeg θ₀ := by
    have h1 := sixty_period θ k
    rw [show θ + 360 * (k : ℝ) = θ₀ by unfold θ; ring] at h1
    exact h1.symm
  have hθ₁ : α i ≤ θ := by unfold θ k; linarith [Int.floor_le ((θ₀ - α i) / 360)]
  have hθ₂ : θ < α i + 360 := by unfold θ k; linarith [Int.lt_floor_add_one ((θ₀ - α i) / 360)]
  rw [← hθ_eq, unitVecDeg_inner] at hi_neg
  obtain ⟨ha, hb⟩ := sixty_Ioo_of_cos_neg_full (by linarith) (by linarith) hi_neg
  rw [← hθ_eq, ← sixty_unitVec_nextAngle hm0 α i, unitVecDeg_inner] at hn_neg
  have hgi := hgap i
  have hgi0 : 0 < sixtyNextAngle hm0 α i - α i := by
    unfold sixtyNextAngle
    split_ifs with hlt
    · linarith [hmono (show i < ⟨i.val + 1, hlt⟩ from Fin.mk_lt_mk.mpr (by omega))]
    · have := hmono.monotone (show i ≤ ⟨m - 1, by omega⟩ from by simp [Fin.le_def]; omega)
      linarith
  have hc := sixty_Ioo_of_cos_neg (by linarith) (by linarith) hn_neg
  exact ⟨θ, by linarith, by linarith, hθ_eq ▸ huL⟩

end TangentPoly

section Obstructions

private def sixtyVacant (L : Finset (Euc 2)) (a b : ℝ) : Prop :=
  Disjoint (L : Set (Euc 2)) (openArcDeg a (b - a))

private lemma sixty_vacant_sub {L : Finset (Euc 2)} {a b s g : ℝ}
    (h : sixtyVacant L a b) (hs : a ≤ s) (hg : s + g ≤ b) :
    Disjoint (L : Set (Euc 2)) (openArcDeg s g) :=
  sixty_subarc h hs (by linarith)

private def sixtyFrame (L : Finset (Euc 2)) (ε : ℝ)
    (j : Fin 3) (x y z w : ℝ) : Prop :=
  x ≤ ε / 2 ∧ -ε / 2 ≤ z ∧
  sixtyVacant L (120 * (j : ℝ) + 60 + x) (120 * (j : ℝ) + 150 + y) ∧
  sixtyVacant L (120 * (j : ℝ) + 150 + y) (120 * (j : ℝ) + 240 + z) ∧
  sixtyVacant L (120 * (j : ℝ) + 240 + z) (120 * (j : ℝ) + 330 + w) ∧
  sixtyVacant L (120 * (j : ℝ) + 330 + w) (120 * (j : ℝ) + 420 + x)

private def sixtyFramed (C : Set (Euc 2)) (ε : ℝ) : Prop :=
  ∀ L : Finset (Euc 2), IsFourUnitIllum C L →
    ∃ (j : Fin 3) (x y z w : ℝ), sixtyFrame L ε j x y z w

private lemma sixty_gap_of_cyclic {n : ℕ} (hn : 0 < n) {L : Finset (Euc 2)} {g : ℝ}
    (a : Fin n → ℝ)
    (hmem : ∀ i : Fin n, unitVecDeg (a i) ∈ L)
    (hmono : Monotone a)
    (hwrap : a ⟨n - 1, by omega⟩ ≤ a ⟨0, hn⟩ + 360)
    (hstep : ∀ i : Fin n, sixtyNextAngle hn a i - a i ≤ g) :
    circularGapDeg L ≤ g := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero _⟩
  · rintro b ⟨_, _, s₀, hs₀⟩
    by_contra! hb
    let k : ℤ := ⌊(s₀ - a ⟨0, hn⟩) / 360⌋
    let s : ℝ := s₀ - 360 * (k : ℝ)
    have hs₁ : a ⟨0, hn⟩ ≤ s := by unfold s k; linarith [Int.floor_le ((s₀ - a ⟨0, hn⟩) / 360)]
    have hs₂ : s < a ⟨0, hn⟩ + 360 := by
      unfold s k; linarith [Int.lt_floor_add_one ((s₀ - a ⟨0, hn⟩) / 360)]
    let S := Finset.univ.filter fun i : Fin n => a i ≤ s
    have hne : S.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁⟩⟩
    let i := S.max' hne
    have hi_le : a i ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hi_lt : s < sixtyNextAngle hn a i := by
      unfold sixtyNextAngle
      split_ifs with h
      · by_contra! hge
        have hmax := Finset.le_max' S ⟨i.val + 1, h⟩
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
        have : i.val + 1 ≤ i.val := hmax
        omega
      · exact hs₂
    have hlt_b : sixtyNextAngle hn a i < s + b := by linarith [hstep i]
    rw [Set.disjoint_left] at hs₀
    apply hs₀ (sixty_unitVec_nextAngle hn a i ▸ hmem (sixtyNextIdx hn i))
    refine ⟨sixtyNextAngle hn a i + 360 * (k : ℝ), ⟨by unfold s at hi_lt; linarith,
      by unfold s at hlt_b; linarith⟩, ?_⟩
    rw [sixty_period]

private lemma sixty_vacant_of_cover {L : Finset (Euc 2)} {a₀ a₁ a₂ a₃ : ℝ}
    (h01 : a₀ ≤ a₁) (h12 : a₁ ≤ a₂) (h23 : a₂ ≤ a₃) (h30 : a₃ ≤ a₀ + 360)
    (hcov : ∀ u ∈ L, u = unitVecDeg a₀ ∨ u = unitVecDeg a₁ ∨
      u = unitVecDeg a₂ ∨ u = unitVecDeg a₃) :
    sixtyVacant L a₀ a₁ ∧ sixtyVacant L a₁ a₂ ∧
      sixtyVacant L a₂ a₃ ∧ sixtyVacant L a₃ (a₀ + 360) := by
  have helper : ∀ p q : ℝ, a₀ ≤ p → q ≤ a₀ + 360 →
      (∀ x ∈ ({a₀, a₁, a₂, a₃} : Set ℝ), x ≤ p ∨ q ≤ x) →
      sixtyVacant L p q := by
    intro p q hp hq hall
    rw [sixtyVacant, Set.disjoint_left]
    rintro u hu ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩
    have hθ₂' : θ < q := by linarith
    have hcase : ∀ x : ℝ, a₀ ≤ x → x ≤ a₀ + 360 → (x ≤ p ∨ q ≤ x) →
        unitVecDeg x = unitVecDeg θ → False := by
      intro x hx₁ hx₂ hxp heq
      obtain ⟨t, ht⟩ := (sixty_angle_eq_iff x θ).mp heq
      by_cases ht0 : t = 0
      · subst ht0; simp at ht; rcases hxp with h | h <;> linarith
      · rcases lt_or_gt_of_ne ht0 with hneg | hpos
        · have ht1 : (t : ℝ) ≤ -1 := by exact_mod_cast (show t ≤ -1 by omega)
          linarith
        · have ht1 : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
          linarith
    rcases hcov _ hu with h | h | h | h
    · exact hcase a₀ le_rfl (by linarith) (hall a₀ (by simp)) h.symm
    · exact hcase a₁ h01 (by linarith) (hall a₁ (by simp)) h.symm
    · exact hcase a₂ (by linarith) (by linarith) (hall a₂ (by simp)) h.symm
    · exact hcase a₃ (by linarith) h30 (hall a₃ (by simp)) h.symm
  refine ⟨helper a₀ a₁ le_rfl (by linarith) ?_,
    helper a₁ a₂ h01 (by linarith) ?_,
    helper a₂ a₃ (by linarith) h30 ?_,
    helper a₃ (a₀ + 360) (by linarith) le_rfl ?_⟩ <;>
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

private lemma sixty_framed_of_three_arcs {L : Finset (Euc 2)} {ε : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 30)
    (hcard : L.card ≤ 4) (hunit : ∀ u ∈ L, ‖u‖ = 1)
    {r₀ r₁ r₂ : ℝ}
    (h0 : -ε / 2 < r₀ ∧ r₀ < 60 + ε / 2 ∧ unitVecDeg r₀ ∈ L)
    (h1 : 120 - ε / 2 < r₁ ∧ r₁ < 180 + ε / 2 ∧ unitVecDeg r₁ ∈ L)
    (h2 : 240 - ε / 2 < r₂ ∧ r₂ < 300 + ε / 2 ∧ unitVecDeg r₂ ∈ L) :
    ∃ (j : Fin 3) (x y z w : ℝ), sixtyFrame L ε j x y z w := by
  have h01 : unitVecDeg r₀ ≠ unitVecDeg r₁ := sixty_angle_ne (by linarith) (by linarith)
  have h02 : unitVecDeg r₀ ≠ unitVecDeg r₂ := sixty_angle_ne (by linarith) (by linarith)
  have h12 : unitVecDeg r₁ ≠ unitVecDeg r₂ := sixty_angle_ne (by linarith) (by linarith)
  let T : Finset (Euc 2) := {unitVecDeg r₀, unitVecDeg r₁, unitVecDeg r₂}
  have hTsub : T ⊆ L := by
    intro u hu
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact h0.2.2
    · exact h1.2.2
    · exact h2.2.2
  have hTcard : T.card = 3 := by
    unfold T
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hex_r3 : ∃ r₃ : ℝ, r₀ ≤ r₃ ∧ r₃ < r₀ + 360 ∧
      ∀ u ∈ L, u = unitVecDeg r₀ ∨ u = unitVecDeg r₁ ∨
        u = unitVecDeg r₂ ∨ u = unitVecDeg r₃ := by
    by_cases hdiff : (L \ T).Nonempty
    · obtain ⟨w, hw⟩ := hdiff
      obtain ⟨hwL, hwT⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨θ₀, _, hθ₀⟩ := exists_angle_unitVecDeg (hunit w hwL)
      let k : ℤ := ⌊(θ₀ - r₀) / 360⌋
      let r₃ : ℝ := θ₀ - 360 * (k : ℝ)
      have hr₃_eq : unitVecDeg r₃ = w := by
        rw [hθ₀]
        have hh := sixty_period r₃ k
        rw [show r₃ + 360 * (k : ℝ) = θ₀ by unfold r₃; ring] at hh
        exact hh.symm
      have hLeq : insert w T = L := by
        apply Finset.eq_of_subset_of_card_le
        · exact Finset.insert_subset_iff.mpr ⟨hwL, hTsub⟩
        · rw [Finset.card_insert_of_notMem hwT, hTcard]; exact hcard
      refine ⟨r₃, by unfold r₃ k; linarith [Int.floor_le ((θ₀ - r₀) / 360)],
        by unfold r₃ k; linarith [Int.lt_floor_add_one ((θ₀ - r₀) / 360)], ?_⟩
      intro u hu
      rw [← hLeq] at hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr hr₃_eq.symm))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hdiff
      refine ⟨r₂, by linarith, by linarith, ?_⟩
      intro u hu
      have huT := hdiff hu
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at huT
      rcases huT with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
  obtain ⟨r₃, hr₃₁, hr₃₂, hcov⟩ := hex_r3
  by_cases hA : r₃ ≤ r₁
  · have hcov' : ∀ u ∈ L, u = unitVecDeg r₁ ∨ u = unitVecDeg r₂ ∨
        u = unitVecDeg (r₀ + 360) ∨ u = unitVecDeg (r₃ + 360) := by
      intro u hu
      rw [unitVecDeg_periodic, unitVecDeg_periodic]
      rcases hcov u hu with h | h | h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    obtain ⟨v0, v1, v2, v3⟩ := sixty_vacant_of_cover (a₀ := r₁) (a₁ := r₂)
      (a₂ := r₀ + 360) (a₃ := r₃ + 360) (by linarith) (by linarith) (by linarith)
      (by linarith) hcov'
    refine ⟨1, r₁ - 180, r₂ - 270, r₀, r₃ - 90, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · convert v0 using 1 <;> norm_num <;> ring
    · convert v1 using 1 <;> norm_num <;> ring
    · convert v2 using 1 <;> norm_num <;> ring
    · convert v3 using 1 <;> norm_num <;> ring
  · by_cases hB : r₃ ≤ r₂
    · have hcov' : ∀ u ∈ L, u = unitVecDeg r₂ ∨ u = unitVecDeg (r₀ + 360) ∨
          u = unitVecDeg (r₁ + 360) ∨ u = unitVecDeg (r₃ + 360) := by
        intro u hu
        rw [unitVecDeg_periodic, unitVecDeg_periodic, unitVecDeg_periodic]
        rcases hcov u hu with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
      obtain ⟨v0, v1, v2, v3⟩ := sixty_vacant_of_cover (a₀ := r₂) (a₁ := r₀ + 360)
        (a₂ := r₁ + 360) (a₃ := r₃ + 360) (by linarith) (by linarith) (by linarith)
        (by linarith) hcov'
      refine ⟨2, r₂ - 300, r₀ - 30, r₁ - 120, r₃ - 210, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · convert v0 using 1 <;> norm_num <;> ring
      · convert v1 using 1 <;> norm_num <;> ring
      · convert v2 using 1 <;> norm_num <;> ring
      · convert v3 using 1 <;> norm_num <;> ring
    · obtain ⟨v0, v1, v2, v3⟩ := sixty_vacant_of_cover (a₀ := r₀) (a₁ := r₁)
        (a₂ := r₂) (a₃ := r₃) (by linarith) (by linarith) (by linarith)
        (by linarith) hcov
      refine ⟨0, r₀ - 60, r₁ - 150, r₂ - 240, r₃ - 330, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · convert v0 using 1 <;> norm_num <;> ring
      · convert v1 using 1 <;> norm_num <;> ring
      · convert v2 using 1 <;> norm_num <;> ring
      · convert v3 using 1 <;> norm_num <;> ring

private lemma sixty_equilateral_triangle_eq :
    IsTriangle (sixtyPoly (![30, 150, 270] : Fin 3 → ℝ)) := by
  let α : Fin 3 → ℝ := ![30, 150, 270]
  let u0 := unitVecDeg 30
  let u1 := unitVecDeg 150
  let u2 := unitVecDeg 270
  let v0 : Euc 2 := (-2 : ℝ) • u2
  let v1 : Euc 2 := (-2 : ℝ) • u0
  let v2 : Euc 2 := (-2 : ℝ) • u1
  have hc30 : Real.cos (degToRad 30) = Real.sqrt 3 / 2 := by
    rw [show degToRad 30 = Real.pi / 6 by unfold degToRad; ring, Real.cos_pi_div_six]
  have hs30 : Real.sin (degToRad 30) = 1 / 2 := by
    rw [show degToRad 30 = Real.pi / 6 by unfold degToRad; ring, Real.sin_pi_div_six]
  have hc150 : Real.cos (degToRad 150) = -(Real.sqrt 3 / 2) := by
    rw [show degToRad 150 = Real.pi - Real.pi / 6 by unfold degToRad; ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hs150 : Real.sin (degToRad 150) = 1 / 2 := by
    rw [show degToRad 150 = Real.pi - Real.pi / 6 by unfold degToRad; ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hc270 : Real.cos (degToRad 270) = 0 := by
    rw [show degToRad 270 = Real.pi + Real.pi / 2 by unfold degToRad; ring,
      Real.cos_add_pi_div_two, Real.sin_pi, neg_zero]
  have hs270 : Real.sin (degToRad 270) = -1 := by
    rw [show degToRad 270 = Real.pi + Real.pi / 2 by unfold degToRad; ring,
      Real.sin_add_pi_div_two, Real.cos_pi]
  have hsum0 : u0 + u1 + u2 = 0 := by
    ext i; fin_cases i
    · change Real.cos (degToRad 30) + Real.cos (degToRad 150) + Real.cos (degToRad 270) = 0
      rw [hc30, hc150, hc270]; ring
    · change Real.sin (degToRad 30) + Real.sin (degToRad 150) + Real.sin (degToRad 270) = 0
      rw [hs30, hs150, hs270]; ring
  have hframe : ∀ x : Euc 2,
      (inner ℝ x u0) • u0 + (inner ℝ x u1) • u1 + (inner ℝ x u2) • u2 = (3 / 2 : ℝ) • x := by
    intro x
    have h0 : inner ℝ x u0 = x 0 * (Real.sqrt 3 / 2) + x 1 * (1 / 2) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u0, unitVecDeg, dotProduct, Fin.sum_univ_two, hc30, hs30]; ring
    have h1 : inner ℝ x u1 = x 0 * (-(Real.sqrt 3 / 2)) + x 1 * (1 / 2) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u1, unitVecDeg, dotProduct, Fin.sum_univ_two, hc150, hs150]; ring
    have h2 : inner ℝ x u2 = -x 1 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [u2, unitVecDeg, dotProduct, Fin.sum_univ_two, hc270, hs270]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    ext i; fin_cases i
    · change inner ℝ x u0 * Real.cos (degToRad 30) +
        inner ℝ x u1 * Real.cos (degToRad 150) +
        inner ℝ x u2 * Real.cos (degToRad 270) = (3 / 2 : ℝ) * x 0
      rw [h0, h1, h2, hc30, hc150, hc270]
      linear_combination (x 0 / 2) * hsq3
    · change inner ℝ x u0 * Real.sin (degToRad 30) +
        inner ℝ x u1 * Real.sin (degToRad 150) +
        inner ℝ x u2 * Real.sin (degToRad 270) = (3 / 2 : ℝ) * x 1
      rw [h0, h1, h2, hs30, hs150, hs270]
      ring
  have hv_mem : ∀ v ∈ ({v0, v1, v2} : Set (Euc 2)), v ∈ sixtyPoly α := by
    have hdot : ∀ a b : ℝ, inner ℝ (unitVecDeg a) (unitVecDeg b) = Real.cos (degToRad (a - b)) :=
      unitVecDeg_inner
    have hc120 : Real.cos (degToRad 120) = -(1 / 2) := by
      rw [show degToRad 120 = Real.pi - Real.pi / 3 by unfold degToRad; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]
    have hc240 : Real.cos (degToRad 240) = -(1 / 2) := by
      rw [show degToRad 240 = Real.pi / 3 + Real.pi by unfold degToRad; ring,
        Real.cos_add_pi, Real.cos_pi_div_three]
    intro v hv i
    have hα0 : α 0 = 30 := rfl
    have hα1 : α 1 = 150 := rfl
    have hα2 : α 2 = 270 := rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl <;> fin_cases i <;>
    · simp only [v0, v1, v2, u0, u1, u2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hα0, hα1, hα2, inner_smul_left, conj_trivial, hdot]
      first
      | (rw [show degToRad (270 - 30) = degToRad 240 by ring, hc240]; norm_num)
      | (rw [show degToRad (270 - 150) = degToRad 120 by ring, hc120]; norm_num)
      | (rw [show degToRad (270 - 270) = 0 by unfold degToRad; ring, Real.cos_zero]; norm_num)
      | (rw [show degToRad (30 - 30) = 0 by unfold degToRad; ring, Real.cos_zero]; norm_num)
      | (rw [show degToRad (30 - 150) = -degToRad 120 by unfold degToRad; ring,
          Real.cos_neg, hc120]; norm_num)
      | (rw [show degToRad (30 - 270) = -degToRad 240 by unfold degToRad; ring,
          Real.cos_neg, hc240]; norm_num)
      | (rw [show degToRad (150 - 30) = degToRad 120 by ring, hc120]; norm_num)
      | (rw [show degToRad (150 - 150) = 0 by unfold degToRad; ring, Real.cos_zero]; norm_num)
      | (rw [show degToRad (150 - 270) = -degToRad 120 by unfold degToRad; ring,
          Real.cos_neg, hc120]; norm_num)
  refine ⟨v0, v1, v2, Set.Subset.antisymm ?_ (convexHull_min hv_mem (sixtyPoly_convex α))⟩
  intro x hx
  let c0 := (1 - inner ℝ x u2) / 3
  let c1 := (1 - inner ℝ x u0) / 3
  let c2 := (1 - inner ℝ x u1) / 3
  have hx0 : inner ℝ x u0 ≤ 1 := hx 0
  have hx1 : inner ℝ x u1 ≤ 1 := hx 1
  have hx2 : inner ℝ x u2 ≤ 1 := hx 2
  have hc0 : 0 ≤ c0 := by unfold c0; linarith
  have hc1 : 0 ≤ c1 := by unfold c1; linarith
  have hc2 : 0 ≤ c2 := by unfold c2; linarith
  have hcsum : c0 + c1 + c2 = 1 := by
    have h0 : inner ℝ x (u0 + u1 + u2) = 0 := by rw [hsum0, inner_zero_right]
    rw [inner_add_right, inner_add_right] at h0
    unfold c0 c1 c2; linarith
  have hcomb : c0 • v0 + c1 • v1 + c2 • v2 = x := by
    have h1 : c0 • v0 + c1 • v1 + c2 • v2 =
        (-2 / 3 : ℝ) • (u0 + u1 + u2) +
        (2 / 3 : ℝ) • ((inner ℝ x u0) • u0 + (inner ℝ x u1) • u1 + (inner ℝ x u2) • u2) := by
      simp only [c0, c1, c2, v0, v1, v2]
      module
    rw [h1, hsum0, hframe x]
    module
  rw [← hcomb]
  have hw : ({v0, v1, v2} : Set (Euc 2)) ⊆ convexHull ℝ ({v0, v1, v2} : Set (Euc 2)) :=
    subset_convexHull ℝ _
  have h012 := (convex_convexHull ℝ ({v0, v1, v2} : Set (Euc 2))).sum_mem
    (t := (Finset.univ : Finset (Fin 3)))
    (w := ![c0, c1, c2]) (z := ![v0, v1, v2])
    (fun i _ => by fin_cases i <;> assumption)
    (by simp [Fin.sum_univ_three, hcsum])
    (fun i _ => by fin_cases i <;> exact hw (by simp))
  simpa [Fin.sum_univ_three, add_assoc] using h012

private lemma sixty_check5 {L : Finset (Euc 2)} (a0 a1 a2 a3 a4 : ℝ)
    (h0 : unitVecDeg a0 ∈ L) (h1 : unitVecDeg a1 ∈ L) (h2 : unitVecDeg a2 ∈ L)
    (h3 : unitVecDeg a3 ∈ L) (h4 : unitVecDeg a4 ∈ L)
    (h01 : a0 ≤ a1) (h12 : a1 ≤ a2) (h23 : a2 ≤ a3) (h34 : a3 ≤ a4) (h40 : a4 ≤ a0 + 360)
    (g01 : a1 - a0 ≤ 80) (g12 : a2 - a1 ≤ 80) (g23 : a3 - a2 ≤ 80)
    (g34 : a4 - a3 ≤ 80) (g40 : a0 + 360 - a4 ≤ 80) :
    circularGapDeg L ≤ 80 := by
  let a : Fin 5 → ℝ := ![a0, a1, a2, a3, a4]
  apply sixty_gap_of_cyclic (by omega) a
  · intro k; fin_cases k <;> assumption
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [a] <;> linarith
  · exact h40
  · intro k; fin_cases k <;> simp [sixtyNextAngle, a] <;> linarith

private lemma sixty_tangent_example (ε : ℝ) (he : 0 ≤ ε) (he' : ε ≤ 30) :
    ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C (60 + ε) ∧
      sixtyFramed C ε ∧
      (ε = 0 → IsTriangle C ∧
        ∃ P : Fin 6 → Finset (Euc 2), (∀ i, IsFourUnitIllum C (P i)) ∧
          ∀ i j, i ≠ j → circularGapDeg (P i ∪ P j) ≤ 80) := by
  by_cases hε0 : ε = 0
  · subst hε0
    let α : Fin 3 → ℝ := ![30, 150, 270]
    have hmono : StrictMono α := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [α] <;> norm_num
    have hwrap : α ⟨2, by omega⟩ < α ⟨0, by omega⟩ + 360 := by norm_num [α]
    have hgap : ∀ i : Fin 3, sixtyNextAngle (by omega) α i - α i < 180 := by
      intro i; fin_cases i <;> norm_num [sixtyNextAngle, α]
    have hangle : HasMinLightAngle (sixtyPoly α) (60 + 0) :=
      sixtyPoly_hasMinLightAngle (by omega) hmono hwrap hgap (by
        intro i; fin_cases i <;> norm_num [sixtyNextAngle, α])
    have hframed : sixtyFramed (sixtyPoly α) 0 := by
      intro L hL
      obtain ⟨r₀', hr0₁, hr0₂, hr0m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 1
      obtain ⟨r₁', hr1₁, hr1₂, hr1m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 2
      obtain ⟨r₂, hr2₁, hr2₂, hr2m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 0
      norm_num [sixtyNextAngle, α] at hr0₁ hr0₂ hr1₁ hr1₂ hr2₁ hr2₂
      have hr0m' : unitVecDeg (r₀' - 360) ∈ L := by
        have hp := unitVecDeg_periodic (r₀' - 360)
        rw [sub_add_cancel] at hp; rwa [← hp]
      have hr1m' : unitVecDeg (r₁' - 360) ∈ L := by
        have hp := unitVecDeg_periodic (r₁' - 360)
        rw [sub_add_cancel] at hp; rwa [← hp]
      exact sixty_framed_of_three_arcs le_rfl (by norm_num) hL.1 hL.2.1
        (r₀ := r₀' - 360) (r₁ := r₁' - 360) (r₂ := r₂)
        ⟨by linarith, by linarith, hr0m'⟩
        ⟨by linarith, by linarith, hr1m'⟩
        ⟨by linarith, by linarith, hr2m⟩
    refine ⟨sixtyPoly α, sixtyPoly_isConvexBody (by omega) hmono hwrap hgap,
      hangle, hframed, fun _ => ⟨sixty_equilateral_triangle_eq, ?_⟩⟩
    let palAngles : Fin 6 → Fin 4 → ℝ :=
      ![![10, 90, 170, 250], ![10, 90, 170, 290],
        ![10, 130, 210, 290], ![50, 130, 210, 290],
        ![50, 130, 250, 330], ![50, 170, 250, 330]]
    let P : Fin 6 → Finset (Euc 2) := fun i => sixtyRays (palAngles i)
    have hmem_pal : ∀ (i : Fin 6) (k : Fin 4), unitVecDeg (palAngles i k) ∈ P i :=
      fun i k => Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    refine ⟨P, ?_, ?_⟩
    · intro i
      refine ⟨Finset.card_image_le.trans (by simp), sixty_rays_unit _,
        sixtyPoly_illum_of_hits (by omega) hmono hwrap hgap ?_⟩
      intro v
      fin_cases i <;> fin_cases v
      · exact ⟨250, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 0 3⟩
      · exact ⟨370, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (370 : ℝ) = 10 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 0 0⟩
      · exact ⟨530, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (530 : ℝ) = 170 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 0 2⟩
      · exact ⟨290, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 1 3⟩
      · exact ⟨370, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (370 : ℝ) = 10 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 1 0⟩
      · exact ⟨530, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (530 : ℝ) = 170 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 1 2⟩
      · exact ⟨290, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 2 3⟩
      · exact ⟨370, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (370 : ℝ) = 10 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 2 0⟩
      · exact ⟨490, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (490 : ℝ) = 130 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 2 1⟩
      · exact ⟨290, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 3 3⟩
      · exact ⟨410, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (410 : ℝ) = 50 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 3 0⟩
      · exact ⟨490, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (490 : ℝ) = 130 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 3 1⟩
      · exact ⟨250, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 4 2⟩
      · exact ⟨410, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (410 : ℝ) = 50 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 4 0⟩
      · exact ⟨490, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (490 : ℝ) = 130 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 4 1⟩
      · exact ⟨250, by norm_num [sixtyNextAngle, α], by norm_num [α], hmem_pal 5 2⟩
      · exact ⟨410, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (410 : ℝ) = 50 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 5 0⟩
      · exact ⟨530, by norm_num [sixtyNextAngle, α], by norm_num [α], by
          rw [show (530 : ℝ) = 170 + 360 by norm_num, unitVecDeg_periodic]; exact hmem_pal 5 1⟩
    · have hpair : ∀ i j : Fin 6, i.val < j.val → circularGapDeg (P i ∪ P j) ≤ 80 := by
        intro i j hij
        have hL : ∀ k : Fin 4, unitVecDeg (palAngles i k) ∈ P i ∪ P j :=
          fun k => Finset.mem_union_left _ (hmem_pal i k)
        have hR : ∀ k : Fin 4, unitVecDeg (palAngles j k) ∈ P i ∪ P j :=
          fun k => Finset.mem_union_right _ (hmem_pal j k)
        fin_cases i <;> fin_cases j <;> (dsimp only at hij; try (exfalso; omega))
        · exact sixty_check5 10 90 170 250 290 (hL 0) (hL 1) (hL 2) (hL 3) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 290 (hL 0) (hL 1) (hL 2) (hL 3) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 290 (hL 0) (hL 1) (hL 2) (hL 3) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 330 (hL 0) (hL 1) (hL 2) (hL 3) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 330 (hL 0) (hL 1) (hL 2) (hL 3) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 210 290 (hL 0) (hL 1) (hL 2) (hR 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 210 290 (hL 0) (hL 1) (hL 2) (hR 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 290 (hL 0) (hL 1) (hL 2) (hR 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 90 170 250 290 (hL 0) (hL 1) (hL 2) (hR 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 50 130 210 290 (hL 0) (hR 0) (hL 1) (hL 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 50 130 210 290 (hL 0) (hR 0) (hL 1) (hL 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 10 50 130 210 290 (hL 0) (hR 0) (hL 1) (hL 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 50 130 210 250 330 (hL 0) (hL 1) (hL 2) (hR 2) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 50 130 210 250 330 (hL 0) (hL 1) (hL 2) (hR 2) (hR 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        · exact sixty_check5 50 130 170 250 330 (hL 0) (hL 1) (hR 1) (hL 2) (hL 3)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
      · exact hpair i j h
      · rw [Finset.union_comm]; exact hpair j i h
  · have hεpos : 0 < ε := lt_of_le_of_ne he (Ne.symm hε0)
    let α : Fin 6 → ℝ :=
      ![30 + ε / 2, 150 - ε / 2, 150 + ε / 2, 270 - ε / 2, 270 + ε / 2, 390 - ε / 2]
    have hmono : StrictMono α := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [α] <;> linarith
    have hwrap : α ⟨5, by omega⟩ < α ⟨0, by omega⟩ + 360 := by
      change 390 - ε / 2 < (30 + ε / 2) + 360; linarith
    have hgap : ∀ i : Fin 6, sixtyNextAngle (by omega) α i - α i < 180 := by
      intro i; fin_cases i <;> simp [sixtyNextAngle, α] <;> linarith
    have hangle : HasMinLightAngle (sixtyPoly α) (60 + ε) :=
      sixtyPoly_hasMinLightAngle (by omega) hmono hwrap hgap (by
        intro i; fin_cases i <;> simp [sixtyNextAngle, α] <;> linarith)
    have hframed : sixtyFramed (sixtyPoly α) ε := by
      intro L hL
      obtain ⟨r₀', hr0₁, hr0₂, hr0m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 2
      obtain ⟨r₁', hr1₁, hr1₂, hr1m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 4
      obtain ⟨r₂, hr2₁, hr2₂, hr2m⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 0
      simp only [sixtyNextAngle, α, Fin.val_zero, Fin.val_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons] at hr0₁ hr0₂ hr1₁ hr1₂ hr2₁ hr2₂
      norm_num at hr0₁ hr0₂ hr1₁ hr1₂ hr2₁ hr2₂
      have hr0m' : unitVecDeg (r₀' - 360) ∈ L := by
        have hp := unitVecDeg_periodic (r₀' - 360)
        rw [sub_add_cancel] at hp; rwa [← hp]
      have hr1m' : unitVecDeg (r₁' - 360) ∈ L := by
        have hp := unitVecDeg_periodic (r₁' - 360)
        rw [sub_add_cancel] at hp; rwa [← hp]
      exact sixty_framed_of_three_arcs he he' hL.1 hL.2.1
        (r₀ := r₀' - 360) (r₁ := r₁' - 360) (r₂ := r₂)
        ⟨by linarith, by linarith, hr0m'⟩
        ⟨by linarith, by linarith, hr1m'⟩
        ⟨by linarith, by linarith, hr2m⟩
    exact ⟨sixtyPoly α, sixtyPoly_isConvexBody (by omega) hmono hwrap hgap,
      hangle, hframed, fun h => False.elim (hε0 h)⟩

private lemma sixty_body_exists {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ := by
  obtain ⟨C, hC, ha, _⟩ :=
    sixty_tangent_example (φ - 60) (by linarith) (by linarith)
  rw [show 60 + (φ - 60) = φ by ring] at ha
  exact ⟨C, hC, ha⟩

private noncomputable def sixtyTest (ε : ℝ) (p : Fin 3 × Fin 2) : ℝ :=
  120 * (p.1 : ℝ) + 60 + 90 * (p.2 : ℝ) + ε / 2

private lemma sixty_test_missed {L : Finset (Euc 2)} {ε x y z w : ℝ}
    {j : Fin 3} (he : 0 ≤ ε) (h : sixtyFrame L ε j x y z w) :
    ∃ p : Fin 3 × Fin 2,
      Disjoint (L : Set (Euc 2)) (openArcDeg (sixtyTest ε p) (90 - ε)) := by
  obtain ⟨hx, hz, h₀, h₁, _, _⟩ := h
  rcases le_total 0 y with hy | hy
  · refine ⟨(j, 0), ?_⟩
    unfold sixtyTest
    norm_num
    apply sixty_vacant_sub h₀ <;> linarith
  · refine ⟨(j, 1), ?_⟩
    unfold sixtyTest
    norm_num
    apply sixty_vacant_sub h₁ <;> linarith

private lemma sixty_six_obstruction {V : Type} {G : SimpleGraph V}
    {C : Set (Euc 2)} {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 30)
    (hf : sixtyFramed C ε) (L : V → Finset (Euc 2))
    (hL : ∀ u, IsFourUnitIllum C (L u))
    (hgap : maxEdgeGap G L < 90 - ε) :
    G.Colorable 6 := by
  have hall : ∀ u, ∃ p : Fin 3 × Fin 2,
      Disjoint (L u : Set (Euc 2)) (openArcDeg (sixtyTest ε p) (90 - ε)) := by
    intro u
    obtain ⟨j, x, y, z, w, hh⟩ := hf _ (hL u)
    exact sixty_test_missed he hh
  choose p hp using hall
  have hc := sixty_color_by G p (by
    intro u v huv heq
    have h₁ := hp u
    rw [heq] at h₁
    have hu := sixty_union_empty h₁ (hp v)
    have hle := (sixty_gap_of_empty (by linarith) (by linarith) hu).trans
      (sixty_edge_le L huv)
    linarith)
  simpa using hc

private lemma sixty_palette {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) {C : Set (Euc 2)}
    (P : Fin 6 → Finset (Euc 2)) (hP : ∀ i, IsFourUnitIllum C (P i))
    (hgap : ∀ i j, i ≠ j → circularGapDeg (P i ∪ P j) ≤ 80)
    (hc : G.Colorable 6) :
    ∃ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum C (L u)) ∧ maxEdgeGap G L ≤ 80 := by
  obtain ⟨c⟩ := hc
  refine ⟨fun u => P (c u), fun u => hP _, sixty_max_le he _ ?_⟩
  intro u v huv
  exact hgap _ _ (c.valid huv)

private lemma sixty_threshold {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (hq : 7 ≤ finChromaticNumber G)
    {φ : ℝ} (hφ : φ ≤ 60) :
    deltaBodyAngle φ G = 0 := by
  obtain ⟨C, hC, ha, hf, _⟩ := sixty_tangent_example 0 le_rfl (by norm_num)
  rw [add_zero] at ha
  have ha' := sixty_angle_mono ha hφ
  apply le_antisymm
  · change sixtyGain G IsFourUnitIllum φ ≤ 0
    obtain ⟨M, hM⟩ := sixty_four_exists hC
    apply sixty_upper he (fun _ => C) (fun _ => ⟨hC, ha'⟩)
      ⟨fun _ => M, fun _ => hM⟩
    intro L hL
    by_contra! hgap
    have hc := sixty_six_obstruction (G := G) le_rfl (by norm_num) hf L hL hgap
    have := sixty_chromatic_le hc
    omega
  · exact sixty_nonneg he ⟨C, hC, ha'⟩

private lemma sixty_triangle :
    ∃ T_eq : Set (Euc 2), IsTriangle T_eq ∧ IsConvexBody T_eq ∧ HasMinLightAngle T_eq 60 ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
        ((∃ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum T_eq (L u)) ∧ maxEdgeGap G L < 90) ↔
          G.Colorable 6) ∧
        (G.Colorable 6 → ∃ L : V → Finset (Euc 2),
          (∀ u, IsFourUnitIllum T_eq (L u)) ∧ maxEdgeGap G L ≤ 80) := by
  obtain ⟨C, hC, ha, hf, heq⟩ := sixty_tangent_example 0 le_rfl (by norm_num)
  obtain ⟨ht, P, hP, hp⟩ := heq rfl
  rw [add_zero] at ha
  refine ⟨C, ht, hC, ha, ?_⟩
  intro V _ G he
  have hpal := sixty_palette he P hP hp
  refine ⟨⟨?_, ?_⟩, hpal⟩
  · rintro ⟨L, hL, hg⟩
    exact sixty_six_obstruction (G := G) le_rfl (by norm_num) hf L hL (by linarith)
  · intro hc
    obtain ⟨L, hL, hg⟩ := hpal hc
    exact ⟨L, hL, by linarith⟩

private noncomputable def sixtyCenter (p : Fin 3 × Fin 4) : ℝ :=
  120 * (p.1 : ℝ) + 60 + 90 * (p.2 : ℝ)

private lemma sixty_local_start {L : Finset (Euc 2)} {ε x y z w : ℝ}
    {j : Fin 3} (he : 0 ≤ ε) (h : sixtyFrame L ε j x y z w) :
    ∃ (p : Fin 3 × Fin 4) (d : ℝ), -ε / 2 ≤ d ∧ d ≤ ε / 2 ∧
      IsMissedStart90 L (sixtyCenter p + d) := by
  obtain ⟨hx, hz, h₀, h₁, h₂, h₃⟩ := h
  by_cases hxy : x ≤ y ∧ -ε / 2 ≤ y
  · refine ⟨(j, 0), max x (-ε / 2), le_max_right _ _,
      max_le hx (by linarith), ?_⟩
    have hh := max_le hxy.1 hxy.2
    unfold IsMissedStart90 sixtyCenter
    norm_num
    apply sixty_vacant_sub h₀ <;> linarith [le_max_left x (-ε / 2)]
  by_cases hyz : y ≤ z ∧ y ≤ ε / 2
  · refine ⟨(j, 1), max y (-ε / 2), le_max_right _ _,
      max_le hyz.2 (by linarith), ?_⟩
    have hh := max_le hyz.1 hz
    unfold IsMissedStart90 sixtyCenter
    norm_num
    apply sixty_vacant_sub h₁ <;> linarith [le_max_left y (-ε / 2)]
  have hy₁ : -ε / 2 ≤ y := by
    by_contra! hy
    exact hyz ⟨by linarith, by linarith⟩
  have hy₂ : y ≤ ε / 2 := by
    by_contra! hy
    exact hxy ⟨by linarith, by linarith⟩
  have hxy' : y < x := lt_of_not_ge (fun hh => hxy ⟨hh, hy₁⟩)
  have hyz' : z < y := lt_of_not_ge (fun hh => hyz ⟨hh, hy₂⟩)
  rcases le_total z w with hzw | hzw
  · refine ⟨(j, 2), z, hz, by linarith, ?_⟩
    unfold IsMissedStart90 sixtyCenter
    norm_num
    apply sixty_vacant_sub h₂ <;> linarith
  · refine ⟨(j, 3), x, by linarith, hx, ?_⟩
    unfold IsMissedStart90 sixtyCenter
    norm_num
    apply sixty_vacant_sub h₃ <;> linarith

private lemma sixty_bucket_bound {V : Type} {G : SimpleGraph V}
    {C : Set (Euc 2)} {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 < δ)
    (hf : sixtyFramed C ε) (L : V → Finset (Euc 2))
    (hL : ∀ u, IsFourUnitIllum C (L u)) (hgap : maxEdgeGap G L ≤ 90 - δ) :
    (finChromaticNumber G : ℝ) ≤ 12 * (ε / δ + 1) := by
  have hall : ∀ u, ∃ (p : Fin 3 × Fin 4) (d : ℝ), -ε / 2 ≤ d ∧ d ≤ ε / 2 ∧
      IsMissedStart90 (L u) (sixtyCenter p + d) := by
    intro u
    obtain ⟨j, x, y, z, w, hh⟩ := hf _ (hL u)
    exact sixty_local_start he hh
  choose p d hd₁ hd₂ hmiss using hall
  let n := ⌊ε / δ⌋₊ + 1
  let a := fun u => (d u + ε / 2) / δ
  have ha : ∀ u, 0 ≤ a u := by
    intro u
    exact div_nonneg (by linarith [hd₁ u]) hd.le
  have hfloor : ∀ u, ⌊a u⌋₊ < n := by
    intro u
    have hle : a u ≤ ε / δ :=
      div_le_div_of_nonneg_right (by linarith [hd₂ u]) hd.le
    exact Nat.lt_succ_of_le (Nat.floor_mono hle)
  let c := fun u => (p u, (⟨⌊a u⌋₊, hfloor u⟩ : Fin n))
  have hproper : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hp : p u = p v := congrArg Prod.fst heq
    have hb : ⌊a u⌋₊ = ⌊a v⌋₊ := congrArg (fun z => z.2.val) heq
    have hu₁ := Nat.floor_le (ha u)
    have hv₁ := Nat.floor_le (ha v)
    have hu₂ := Nat.lt_floor_add_one (a u)
    have hv₂ := Nat.lt_floor_add_one (a v)
    rw [hb] at hu₁ hu₂
    have h₁ : a u - a v < 1 := by linarith
    have h₂ : a v - a u < 1 := by linarith
    unfold a at h₁ h₂
    rw [← sub_div, div_lt_iff₀ hd] at h₁ h₂
    have hsep := sixty_separated_starts L huv hgap (hmiss u) (hmiss v)
    rw [hp] at hsep
    have hsmall : |sixtyCenter (p v) + d u - (sixtyCenter (p v) + d v)| < δ := by
      rw [abs_lt]
      constructor <;> linarith
    exact (not_lt_of_ge hsep) hsmall
  have hcol := sixty_color_by G c hproper
  have hc : finChromaticNumber G ≤ 12 * n := by
    simpa using sixty_chromatic_le hcol
  have hc' : (finChromaticNumber G : ℝ) ≤ 12 * (n : ℝ) := by exact_mod_cast hc
  have hn : (n : ℝ) ≤ ε / δ + 1 := by
    unfold n
    push_cast
    linarith [Nat.floor_le (div_nonneg he hd.le)]
  linarith

private lemma sixty_upper_arithmetic {q ε δ : ℝ}
    (hq : 7 ≤ q) (hd : 0 < δ) (hde : δ ≤ ε)
    (hb : q ≤ 12 * (ε / δ + 1)) :
    δ ≤ 24 * ε / q := by
  have hq' : 0 < q := by linarith
  apply (le_div_iff₀ hq').mpr
  by_cases h : q ≤ 24
  · nlinarith
  · have h₁ : (q - 12) / 12 ≤ ε / δ := by linarith
    have h₂ := (le_div_iff₀ hd).mp h₁
    nlinarith

private lemma sixty_general_upper {V : Type} {G : SimpleGraph V}
    (hedge : HasEdge G) (hq : 7 ≤ finChromaticNumber G)
    {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    deltaBodyAngle φ G ≤ 24 * (φ - 60) / (finChromaticNumber G : ℝ) := by
  let ε := φ - 60
  have he : 0 < ε := by unfold ε; linarith
  have he' : ε ≤ 30 := by unfold ε; linarith
  obtain ⟨C, hC, ha, hf, _⟩ := sixty_tangent_example ε he.le he'
  have ha' : HasMinLightAngle C φ := by
    rwa [show 60 + ε = φ by unfold ε; ring] at ha
  obtain ⟨M, hM⟩ := sixty_four_exists hC
  change sixtyGain G IsFourUnitIllum φ ≤ 24 * ε / (finChromaticNumber G : ℝ)
  apply sixty_upper hedge (fun _ => C) (fun _ => ⟨hC, ha'⟩)
    ⟨fun _ => M, fun _ => hM⟩
  intro L hL
  let δ := 90 - maxEdgeGap G L
  have hq' : 7 ≤ (finChromaticNumber G : ℝ) := by exact_mod_cast hq
  have hpos : 0 < (finChromaticNumber G : ℝ) := by linarith
  by_cases hd : 0 < δ
  · have hde : δ ≤ ε := by
      by_contra! hh
      have hc := sixty_six_obstruction (G := G) he.le he' hf L hL
        (by unfold δ at hh; linarith)
      have := sixty_chromatic_le hc
      omega
    have hb := sixty_bucket_bound (G := G) he.le hd hf L hL
      (by unfold δ; linarith)
    have hh := sixty_upper_arithmetic hq' hd hde hb
    unfold δ at hh
    linarith
  · have hh : 0 < 24 * ε / (finChromaticNumber G : ℝ) := by positivity
    unfold δ at hd
    linarith

end Obstructions

section Forcing

private lemma sixty_avoid_finset {S : Finset ℝ} {d : ℝ} (hd : 0 < d) :
    ∃ τ : ℝ, 0 < τ ∧ τ < d ∧ ∀ x ∈ S, τ ≠ x := by
  let P := S.filter (fun x : ℝ => 0 < x)
  by_cases hP : P.Nonempty
  · let m := P.min' hP
    have hm : 0 < m := (Finset.mem_filter.mp (Finset.min'_mem P hP)).2
    refine ⟨min (d / 2) (m / 2), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_⟩
    intro x hx heq
    by_cases hx0 : 0 < x
    · have hle : m ≤ x := Finset.min'_le P x (Finset.mem_filter.mpr ⟨hx, hx0⟩)
      have hlt : min (d / 2) (m / 2) ≤ m / 2 := min_le_right _ _
      linarith
    · have hpos : 0 < min (d / 2) (m / 2) := lt_min (by linarith) (by linarith)
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨d / 2, by linarith, by linarith, ?_⟩
    intro x hx heq
    have hx0 : 0 < x := by linarith
    have hmem : x ∈ P := Finset.mem_filter.mpr ⟨hx, hx0⟩
    rw [hP] at hmem
    exact Finset.notMem_empty _ hmem

private lemma sixty_three_arc_cover {k : ℕ} (hk : 1 < k) {l : ℝ} (hl0 : 0 < l) (hl90 : l < 30)
    (hl : ∀ m : ℕ, 1 ≤ m → m < k → 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < l)
    (θ : Fin (k - 1) → ℝ) :
    ∃ s : Fin 3 → ℝ, s 0 < s 1 ∧ s 1 < s 2 ∧ s 2 < s 0 + 90 ∧
      ∀ j : Fin (k - 1), ∃ (m : Fin 3) (n : ℤ),
        s m ≤ θ j + 90 * (n : ℝ) ∧ θ j + 90 * (n : ℝ) ≤ s m + l := by
  let pts : Finset ℝ := Finset.univ.image fun j : Fin (k - 1) =>
    θ j - 90 * (⌊θ j / 90⌋ : ℝ)
  have hpts_ne : pts.Nonempty := by
    refine ⟨_, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let N := pts.card
  have hNpos : 0 < N := Finset.card_pos.mpr hpts_ne
  have hNlt : N < k := by
    have h1 : pts.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  let x₀ : Fin N ↪o ℝ := pts.orderEmbOfFin rfl
  have hx₀_mem : ∀ i : Fin N, x₀ i ∈ pts := fun i => Finset.orderEmbOfFin_mem pts rfl i
  have hx₀_bounds : ∀ i : Fin N, 0 ≤ x₀ i ∧ x₀ i < 90 := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (hx₀_mem i)
    rw [← hj]
    exact ⟨by linarith [Int.floor_le (θ j / 90)],
      by linarith [Int.lt_floor_add_one (θ j / 90)]⟩
  have hx₀_surj : ∀ p ∈ pts, ∃ i : Fin N, x₀ i = p := by
    intro p hp
    have hr := Finset.range_orderEmbOfFin pts rfl
    have hp' : p ∈ Set.range x₀ := by rw [hr]; exact hp
    exact hp'
  let x : ℕ → ℝ := fun t => x₀ ⟨t % N, Nat.mod_lt _ hNpos⟩ + 90 * ((t / N : ℕ) : ℝ)
  have hx_per : ∀ t : ℕ, x (t + N) = x t + 90 := by
    intro t
    dsimp [x]
    have hmod : (t + N) % N = t % N := Nat.add_mod_right t N
    have hdiv : (t + N) / N = t / N + 1 := Nat.add_div_right t hNpos
    simp only [hmod, hdiv, Nat.cast_add, Nat.cast_one]
    ring
  have hx_per_mul : ∀ t c : ℕ, x (t + c * N) = x t + 90 * (c : ℝ) := by
    intro t c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [show t + (c + 1) * N = (t + c * N) + N by ring, hx_per, ih]
      push_cast; ring
  have hx_mono : StrictMono x := by
    intro a b hab
    dsimp [x]
    by_cases hd : a / N = b / N
    · rw [hd]
      have hlt : a % N < b % N := by
        have h1 := Nat.div_add_mod a N
        have h2 := Nat.div_add_mod b N
        rw [hd] at h1
        omega
      linarith [x₀.strictMono (show (⟨a % N, Nat.mod_lt _ hNpos⟩ : Fin N) <
        ⟨b % N, Nat.mod_lt _ hNpos⟩ from Fin.mk_lt_mk.mpr hlt)]
    · have hdlt : a / N < b / N := lt_of_le_of_ne (Nat.div_le_div_right hab.le) hd
      have hd1 : ((a / N : ℕ) : ℝ) + 1 ≤ ((b / N : ℕ) : ℝ) := by exact_mod_cast hdlt
      have ha90 := (hx₀_bounds ⟨a % N, Nat.mod_lt _ hNpos⟩).2
      have hb0 := (hx₀_bounds ⟨b % N, Nat.mod_lt _ hNpos⟩).1
      linarith
  let F : ℕ → ℕ := fun i => sInf {t : ℕ | i < t ∧ x i + l < x t}
  have hF_ne : ∀ i : ℕ, {t : ℕ | i < t ∧ x i + l < x t}.Nonempty := by
    intro i
    exact ⟨i + N, by omega, by rw [hx_per]; linarith⟩
  have hF_gt : ∀ i : ℕ, i < F i := fun i => (Nat.sInf_mem (hF_ne i)).1
  have hF_step : ∀ i : ℕ, x i + l < x (F i) := fun i => (Nat.sInf_mem (hF_ne i)).2
  have hF_le : ∀ i t : ℕ, i < t → x i + l < x t → F i ≤ t :=
    fun i t h1 h2 => Nat.sInf_le ⟨h1, h2⟩
  have hF_cover : ∀ i t : ℕ, i ≤ t → t < F i → x t ≤ x i + l := by
    intro i t h1 h2
    rcases h1.eq_or_lt with rfl | hlt
    · linarith
    · by_contra! hgt
      exact not_le_of_gt h2 (hF_le i t hlt hgt)
  have hF_mono : Monotone F := by
    intro a b hab
    apply hF_le a (F b) (lt_of_le_of_lt hab (hF_gt b))
    exact lt_of_le_of_lt (by linarith [hx_mono.monotone hab]) (hF_step b)
  have hF_per : ∀ i : ℕ, F (i + N) = F i + N := by
    intro i
    apply le_antisymm
    · apply hF_le (i + N) (F i + N) (by have := hF_gt i; omega)
      rw [hx_per, hx_per]; linarith [hF_step i]
    · have h1 : F i ≤ F (i + N) - N := by
        have hgtN : N ≤ F (i + N) := by have := hF_gt (i + N); omega
        apply hF_le i (F (i + N) - N) (by have := hF_gt (i + N); omega)
        have h2 := hF_step (i + N)
        rw [hx_per] at h2
        have h3 := hx_per (F (i + N) - N)
        rw [Nat.sub_add_cancel hgtN] at h3
        linarith
      have hgtN : N ≤ F (i + N) := by have := hF_gt (i + N); omega
      omega
  have hF_iter_per : ∀ t i c : ℕ, F^[t] (i + c * N) = F^[t] i + c * N := by
    intro t
    induction t with
    | zero => intro i c; simp
    | succ t ih =>
      intro i c
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      clear ih
      induction c with
      | zero => simp
      | succ c ihc =>
        rw [show F^[t] i + (c + 1) * N = (F^[t] i + c * N) + N by ring, hF_per, ihc]
        ring
  have hex_i : ∃ i : ℕ, i + N ≤ F^[3] i := by
    by_contra! hall
    have hlt_all : ∀ u : ℕ, F^[3] u ≤ u + N - 1 := fun u => by have := hall u; omega
    have hiter3 : ∀ t u : ℕ, F^[3 * t] u ≤ u + t * (N - 1) := by
      intro t
      induction t with
      | zero => intro u; simp
      | succ t ih =>
        intro u
        rw [show 3 * (t + 1) = 3 + 3 * t by ring, Function.iterate_add_apply]
        calc F^[3] (F^[3 * t] u)
            ≤ F^[3 * t] u + N - 1 := hlt_all _
          _ ≤ (u + t * (N - 1)) + N - 1 := by have := ih u; omega
          _ = u + (t + 1) * (N - 1) := by
              have hmul : (t + 1) * (N - 1) = t * (N - 1) + (N - 1) := by ring
              have : 1 ≤ N := hNpos
              omega
    have hcard_lt : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
    obtain ⟨a, b, hab, heq_mod⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun t : Fin (N + 1) => (⟨F^[t.val] 0 % N, Nat.mod_lt _ hNpos⟩ : Fin N)) hcard_lt
    wlog hlt_ab : a < b generalizing a b
    · exact this b a hab.symm heq_mod.symm (lt_of_le_of_ne (not_lt.mp hlt_ab) hab.symm)
    let i := F^[a.val] 0
    let m := b.val - a.val
    have hm1 : 1 ≤ m := by have : a.val < b.val := hlt_ab; omega
    have hmk : m < k := by have := b.isLt; omega
    have hFm_eq : F^[m] i = F^[b.val] 0 := by
      dsimp [i, m]
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt_ab)]
    have hstrict : ∀ t u : ℕ, 1 ≤ t → u < F^[t] u := by
      intro t
      induction t with
      | zero => intro u ht; omega
      | succ t ih =>
        intro u _
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hF_gt u
        · rw [Function.iterate_succ_apply']
          exact lt_trans (ih u (by omega)) (hF_gt _)
    have hgt_i : i < F^[m] i := hstrict m i hm1
    have hmod_eq : F^[m] i % N = i % N := by
      rw [hFm_eq]
      exact (congrArg Fin.val heq_mod).symm
    let p := (F^[m] i - i) / N
    have hp_eq : F^[m] i = i + p * N := by
      have hdiv : N ∣ (F^[m] i - i) := by
        have h1 := Nat.div_add_mod (F^[m] i) N
        have h2 := Nat.div_add_mod i N
        refine ⟨F^[m] i / N - i / N, ?_⟩
        rw [Nat.mul_sub]
        have hsub : N * (F^[m] i / N) + F^[m] i % N - (N * (i / N) + i % N) =
            N * (F^[m] i / N) - N * (i / N) := by
          rw [hmod_eq, Nat.add_sub_add_right]
        rw [h1, h2] at hsub
        exact hsub
      have hmul := Nat.div_mul_cancel hdiv
      dsimp [p]; rw [hmul]; omega
    have hp1 : 1 ≤ p := by
      by_contra! hp0
      have : p = 0 := Nat.lt_one_iff.mp hp0
      rw [this, zero_mul, add_zero] at hp_eq
      omega
    have hF3m_eq : F^[3 * m] i = i + 3 * p * N := by
      have hstep_m : ∀ c : ℕ, F^[m] (i + c * N) = i + (c + p) * N := by
        intro c
        rw [hF_iter_per, hp_eq]
        ring
      have h3 : 3 * m = m + (m + m) := by ring
      rw [h3, Function.iterate_add_apply, Function.iterate_add_apply, hp_eq, hstep_m, hstep_m]
      ring
    have h3p_lt : 3 * p < m := by
      have hle := hiter3 m i
      rw [hF3m_eq] at hle
      have h1 : 3 * p * N ≤ m * (N - 1) := by omega
      have h2 : m * (N - 1) < m * N := by
        have : N - 1 < N := by omega
        exact Nat.mul_lt_mul_of_pos_left this (by omega)
      have h3 : 3 * p * N < m * N := lt_of_le_of_lt h1 h2
      exact Nat.lt_of_mul_lt_mul_right h3
    have hp_le : p ≤ (m - 1) / 3 := by omega
    have hadvance : ∀ t u : ℕ, 1 ≤ t → x u + (t : ℝ) * l < x (F^[t] u) := by
      intro t
      induction t with
      | zero => intro u ht; omega
      | succ t ih =>
        intro u _
        rcases eq_or_ne t 0 with rfl | ht0
        · simpa using hF_step u
        · rw [Function.iterate_succ_apply']
          have h1 := ih u (by omega)
          have h2 := hF_step (F^[t] u)
          push_cast; linarith
    have hadv_m := hadvance m i hm1
    rw [hp_eq, hx_per_mul] at hadv_m
    have hml : (m : ℝ) * l < 90 * (p : ℝ) := by linarith
    have hbound := hl m hm1 hmk
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hbound' := (div_lt_iff₀ hmpos).mp hbound
    have hpR : (p : ℝ) ≤ (((m - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast hp_le
    linarith
  obtain ⟨i, hi⟩ := hex_i
  have hcov_pts : ∀ j : Fin (k - 1), ∃ t : ℕ, i ≤ t ∧ t < i + N ∧
      ∃ n : ℤ, θ j + 90 * (n : ℝ) = x t := by
    intro j
    let p := θ j - 90 * (⌊θ j / 90⌋ : ℝ)
    have hp : p ∈ pts := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    obtain ⟨idx, hidx⟩ := hx₀_surj p hp
    let qi := i / N
    let ri := i % N
    have hqi : qi * N + ri = i := by
      dsimp [qi, ri]; rw [Nat.mul_comm]; exact Nat.div_add_mod i N
    let t := if idx.val < ri then (qi + 1) * N + idx.val else qi * N + idx.val
    have hti₁ : i ≤ t := by
      have h4 : ri < N := Nat.mod_lt i hNpos
      dsimp [t]; split_ifs with hlt
      · calc i = qi * N + ri := hqi.symm
          _ ≤ qi * N + N := Nat.add_le_add_left h4.le _
          _ = (qi + 1) * N := by rw [add_mul, one_mul]
          _ ≤ (qi + 1) * N + idx.val := Nat.le_add_right _ _
      · calc i = qi * N + ri := hqi.symm
          _ ≤ qi * N + idx.val := Nat.add_le_add_left (by omega) _
    have hti₂ : t < i + N := by
      have h3 := idx.isLt
      dsimp [t]; split_ifs with hlt
      · calc (qi + 1) * N + idx.val = qi * N + idx.val + N := by rw [add_mul, one_mul]; omega
          _ < qi * N + ri + N := by omega
          _ = i + N := by rw [hqi]
      · calc qi * N + idx.val < qi * N + N := Nat.add_lt_add_left h3 _
          _ ≤ qi * N + ri + N := by omega
          _ = i + N := by rw [hqi]
    have hxt : x t = p + 90 * ((t / N : ℕ) : ℝ) := by
      have hmod : t % N = idx.val := by
        dsimp [t]; split_ifs
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt idx.isLt]
      dsimp [x]
      have hfin : (⟨t % N, Nat.mod_lt _ hNpos⟩ : Fin N) = idx := Fin.ext hmod
      rw [hfin, hidx]
    let q_t : ℕ := t / N
    refine ⟨t, hti₁, hti₂, (q_t : ℤ) - ⌊θ j / 90⌋, ?_⟩
    rw [hxt]; dsimp [p]; rw [Int.cast_sub, Int.cast_natCast]; ring
  have hF0 : F^[0] i = i := rfl
  have hF1 : F^[1] i = F i := rfl
  have hF2 : F^[2] i = F (F i) := rfl
  have hF3 : F^[3] i = F (F (F i)) := rfl
  by_cases h1 : i + N ≤ F i
  · refine ⟨![x i, x i + 30, x i + 60], by norm_num, by norm_num, by norm_num, ?_⟩
    intro j
    obtain ⟨t, ht1, ht2, n, hn⟩ := hcov_pts j
    refine ⟨0, n, ?_, ?_⟩
    · rw [hn]; exact hx_mono.monotone ht1
    · rw [hn]; exact hF_cover i t ht1 (lt_of_lt_of_le ht2 h1)
  · by_cases h2 : i + N ≤ F (F i)
    · have hlt1 : x i < x (F i) := hx_mono (hF_gt i)
      have hlt2 : x (F i) < x i + 90 := by
        rw [← hx_per]; exact hx_mono (by omega)
      refine ⟨![x i, x (F i), (x (F i) + (x i + 90)) / 2], hlt1,
        by change x (F i) < (x (F i) + (x i + 90)) / 2; linarith,
        by change (x (F i) + (x i + 90)) / 2 < x i + 90; linarith, ?_⟩
      intro j
      obtain ⟨t, ht1, ht2, n, hn⟩ := hcov_pts j
      by_cases htf : t < F i
      · refine ⟨0, n, ?_, ?_⟩
        · rw [hn]; exact hx_mono.monotone ht1
        · rw [hn]; exact hF_cover i t ht1 htf
      · refine ⟨1, n, ?_, ?_⟩
        · rw [hn]; exact hx_mono.monotone (by omega)
        · rw [hn]; exact hF_cover (F i) t (by omega) (lt_of_lt_of_le ht2 h2)
    · have hlt1 : x i < x (F i) := hx_mono (hF_gt i)
      have hlt2 : x (F i) < x (F (F i)) := hx_mono (hF_gt (F i))
      have hlt3 : x (F (F i)) < x i + 90 := by
        rw [← hx_per]; exact hx_mono (by omega)
      refine ⟨![x i, x (F i), x (F (F i))], hlt1, hlt2, hlt3, ?_⟩
      intro j
      obtain ⟨t, ht1, ht2, n, hn⟩ := hcov_pts j
      by_cases htf : t < F i
      · refine ⟨0, n, ?_, ?_⟩
        · rw [hn]; exact hx_mono.monotone ht1
        · rw [hn]; exact hF_cover i t ht1 htf
      · by_cases htf2 : t < F (F i)
        · refine ⟨1, n, ?_, ?_⟩
          · rw [hn]; exact hx_mono.monotone (by omega)
          · rw [hn]; exact hF_cover (F i) t (by omega) htf2
        · refine ⟨2, n, ?_, ?_⟩
          · rw [hn]; exact hx_mono.monotone (by omega)
          · rw [hn]; exact hF_cover (F (F i)) t (by omega) (lt_of_lt_of_le ht2 (by simpa [hF3] using hi))

private lemma sixty_separate_three_arcs {l' : ℝ} (hl'0 : 0 < l') (hl'30 : l' < 30)
    {M : ℕ} (y : Fin M → ℝ)
    (s : Fin 3 → ℝ) (hs01 : s 0 < s 1) (hs12 : s 1 < s 2) (hs20 : s 2 < s 0 + 90)
    (hcov : ∀ j : Fin M, ∃ (m : Fin 3) (n : ℤ),
      s m < y j + 90 * (n : ℝ) ∧ y j + 90 * (n : ℝ) < s m + l') :
    ∃ (a : Fin 3 → ℝ) (e : ℝ), 0 < e ∧
      a 0 + l' < a 1 ∧ a 1 + l' < a 2 ∧ a 2 + l' < a 0 + 90 ∧
      ∀ j : Fin M, ∃ (m : Fin 3) (n : ℤ),
        a m + e ≤ y j + 90 * (n : ℝ) ∧ y j + 90 * (n : ℝ) ≤ a m + l' - e := by
  let S : ℤ → ℝ := fun i => s ⟨(i % 3).toNat, by omega⟩ + 90 * ((i / 3 : ℤ) : ℝ)
  have hS0 : S 0 = s 0 := by simp [S]
  have hS1 : S 1 = s 1 := by simp [S]
  have hS2 : S 2 = s 2 := by simp [S]
  have hS_per : ∀ i : ℤ, S (i + 3) = S i + 90 := by
    intro i; dsimp [S]
    have hmod : (i + 3) % 3 = i % 3 := by omega
    have hdiv : (i + 3) / 3 = i / 3 + 1 := by omega
    simp only [hmod, hdiv, Int.cast_add, Int.cast_one]; ring
  have hS_per_mul : ∀ i k : ℤ, S (i + 3 * k) = S i + 90 * (k : ℝ) := by
    intro i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show i + 3 * ((n : ℤ) + 1) = (i + 3 * (n : ℤ)) + 3 by ring, hS_per, ih]
      push_cast; ring
    | pred n ih =>
      have h1 := hS_per (i + 3 * (-(n : ℤ) - 1))
      rw [show i + 3 * (-(n : ℤ) - 1) + 3 = i + 3 * (-(n : ℤ)) by ring, ih] at h1
      push_cast at h1 ⊢; linarith
  have hS_step : ∀ i : ℤ, S i < S (i + 1) := by
    intro i
    let r := (i % 3).toNat
    have hi : i = 3 * (i / 3) + (r : ℤ) := by dsimp [r]; omega
    have hr : r = 0 ∨ r = 1 ∨ r = 2 := by dsimp [r]; omega
    rcases hr with hr | hr | hr
    · have h1 : i = 0 + 3 * (i / 3) := by omega
      have h2 : i + 1 = 1 + 3 * (i / 3) := by omega
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      rw [hS_per_mul, hS_per_mul, hS0, hS1]; linarith
    · have h1 : i = 1 + 3 * (i / 3) := by omega
      have h2 : i + 1 = 2 + 3 * (i / 3) := by omega
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      rw [hS_per_mul, hS_per_mul, hS1, hS2]; linarith
    · have h1 : i = 2 + 3 * (i / 3) := by omega
      have h2 : i + 1 = 0 + 3 * (i / 3 + 1) := by omega
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      rw [hS_per_mul, hS_per_mul, hS2, hS0]; push_cast; linarith
  let T : ℤ → ℝ := fun i => max (S i) (max (S (i - 1) + l') (S (i - 2) + 2 * l'))
  have hT_per : ∀ i : ℤ, T (i + 3) = T i + 90 := by
    intro i; dsimp [T]
    rw [show i + 3 - 1 = (i - 1) + 3 by ring, show i + 3 - 2 = (i - 2) + 3 by ring,
      hS_per, hS_per, hS_per]
    rw [show S (i - 1) + 90 + l' = (S (i - 1) + l') + 90 by ring,
      show S (i - 2) + 90 + 2 * l' = (S (i - 2) + 2 * l') + 90 by ring]
    rw [max_add_add_right, max_add_add_right]
  have hT_per_mul : ∀ i k : ℤ, T (i + 3 * k) = T i + 90 * (k : ℝ) := by
    intro i k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show i + 3 * ((n : ℤ) + 1) = (i + 3 * (n : ℤ)) + 3 by ring, hT_per, ih]
      push_cast; ring
    | pred n ih =>
      have h1 := hT_per (i + 3 * (-(n : ℤ) - 1))
      rw [show i + 3 * (-(n : ℤ) - 1) + 3 = i + 3 * (-(n : ℤ)) by ring, ih] at h1
      push_cast at h1 ⊢; linarith
  have hT_ge : ∀ i : ℤ, S i ≤ T i := fun i => le_max_left _ _
  have hT_sep : ∀ i : ℤ, T i + l' ≤ T (i + 1) := by
    intro i; dsimp [T]
    rw [← max_add_add_right, ← max_add_add_right]
    have h1 : S i + l' ≤ max (S (i + 1)) (max (S (i + 1 - 1) + l') (S (i + 1 - 2) + 2 * l')) := by
      rw [show i + 1 - 1 = i by ring]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : S (i - 1) + l' + l' ≤
        max (S (i + 1)) (max (S (i + 1 - 1) + l') (S (i + 1 - 2) + 2 * l')) := by
      rw [show i + 1 - 2 = i - 1 by ring, show S (i - 1) + l' + l' = S (i - 1) + 2 * l' by ring]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : S (i - 2) + 2 * l' + l' ≤
        max (S (i + 1)) (max (S (i + 1 - 1) + l') (S (i + 1 - 2) + 2 * l')) := by
      have hper := hS_per (i - 2)
      rw [show i - 2 + 3 = i + 1 by ring] at hper
      exact le_trans (by linarith) (le_max_left _ _)
    exact max_le h1 (max_le h2 h3)
  have hT_int : ∀ j : Fin M, ∃ δ : ℝ, 0 < δ ∧
      ∀ z : ℝ, |z - y j| < δ → ∃ k : ℤ, T k ≤ z ∧ z ≤ T k + l' := by
    intro j
    obtain ⟨m, n, hm₁, hm₂⟩ := hcov j
    let i : ℤ := (m.val : ℤ) - 3 * n
    have hSi : S i = s m - 90 * (n : ℝ) := by
      have h1 := hS_per_mul (m.val : ℤ) (-n)
      rw [show (m.val : ℤ) + 3 * (-n) = i by unfold i; ring] at h1
      have hSm : S (m.val : ℤ) = s m := by
        fin_cases m
        · exact hS0
        · exact hS1
        · exact hS2
      rw [h1, hSm]; push_cast; ring
    have hy₁ : S i < y j := by linarith
    have hy₂ : y j < S i + l' := by linarith
    refine ⟨min (y j - S i) (S i + l' - y j), lt_min (by linarith) (by linarith), ?_⟩
    intro z hz
    have hz' := abs_lt.mp hz
    have hz₁ : S i < z := by linarith [min_le_left (y j - S i) (S i + l' - y j)]
    have hz₂ : z < S i + l' := by linarith [min_le_right (y j - S i) (S i + l' - y j)]
    by_cases hA : T i = S i
    · exact ⟨i, by linarith, by linarith⟩
    · by_cases hB : T i = S (i - 1) + l'
      · have hTi1 : T (i - 1) = S (i - 1) := by
          apply le_antisymm _ (hT_ge (i - 1))
          dsimp [T]
          apply max_le le_rfl
          apply max_le
          · have hle : S (i - 2) + 2 * l' ≤ T i := le_trans (le_max_right _ _) (le_max_right _ _)
            rw [show i - 1 - 1 = i - 2 by ring]; linarith
          · have hper := hS_per (i - 3)
            rw [show i - 3 + 3 = i by ring] at hper
            have hle : S i ≤ T i := hT_ge i
            rw [show i - 1 - 2 = i - 3 by ring]; linarith
        rcases le_total z (T i) with hzT | hzT
        · have hstep1 := hS_step (i - 1)
          rw [show i - 1 + 1 = i by ring] at hstep1
          exact ⟨i - 1, by linarith, by linarith⟩
        · exact ⟨i, hzT, by linarith [hT_ge i]⟩
      · have hC : T i = S (i - 2) + 2 * l' := by
          dsimp [T] at hA hB ⊢
          rcases max_choice (S i) (max (S (i - 1) + l') (S (i - 2) + 2 * l')) with h | h
          · exact False.elim (hA h)
          · rcases max_choice (S (i - 1) + l') (S (i - 2) + 2 * l') with h' | h'
            · exact False.elim (hB (h.trans h'))
            · exact h.trans h'
        have hTi2 : T (i - 2) = S (i - 2) := by
          apply le_antisymm _ (hT_ge (i - 2))
          dsimp [T]
          apply max_le le_rfl
          apply max_le
          · have hper := hS_per (i - 3)
            rw [show i - 3 + 3 = i by ring] at hper
            have hle : S i ≤ T i := hT_ge i
            rw [show i - 2 - 1 = i - 3 by ring]; linarith
          · have hper := hS_per (i - 4)
            rw [show i - 4 + 3 = i - 1 by ring] at hper
            have hle : S (i - 1) + l' ≤ T i := le_trans (le_max_left _ _) (le_max_right _ _)
            rw [show i - 2 - 2 = i - 4 by ring]; linarith
        have hTi1 : T (i - 1) = S (i - 2) + l' := by
          apply le_antisymm
          · dsimp [T]
            apply max_le
            · have hle : S (i - 1) + l' ≤ T i := le_trans (le_max_left _ _) (le_max_right _ _)
              linarith
            · apply max_le
              · rw [show i - 1 - 1 = i - 2 by ring]
              · have hper := hS_per (i - 3)
                rw [show i - 3 + 3 = i by ring] at hper
                have hle : S i ≤ T i := hT_ge i
                rw [show i - 1 - 2 = i - 3 by ring]; linarith
          · dsimp [T]
            rw [show i - 1 - 1 = i - 2 by ring]
            exact le_trans (le_max_left _ _) (le_max_right _ _)
        have hSi2 : S (i - 2) < S i := lt_trans (hS_step (i - 2)) (by
          have := hS_step (i - 1); rwa [show i - 2 + 1 = i - 1 by ring, show i - 1 + 1 = i by ring] at *)
        rcases le_total z (S (i - 2) + l') with hz1 | hz1
        · exact ⟨i - 2, by linarith, by linarith⟩
        · rcases le_total z (S (i - 2) + 2 * l') with hz2 | hz2
          · exact ⟨i - 1, by linarith, by linarith⟩
          · exact ⟨i, by linarith, by linarith [hT_ge i]⟩
  choose δ hδpos hδcov using hT_int
  obtain ⟨d0, hd0pos, hd0⟩ := sixty_common_small δ hδpos
  let bad : Finset ℝ :=
    (Finset.univ : Finset (Fin M × Fin 3)).image (fun p =>
      (y p.1 - T (p.2.val : ℤ)) - 90 * (⌊(y p.1 - T (p.2.val : ℤ)) / 90⌋ : ℝ)) ∪
    (Finset.univ : Finset (Fin M × Fin 3)).image (fun p =>
      (y p.1 - (T (p.2.val : ℤ) + l')) - 90 * (⌊(y p.1 - (T (p.2.val : ℤ) + l')) / 90⌋ : ℝ))
  obtain ⟨τ, hτ0, hτlt, hτbad⟩ := sixty_avoid_finset (S := bad) (d := min d0 90)
    (lt_min hd0pos (by norm_num))
  have hτd0 : τ < d0 := lt_of_lt_of_le hτlt (min_le_left _ _)
  have hτ90 : τ < 90 := lt_of_lt_of_le hτlt (min_le_right _ _)
  let t' : Fin 3 → ℝ := fun m => T (m.val : ℤ) + τ
  have ht'_sep0 : t' 0 + l' ≤ t' 1 := by
    change T 0 + τ + l' ≤ T 1 + τ; have h := hT_sep 0; norm_num at h; linarith
  have ht'_sep1 : t' 1 + l' ≤ t' 2 := by
    change T 1 + τ + l' ≤ T 2 + τ; have h := hT_sep 1; norm_num at h; linarith
  have ht'_sep2 : t' 2 + l' ≤ t' 0 + 90 := by
    change T 2 + τ + l' ≤ T 0 + τ + 90
    have h1 := hT_sep 2
    have h2 := hT_per 0
    norm_num at h1 h2; linarith
  have ht'_cov : ∀ j : Fin M, ∃ (m : Fin 3) (n : ℤ),
      t' m < y j + 90 * (n : ℝ) ∧ y j + 90 * (n : ℝ) < t' m + l' := by
    intro j
    have hdist : |(y j - τ) - y j| < δ j := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ0]
      exact lt_trans hτd0 (hd0 j)
    obtain ⟨k, hk₁, hk₂⟩ := hδcov j (y j - τ) hdist
    let m : Fin 3 := ⟨(k % 3).toNat, by omega⟩
    let q : ℤ := k / 3
    have hk_eq : k = (m.val : ℤ) + 3 * q := by dsimp [m, q]; omega
    have hTk : T k = T (m.val : ℤ) + 90 * (q : ℝ) := by
      rw [hk_eq, hT_per_mul]
    rw [hTk] at hk₁ hk₂
    have hne1 : t' m ≠ y j + 90 * ((-q : ℤ) : ℝ) := by
      intro heq
      have hdiff : y j - T (m.val : ℤ) = τ + 90 * (q : ℝ) := by
        dsimp [t'] at heq; push_cast at heq; linarith
      have hfl : ⌊(y j - T (m.val : ℤ)) / 90⌋ = q := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith
      apply hτbad τ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, m), Finset.mem_univ _, by
        dsimp only; rw [hfl]; linarith⟩)) rfl
    have hne2 : y j + 90 * ((-q : ℤ) : ℝ) ≠ t' m + l' := by
      intro heq
      have hdiff : y j - (T (m.val : ℤ) + l') = τ + 90 * (q : ℝ) := by
        dsimp [t'] at heq; push_cast at heq; linarith
      have hfl : ⌊(y j - (T (m.val : ℤ) + l')) / 90⌋ = q := by
        rw [Int.floor_eq_iff]
        constructor <;> linarith
      apply hτbad τ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(j, m), Finset.mem_univ _, by
        dsimp only; rw [hfl]; linarith⟩)) rfl
    refine ⟨m, -q, ?_, ?_⟩
    · exact lt_of_le_of_ne (by dsimp [t']; push_cast; linarith) hne1
    · exact lt_of_le_of_ne (by dsimp [t']; push_cast; linarith) hne2
  choose mJ nJ hJ₁ hJ₂ using ht'_cov
  have hm_pos : ∀ j : Fin M, 0 < min (y j + 90 * (nJ j : ℝ) - t' (mJ j))
      (t' (mJ j) + l' - (y j + 90 * (nJ j : ℝ))) :=
    fun j => lt_min (by linarith [hJ₁ j]) (by linarith [hJ₂ j])
  obtain ⟨η, hη0, hη⟩ := sixty_common_small _ hm_pos
  let lam := min (1 / 2 : ℝ) (η / 360)
  have hlam0 : 0 < lam := lt_min (by norm_num) (by positivity)
  have hlam1 : lam < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hlam_shift : ∀ m : Fin 3, |((1 - lam) * t' m + lam * (t' 0 + 30 * (m : ℝ))) - t' m| < η / 2 := by
    intro m
    have hdiff : ((1 - lam) * t' m + lam * (t' 0 + 30 * (m : ℝ))) - t' m =
        lam * (t' 0 + 30 * (m : ℝ) - t' m) := by ring
    rw [hdiff, abs_mul, abs_of_pos hlam0]
    have hbd : |t' 0 + 30 * (m : ℝ) - t' m| ≤ 90 := by
      rw [abs_le]
      fin_cases m <;> dsimp only
      · have h0 : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
        rw [h0]; simp only [Fin.val_zero, Nat.cast_zero]; constructor <;> linarith
      · have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
        rw [h1]; simp only [Fin.val_one, Nat.cast_one]
        constructor <;> linarith [ht'_sep0, ht'_sep1, ht'_sep2, hl'0]
      · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
        rw [h2]; simp only [Fin.val_two, Nat.cast_ofNat]
        constructor <;> linarith [ht'_sep0, ht'_sep1, ht'_sep2, hl'0]
    have hlam_le : lam ≤ η / 360 := min_le_right _ _
    nlinarith
  let a : Fin 3 → ℝ := fun m => (1 - lam) * t' m + lam * (t' 0 + 30 * (m : ℝ))
  refine ⟨a, η / 2, by linarith, ?_, ?_, ?_, ?_⟩
  · dsimp [a]; norm_num; nlinarith
  · dsimp [a]; norm_num; nlinarith
  · dsimp [a]; norm_num; nlinarith
  · intro j
    have h1 := hη j
    have h2 := abs_lt.mp (hlam_shift (mJ j))
    have h3 : η < y j + 90 * (nJ j : ℝ) - t' (mJ j) := lt_of_lt_of_le h1 (min_le_left _ _)
    have h4 : η < t' (mJ j) + l' - (y j + 90 * (nJ j : ℝ)) := lt_of_lt_of_le h1 (min_le_right _ _)
    refine ⟨mJ j, nJ j, by dsimp [a]; linarith, by dsimp [a]; linarith⟩

private lemma sixty_forcing_local {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    (hk : 1 < kBody φ) (θ : Fin (kBody φ - 1) → ℝ) :
    ∃ (C : Set (Euc 2)) (e : ℝ), 0 < e ∧
      (IsConvexBody C ∧ HasMinLightAngle C φ) ∧
      ∀ L, IsFourUnitIllum C L →
        ∀ j : Fin (kBody φ - 1), ¬ NearCrossDeg (θ j) e L := by
  let r := 90 - φ
  have hm_lt : ∀ m : ℕ, 1 ≤ m → m < kBody φ →
      90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < r := by
    intro m hm1 hmk
    let j' := (m - 1) / 3
    let m' := 3 * j' + 1
    have hm'1 : 0 < m' := by omega
    have hm'mod : m' % 3 = 1 := by omega
    have hm'le : m' ≤ m := by omega
    have hm'lt : m' < kBody φ := lt_of_le_of_lt hm'le hmk
    have hm'_bound : (m' : ℝ) < 30 / (φ - 60) := by
      by_contra! hge
      have hmem : m' ∈ {k : ℕ | 0 < k ∧ k % 3 = 1 ∧ 30 / (φ - 60) ≤ (k : ℝ)} :=
        ⟨hm'1, hm'mod, hge⟩
      have hle : kBody φ ≤ m' := Nat.sInf_le hmem
      omega
    have hm'pos : 0 < (m' : ℝ) := by exact_mod_cast hm'1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hε : 0 < φ - 60 := by linarith
    have hprod := (lt_div_iff₀ hε).mp hm'_bound
    have hm'_eq : (m' : ℝ) = 3 * (j' : ℝ) + 1 := by exact_mod_cast rfl
    have h1 : 90 * (j' : ℝ) / (m : ℝ) ≤ 90 * (j' : ℝ) / (m' : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hm'pos (by exact_mod_cast hm'le)
    have h2 : 90 * (j' : ℝ) / (m' : ℝ) < r := by
      rw [div_lt_iff₀ hm'pos]
      dsimp [r]; nlinarith
    exact lt_of_le_of_lt h1 h2
  have hrpos : 0 < r := by
    have h0 := hm_lt 1 le_rfl hk
    simpa using h0
  have hr30 : r < 30 := by dsimp [r]; linarith
  let I := Finset.Ico 1 (kBody φ)
  have hIne : I.Nonempty := Finset.nonempty_Ico.mpr hk
  let M : ℝ := I.sup' hIne (fun m => 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ))
  have hMlt : M < r := (Finset.sup'_lt_iff hIne).mpr (fun m hm =>
    hm_lt m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2)
  have hM0 : 0 ≤ M := by
    have h1 : 1 ∈ I := Finset.mem_Ico.mpr ⟨le_rfl, hk⟩
    have hle := Finset.le_sup' (f := fun m => 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ)) h1
    simpa using hle
  let l := (M + r) / 2
  have hl0 : 0 < l := by unfold l; linarith
  have hlr : l < r := by unfold l; linarith
  have hl_gt : ∀ m : ℕ, 1 ≤ m → m < kBody φ →
      90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ) < l := by
    intro m hm1 hmk
    have hle := Finset.le_sup' (f := fun m => 90 * (((m - 1) / 3 : ℕ) : ℝ) / (m : ℝ))
      (Finset.mem_Ico.mpr ⟨hm1, hmk⟩)
    unfold l; linarith
  obtain ⟨s, hs01, hs12, hs20, hscov⟩ := sixty_three_arc_cover hk hl0 (by linarith) hl_gt θ
  let l' := (l + r) / 2
  have hl'0 : 0 < l' := by unfold l'; linarith
  have hl'r : l' < r := by unfold l'; linarith
  have hl'l : l < l' := by unfold l'; linarith
  let s' : Fin 3 → ℝ := fun m => s m - (l' - l) / 2
  have hs'cov : ∀ j : Fin (kBody φ - 1), ∃ (m : Fin 3) (n : ℤ),
      s' m < θ j + 90 * (n : ℝ) ∧ θ j + 90 * (n : ℝ) < s' m + l' := by
    intro j
    obtain ⟨m, n, h1, h2⟩ := hscov j
    exact ⟨m, n, by dsimp [s']; linarith, by dsimp [s']; linarith⟩
  obtain ⟨a, e, he, ha01, ha12, ha20, hacov⟩ :=
    sixty_separate_three_arcs hl'0 (by linarith) θ s'
      (by dsimp [s']; linarith) (by dsimp [s']; linarith) (by dsimp [s']; linarith) hs'cov
  let α : Fin 6 → ℝ :=
    ![a 0, a 0 + 90 + l', a 1 + 90, a 1 + 180 + l', a 2 + 180, a 2 + 270 + l']
  have hmono : StrictMono α := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [α] <;> linarith
  have hwrap : α ⟨5, by omega⟩ < α ⟨0, by omega⟩ + 360 := by
    change a 2 + 270 + l' < a 0 + 360; linarith
  have hgap : ∀ i : Fin 6, sixtyNextAngle (by omega) α i - α i < 180 := by
    intro i; fin_cases i <;> simp [sixtyNextAngle, α] <;> linarith
  have hbody := sixtyPoly_isConvexBody (by omega) hmono hwrap hgap
  have hangle : HasMinLightAngle (sixtyPoly α) φ :=
    sixtyPoly_hasMinLightAngle (by omega) hmono hwrap hgap (by
      intro i; fin_cases i <;> simp [sixtyNextAngle, α] <;> dsimp [r] at hl'r <;> linarith)
  refine ⟨sixtyPoly α, e, he, ⟨hbody, hangle⟩, ?_⟩
  intro L hL j hnear
  obtain ⟨m, n, hmn₁, hmn₂⟩ := hacov j
  have hhit : ∃ ψ : ℝ, a m + 90 * (m : ℝ) + 180 + l' < ψ ∧
      ψ < a m + 90 * (m : ℝ) + 270 ∧ unitVecDeg ψ ∈ L := by
    fin_cases m
    · obtain ⟨ψ, h1, h2, hmem⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 0
      simp only [sixtyNextAngle, α, Fin.val_zero, Matrix.cons_val] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨ψ, by linarith, by linarith, hmem⟩
    · obtain ⟨ψ, h1, h2, hmem⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 2
      simp only [sixtyNextAngle, α, Fin.val_two, Matrix.cons_val] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨ψ, by linarith, by linarith, hmem⟩
    · obtain ⟨ψ, h1, h2, hmem⟩ :=
        sixtyPoly_must_hit_vertex_arc (by omega) hmono hwrap hgap hL.2.1 hL.2.2 4
      simp only [sixtyNextAngle, α, Fin.isValue, Matrix.cons_val] at h1 h2
      norm_num at h1 h2 ⊢
      exact ⟨ψ, by linarith, by linarith, hmem⟩
  obtain ⟨ψ, hψ₁, hψ₂, hψL⟩ := hhit
  obtain ⟨f, hLeq, hf⟩ := hnear
  rw [hLeq] at hψL
  obtain ⟨idx, _, hidx⟩ := Finset.mem_image.mp hψL
  obtain ⟨t₁, ht₁⟩ := (sixty_angle_eq_iff (f idx) ψ).mp hidx
  obtain ⟨t₂, ht₂⟩ := hf idx
  have ht₂' := abs_lt.mp ht₂
  let K : ℤ := (idx.val : ℤ) - (m.val : ℤ) - 2 - 4 * t₂ - 4 * t₁ - n
  have hK : |(ψ - (a m + 90 * (m : ℝ) + 180)) - (θ j + 90 * (n : ℝ) - a m) -
      90 * (K : ℝ)| < e := by
    have heq : (ψ - (a m + 90 * (m : ℝ) + 180)) - (θ j + 90 * (n : ℝ) - a m) -
        90 * (K : ℝ) = f idx - (θ j + 90 * (idx : ℝ)) + 360 * (t₂ : ℝ) := by
      unfold K; push_cast; linarith
    rw [heq]
    exact ht₂
  have hK' := abs_lt.mp hK
  have hdiff₁ : l' < ψ - (a m + 90 * (m : ℝ) + 180) := by linarith
  have hdiff₂ : ψ - (a m + 90 * (m : ℝ) + 180) < 90 := by linarith
  have hth₁ : e ≤ θ j + 90 * (n : ℝ) - a m := by linarith
  have hth₂ : θ j + 90 * (n : ℝ) - a m ≤ l' - e := by linarith
  have hK_low : -90 < 90 * (K : ℝ) := by linarith
  have hK_high : 90 * (K : ℝ) < 90 := by linarith
  have hK0 : K = 0 := by
    have h1 : (-1 : ℝ) < (K : ℝ) := by linarith
    have h2 : (K : ℝ) < 1 := by linarith
    have h1' : -1 < K := by exact_mod_cast h1
    have h2' : K < 1 := by exact_mod_cast h2
    omega
  rw [hK0] at hK'
  simp only [Int.cast_zero, mul_zero, sub_zero] at hK'
  linarith

private lemma sixty_forcing_family {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    (hk : 1 < kBody φ) :
    ∃ (m : ℕ) (C : Fin m → Set (Euc 2)) (e : ℝ),
      1 ≤ m ∧ 0 < e ∧
      (∀ i, IsConvexBody (C i) ∧ HasMinLightAngle (C i) φ) ∧
      ∀ θ : Fin (kBody φ - 1) → ℝ, ∃ i : Fin m,
        ∀ L, IsFourUnitIllum (C i) L →
          ∀ j : Fin (kBody φ - 1), ¬ NearCrossDeg (θ j) e L := by
  let J := Fin (kBody φ - 1)
  choose C d hd hC hf using sixty_forcing_local hφ hφ' hk
  let U : (J → ℝ) → Set (J → ℝ) :=
    fun y => ⋂ j : J, {x : J → ℝ | |x j - y j| < d y / 2}
  have hU : ∀ y, IsOpen (U y) := by
    intro y
    apply isOpen_iInter_of_finite
    intro j
    exact isOpen_lt ((continuous_apply j).sub continuous_const).abs continuous_const
  let K : Set (J → ℝ) := Set.Icc (fun _ => 0) (fun _ => 360)
  have hK : IsCompact K := isCompact_Icc
  have hcover : K ⊆ ⋃ y, U y := by
    intro x _
    refine Set.mem_iUnion.mpr ⟨x, Set.mem_iInter.mpr ?_⟩
    intro j
    change |x j - x j| < d x / 2
    rw [sub_self, abs_zero]
    linarith [hd x]
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover U hU hcover
  have hzero : (fun _ : J => (0 : ℝ)) ∈ K := by
    exact ⟨fun _ => le_rfl, fun _ => by norm_num⟩
  obtain ⟨y₀, hy₀⟩ := Set.mem_iUnion.mp (hS hzero)
  obtain ⟨hy₀', _⟩ := Set.mem_iUnion.mp hy₀
  have hne : Nonempty ↥S := ⟨⟨y₀, hy₀'⟩⟩
  let m := Fintype.card ↥S
  let f : Fin m ≃ ↥S := (Fintype.equivFin ↥S).symm
  have hm : 1 ≤ m := Fintype.card_pos_iff.mpr hne
  obtain ⟨e, he, he'⟩ :=
    sixty_common_small (fun y : ↥S => d y.1 / 2)
      (by intro y; linarith [hd y.1])
  refine ⟨m, fun i => C (f i).1, e, hm, he, fun i => hC _, ?_⟩
  intro θ
  let x : J → ℝ := fun j => θ j - 360 * (⌊θ j / 360⌋ : ℝ)
  have hx : x ∈ K := by
    constructor
    · intro j
      change 0 ≤ θ j - 360 * (⌊θ j / 360⌋ : ℝ)
      linarith [Int.floor_le (θ j / 360)]
    · intro j
      change θ j - 360 * (⌊θ j / 360⌋ : ℝ) ≤ 360
      linarith [Int.lt_floor_add_one (θ j / 360)]
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (hS hx)
  obtain ⟨hyS, hxy⟩ := Set.mem_iUnion.mp hy
  let Y : ↥S := ⟨y, hyS⟩
  refine ⟨f.symm Y, ?_⟩
  dsimp only
  rw [f.apply_symm_apply]
  intro L hL j hnear
  have hsmall : e < d y / 2 := he' Y
  have hclose : |x j - y j| < d y / 2 := Set.mem_iInter.mp hxy j
  obtain ⟨a, ha, hb⟩ := hnear
  apply hf y L hL j
  refine ⟨a, ha, ?_⟩
  intro i
  obtain ⟨t, ht⟩ := hb i
  refine ⟨t - ⌊θ j / 360⌋, ?_⟩
  have ht' := abs_lt.mp ht
  have hc := abs_lt.mp hclose
  unfold x at hc
  push_cast
  rw [abs_lt]
  constructor <;> linarith

private lemma sixty_forcing_data {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ (m : ℕ) (C : Fin m → Set (Euc 2)) (e : ℝ),
      1 ≤ m ∧ 0 < e ∧
      (∀ i, IsConvexBody (C i) ∧ HasMinLightAngle (C i) φ) ∧
      (1 < kBody φ → ∀ θ : Fin (kBody φ - 1) → ℝ, ∃ i : Fin m,
        ∀ L, IsFourUnitIllum (C i) L →
          ∀ j : Fin (kBody φ - 1), ¬ NearCrossDeg (θ j) e L) := by
  by_cases hk : 1 < kBody φ
  · obtain ⟨m, C, e, hm, he, hC, hf⟩ := sixty_forcing_family hφ hφ' hk
    exact ⟨m, C, e, hm, he, hC, fun _ => hf⟩
  · obtain ⟨C, hC⟩ := sixty_body_exists hφ hφ'
    exact ⟨1, fun _ => C, 1, le_rfl, by norm_num, fun _ => hC,
      fun h => False.elim (hk h)⟩

private lemma sixty_sharp {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ Q₀ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, Q₀ ≤ q →
      deltaBodyAngle φ (completeMultipartiteGraph q k) = 90 / ((q : ℝ) * (kBody φ : ℝ)) ∧
      deltaBodyAngleAntipodal φ (completeMultipartiteGraph q k) =
        90 / ((q : ℝ) * (kBody φ : ℝ)) := by
  obtain ⟨m, C, e, hm, he, hC, hf⟩ := sixty_forcing_data hφ hφ'
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1080 / e)
  refine ⟨max 2 Q, m, hm, ?_⟩
  intro q hq
  have hq₂ : 2 ≤ q := le_trans (le_max_left _ _) hq
  have hqQ : Q ≤ q := le_trans (le_max_right _ _) hq
  have hq' : 1080 / e < (q : ℝ) := hQ.trans_le (by exact_mod_cast hqQ)
  let G := completeMultipartiteGraph q m
  let D : Fin q × Fin m → Set (Euc 2) := fun p => C p.2
  have hD : ∀ p, IsConvexBody (D p) ∧ HasMinLightAngle (D p) φ := fun p => hC p.2
  have hedge : HasEdge G := sixty_multipartite_edge hq₂ hm
  have hw : sixtyWorks G IsFourUnitIllumAntipodal φ
      (90 / ((q : ℝ) * (kBody φ : ℝ))) :=
    sixty_color_grid hφ hφ' hq₂ (sixty_multipartite_color q m)
  have hk := (sixty_k_spec hφ hφ').1
  have hforce : ∀ L : Fin q × Fin m → Finset (Euc 2),
      (∀ p, IsFourUnitIllum (D p) (L p)) →
      90 - 90 / ((q : ℝ) * (kBody φ : ℝ)) ≤ maxEdgeGap G L := by
    intro L hL
    choose L' hsub hcard hL' using fun p => sixty_pad_four (hL p)
    have hf' := lem_k_forcing hm (fun i M => IsFourUnitIllum (C i) M ∧ M.card = 4)
      (fun _ _ h => ⟨h.2, h.1.2.1⟩) (kBody φ) hk e he
      (fun hk' θ => by
        obtain ⟨i, hi⟩ := hf hk' θ
        exact ⟨i, fun M hM => hi M hM.1⟩)
      q hq₂ hq' L' (fun c i => ⟨hL' (c, i), hcard (c, i)⟩)
    have hle : maxEdgeGap G L' ≤ maxEdgeGap G L := by
      apply sixty_max_le hedge
      intro u v huv
      exact (sixty_gap_mono (Finset.union_subset_union (hsub u) (hsub v))).trans
        (sixty_edge_le L huv)
    exact hf'.trans hle
  obtain ⟨M, hM, _⟩ := hw D hD
  have hbody := sixty_body_exists hφ hφ'
  constructor
  · change sixtyGain G IsFourUnitIllum φ = _
    exact le_antisymm
      (sixty_upper hedge D hD ⟨M, fun u => ⟨(hM u).1.le, (hM u).2.1, (hM u).2.2.1⟩⟩ hforce)
      (sixty_lower hedge hbody (sixty_forget_antipodal hw))
  · change sixtyGain G IsFourUnitIllumAntipodal φ = _
    exact le_antisymm
      (sixty_upper hedge D hD ⟨M, hM⟩
        (fun L hL => hforce L (fun p => ⟨(hL p).1.le, (hL p).2.1, (hL p).2.2.1⟩)))
      (sixty_lower hedge hbody hw)

end Forcing

section Clique

private lemma sixty_clique_coarse {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) :
    deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ≤ 90 / (q : ℝ) := by
  obtain ⟨C, hC, ha⟩ := sixty_body_exists hφ hφ'
  obtain ⟨M, hM⟩ := sixty_four_exists hC
  have hedge := sixty_clique_edge hq
  change sixtyGain (⊤ : SimpleGraph (Fin q)) IsFourUnitIllum φ ≤ _
  apply sixty_upper hedge (fun _ => C) (fun _ => ⟨hC, ha⟩)
    ⟨fun _ => M, fun _ => hM⟩
  intro L hL
  choose L' hsub hcard hL' using fun c => sixty_pad_four (hL c)
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hf := lem_k_forcing (m := 1) le_rfl
    (fun _ M => IsFourUnitIllum C M ∧ M.card = 4)
    (fun _ _ h => ⟨h.2, h.1.2.1⟩) 1 le_rfl 1080 (by norm_num)
    (by intro h; omega) q hq (by norm_num; linarith)
    (fun p => L' p.1) (fun c _ => ⟨hL' c, hcard c⟩)
  have hle : maxEdgeGap (completeMultipartiteGraph q 1) (fun p => L' p.1) ≤
      maxEdgeGap (⊤ : SimpleGraph (Fin q)) L := by
    apply sixty_max_le (sixty_multipartite_edge hq le_rfl)
    intro u v huv
    exact (sixty_gap_mono (Finset.union_subset_union (hsub u.1) (hsub v.1))).trans
      (sixty_edge_le L (show (⊤ : SimpleGraph (Fin q)).Adj u.1 v.1 from huv))
  simpa using hf.trans hle

private lemma sixty_interval_pack {ι : Type} (a b : ι → ℝ) (S : Finset ι)
    (l h : ℝ) (hlh : l ≤ h)
    (hbound : ∀ i ∈ S, a i < b i → l ≤ a i ∧ b i ≤ h)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      a i < b i → a j < b j → a i < b j → a j < b i → False) :
    ∑ i ∈ S, (b i - a i) ≤ h - l := by
  have aux : ∀ n : ℕ, ∀ T : Finset ι, T ⊆ S → T.card ≤ n →
      ∀ H : ℝ, l ≤ H →
      (∀ i ∈ T, a i < b i → b i ≤ H) →
      ∑ i ∈ T, (b i - a i) ≤ H - l := by
    intro n
    induction n with
    | zero =>
      intro T _ hT H hH _
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he, Finset.sum_empty]
      linarith
    | succ n ih =>
      intro T hTS hT H hH hupper
      by_cases hne : T.Nonempty
      · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T b hne
        have hsub : T.erase i ⊆ S := (Finset.erase_subset i T).trans hTS
        have hcard : (T.erase i).card ≤ n := by
          rw [Finset.card_erase_of_mem hi]
          omega
        rw [← Finset.add_sum_erase T (fun k => b k - a k) hi]
        by_cases hab : a i < b i
        · have hlow := (hbound i (hTS hi) hab).1
          have hprev : ∀ j ∈ T.erase i, a j < b j → b j ≤ a i := by
            intro j hj hj'
            obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
            by_contra! hh
            have hlt := hj'.trans_le (hmax j hjT)
            exact hsep i (hTS hi) j (hTS hjT) hji.symm hab hj' hh hlt
          have hh := ih (T.erase i) hsub hcard (a i) hlow hprev
          linarith [hupper i hi hab]
        · have hh := ih (T.erase i) hsub hcard H hH
            (fun j hj => hupper j (Finset.mem_erase.mp hj).2)
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        linarith
  exact aux S.card S (Finset.Subset.refl _) le_rfl h hlh
    (fun i hi hab => (hbound i hi hab).2)

private noncomputable def sixtyClip (l h x : ℝ) : ℝ :=
  max l (min h x)

private lemma sixty_clip_properties {l h l' h' x y δ : ℝ}
    (h₁ : l ≤ h) (h₂ : l' ≤ h')
    (hx : x ≤ h ∨ h' + δ ≤ h)
    (hy : l' ≤ y ∨ l' + δ ≤ l)
    (hpos : sixtyClip l h x < sixtyClip l' h' y + δ) :
    l ≤ sixtyClip l h x ∧ sixtyClip l' h' y ≤ h' ∧
      x ≤ sixtyClip l h x ∧ sixtyClip l' h' y ≤ y := by
  have hlow : l ≤ sixtyClip l h x := le_max_left _ _
  have hhigh : sixtyClip l' h' y ≤ h' :=
    max_le h₂ (min_le_left _ _)
  refine ⟨hlow, hhigh, ?_, ?_⟩
  · by_cases hxh : x ≤ h
    · unfold sixtyClip
      rw [min_eq_right hxh]
      exact le_max_right _ _
    · have hh := hx.resolve_left hxh
      have heq : sixtyClip l h x = h := by
        unfold sixtyClip
        rw [min_eq_left (le_of_not_ge hxh), max_eq_right h₁]
      linarith
  · by_cases hly : l' ≤ y
    · exact max_le hly (min_le_right _ _)
    · have hh := hy.resolve_left hly
      have heq : sixtyClip l' h' y = l' := by
        unfold sixtyClip
        exact max_eq_left ((min_le_right _ _).trans (le_of_not_ge hly))
      linarith

private lemma sixty_joint_vacancy {q : ℕ} {δ : ℝ}
    (L : Fin q → Finset (Euc 2))
    (hgap : maxEdgeGap (⊤ : SimpleGraph (Fin q)) L ≤ 90 - δ)
    (hd₀ : 0 < δ) (hd : δ ≤ 90) {i j : Fin q} (hij : i ≠ j)
    {a b a' b' : ℝ}
    (hi : sixtyVacant (L i) a b) (hj : sixtyVacant (L j) a' b')
    (h₁ : a + (90 - δ) < b) (h₂ : a' + (90 - δ) < b')
    (h₃ : a + (90 - δ) < b') (h₄ : a' + (90 - δ) < b) :
    False := by
  let s := max a a'
  let g := min 360 (min b b' - s)
  have hs : s + (90 - δ) < min b b' := by
    unfold s
    rcases le_total a a' with h | h
    · rw [max_eq_right h]
      exact lt_min h₄ h₂
    · rw [max_eq_left h]
      exact lt_min h₁ h₃
  have hδ : 0 ≤ δ := hd₀.le
  have hg : 90 - δ < g := lt_min (by linarith) (by linarith)
  have hsub : s + g ≤ min b b' := by
    unfold g
    linarith [min_le_right (360 : ℝ) (min b b' - s)]
  have he := sixty_union_empty
    (sixty_vacant_sub hi (le_max_left a a') (hsub.trans (min_le_left _ _)))
    (sixty_vacant_sub hj (le_max_right a a') (hsub.trans (min_le_right _ _)))
  have hh := (sixty_gap_of_empty (by linarith) (min_le_left _ _) he).trans
    (sixty_edge_le L (show (⊤ : SimpleGraph (Fin q)).Adj i j from hij))
  linarith

private lemma sixty_slot_bound {q : ℕ} {δ : ℝ}
    (L : Fin q → Finset (Euc 2))
    (hgap : maxEdgeGap (⊤ : SimpleGraph (Fin q)) L ≤ 90 - δ)
    (hd₀ : 0 < δ) (hd : δ ≤ 90) (S : Finset (Fin q)) (c : ℝ)
    (a b : Fin q → ℝ) (l h l' h' : ℝ)
    (h₁ : l ≤ h) (h₂ : l' ≤ h') (hwin : l ≤ h' + δ)
    (ha : ∀ i ∈ S, a i ≤ h ∨ h' + δ ≤ h)
    (hb : ∀ i ∈ S, l' ≤ b i ∨ l' + δ ≤ l)
    (hv : ∀ i ∈ S, sixtyVacant (L i) (c + a i) (c + 90 + b i)) :
    ∑ i ∈ S, (sixtyClip l' h' (b i) + δ - sixtyClip l h (a i)) ≤
      h' + δ - l := by
  let A := fun i => sixtyClip l h (a i)
  let B := fun i => sixtyClip l' h' (b i)
  have hc : ∀ i ∈ S, A i < B i + δ →
      l ≤ A i ∧ B i ≤ h' ∧ a i ≤ A i ∧ B i ≤ b i := by
    intro i hi hpos
    exact sixty_clip_properties h₁ h₂ (ha i hi) (hb i hi) hpos
  apply sixty_interval_pack A (fun i => B i + δ) S l (h' + δ) hwin
  · intro i hi hpos
    obtain ⟨hl, hu, _, _⟩ := hc i hi hpos
    exact ⟨hl, by linarith⟩
  · intro i hi j hj hij hi' hj' hij' hji'
    obtain ⟨_, _, hai, hbi⟩ := hc i hi hi'
    obtain ⟨_, _, haj, hbj⟩ := hc j hj hj'
    change A i < B i + δ at hi'
    change A j < B j + δ at hj'
    change A i < B j + δ at hij'
    change A j < B i + δ at hji'
    exact sixty_joint_vacancy L hgap hd₀ hd hij (hv i hi) (hv j hj)
      (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 800000 in
private lemma sixty_clique_packing {q : ℕ} {ε δ : ℝ}
    (he : 0 < ε) (he' : ε ≤ 30) (hd : 0 < δ)
    {C : Set (Euc 2)} (hf : sixtyFramed C ε)
    (L : Fin q → Finset (Euc 2)) (hL : ∀ i, IsFourUnitIllum C (L i))
    (hgap : maxEdgeGap (⊤ : SimpleGraph (Fin q)) L ≤ 90 - δ)
    (hq : 12 < q) :
    4 * (q : ℝ) * δ ≤ 12 * ε + 48 * δ := by
  have hd' : δ ≤ 90 := by
    have hh := sixty_max_nonneg (sixty_clique_edge (q := q) (by omega)) L
    linarith
  choose j x y z w hframe using fun i => hf (L i) (hL i)
  let S := fun r : Fin 3 => Finset.univ.filter fun i : Fin q => j i = r
  have hrot : ∀ r : Fin 3, 4 * ((S r).card : ℝ) * δ ≤ 4 * ε + 16 * δ := by
    intro r
    have hmem : ∀ i ∈ S r, sixtyFrame (L i) ε r (x i) (y i) (z i) (w i) := by
      intro i hi
      rw [← (Finset.mem_filter.mp hi).2]
      exact hframe i
    have h₀ := sixty_slot_bound L hgap hd hd' (S r)
      (120 * (r : ℝ) + 60) x y
      (-ε / 2 - 2 * δ) (ε / 2) (-ε / 2 - 3 * δ) (ε / 2 + 3 * δ)
      (by linarith) (by linarith) (by linarith)
      (fun i hi => Or.inl (hmem i hi).1)
      (fun _ _ => Or.inr (by linarith))
      (by
        intro i hi
        rw [show 120 * (r : ℝ) + 60 + 90 = 120 * (r : ℝ) + 150 by ring]
        exact (hmem i hi).2.2.1)
    have h₁ := sixty_slot_bound L hgap hd hd' (S r)
      (120 * (r : ℝ) + 150) y z
      (-ε / 2 - 3 * δ) (ε / 2 + 3 * δ) (-ε / 2) (ε / 2 + 2 * δ)
      (by linarith) (by linarith) (by linarith)
      (fun _ _ => Or.inr (by linarith))
      (fun i hi => Or.inl (hmem i hi).2.1)
      (by
        intro i hi
        rw [show 120 * (r : ℝ) + 150 + 90 = 120 * (r : ℝ) + 240 by ring]
        exact (hmem i hi).2.2.2.1)
    have h₂ := sixty_slot_bound L hgap hd hd' (S r)
      (120 * (r : ℝ) + 240) z w
      (-ε / 2) (ε / 2 + 2 * δ) (-ε / 2 - δ) (ε / 2 + δ)
      (by linarith) (by linarith) (by linarith)
      (fun _ _ => Or.inr (by linarith))
      (fun _ _ => Or.inr (by linarith))
      (by
        intro i hi
        rw [show 120 * (r : ℝ) + 240 + 90 = 120 * (r : ℝ) + 330 by ring]
        exact (hmem i hi).2.2.2.2.1)
    have h₃ := sixty_slot_bound L hgap hd hd' (S r)
      (120 * (r : ℝ) + 330) w x
      (-ε / 2 - δ) (ε / 2 + δ) (-ε / 2 - 2 * δ) (ε / 2)
      (by linarith) (by linarith) (by linarith)
      (fun _ _ => Or.inr (by linarith))
      (fun _ _ => Or.inr (by linarith))
      (by
        intro i hi
        rw [show 120 * (r : ℝ) + 330 + 90 = 120 * (r : ℝ) + 420 by ring]
        exact (hmem i hi).2.2.2.2.2)
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, nsmul_eq_mul] at h₀ h₁ h₂ h₃
    linarith only [h₀, h₁, h₂, h₃]
  have hcard : ∑ r : Fin 3, ((S r).card : ℝ) = (q : ℝ) := by
    have hh : ∑ r : Fin 3, ∑ i : Fin q,
        (if j i = r then (1 : ℝ) else 0) = (q : ℝ) := by
      rw [Finset.sum_comm]
      simp
    simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one] at hh
    exact hh
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun r (_ : r ∈ (Finset.univ : Finset (Fin 3))) => hrot r)
  rw [← Finset.sum_mul, ← Finset.mul_sum, hcard] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  linarith

private lemma sixty_clique_fine {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 12 < q) :
    deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ≤
      3 * (φ - 60) / ((q : ℝ) - 12) := by
  let ε := φ - 60
  have he : 0 < ε := by unfold ε; linarith
  have he' : ε ≤ 30 := by unfold ε; linarith
  have hq' : 12 < (q : ℝ) := by exact_mod_cast hq
  have hden : 0 < (q : ℝ) - 12 := by linarith
  obtain ⟨C, hC, ha, hf, _⟩ := sixty_tangent_example ε he.le he'
  have ha' : HasMinLightAngle C φ := by
    rwa [show 60 + ε = φ by unfold ε; ring] at ha
  obtain ⟨M, hM⟩ := sixty_four_exists hC
  have hedge := sixty_clique_edge (q := q) (by omega)
  change sixtyGain (⊤ : SimpleGraph (Fin q)) IsFourUnitIllum φ ≤
    3 * ε / ((q : ℝ) - 12)
  apply sixty_upper hedge (fun _ => C) (fun _ => ⟨hC, ha'⟩)
    ⟨fun _ => M, fun _ => hM⟩
  intro L hL
  let δ := 90 - maxEdgeGap (⊤ : SimpleGraph (Fin q)) L
  have hbound : δ ≤ 3 * ε / ((q : ℝ) - 12) := by
    by_cases hd : 0 < δ
    · have hp := sixty_clique_packing he he' hd hf L hL (by unfold δ; linarith) hq
      apply (le_div_iff₀ hden).mpr
      nlinarith
    · exact le_trans (le_of_not_gt hd) (by positivity)
  unfold δ at hbound
  linarith

private lemma sixty_degenerate_lower {V : Type} [Fintype V] {G : SimpleGraph V}
    {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (he : HasEdge G) (hd : IsDegenerate G (q - 1)) :
    3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) < deltaBodyAngle φ G := by
  obtain ⟨g, hg, hw⟩ := sixty_degenerate_grid hφ hφ' hq hd
  exact hg.trans_le (sixty_lower he (sixty_body_exists hφ hφ')
    (sixty_forget_antipodal hw))

private lemma sixty_clique_bounds {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 12 < q) :
    3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) <
      deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ∧
    deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ≤
      min (90 / (q : ℝ)) (3 * (φ - 60) / ((q : ℝ) - 12)) := by
  have hq₂ : 2 ≤ q := by omega
  exact ⟨sixty_degenerate_lower hφ hφ' hq₂ (sixty_clique_edge hq₂)
    (sixty_clique_degenerate q),
    le_min (sixty_clique_coarse hφ hφ' hq₂) (sixty_clique_fine hφ hφ' hq)⟩

private lemma sixty_squeeze {q ε δ D : ℝ}
    (he : 0 < ε) (he' : ε ≤ 30) (hd : 0 < δ)
    (hq : 12 + 12 / δ < q)
    (hl : 3 * ε / (q + ε / 10) < D)
    (hu : D ≤ 3 * ε / (q - 12)) :
    |q * D / (3 * ε) - 1| < δ := by
  have hdiv : 0 < 12 / δ := by positivity
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q - 12 := by linarith
  have hq₂ : 0 < q + ε / 10 := by positivity
  have hε₃ : 0 < 3 * ε := by positivity
  have hsmall : 12 < (q - 12) * δ := by
    apply (div_lt_iff₀ hd).mp
    linarith
  have hlow : 1 - δ < q / (q + ε / 10) := by
    apply (lt_div_iff₀ hq₂).mpr
    nlinarith [mul_pos hd he]
  have hupp : q / (q - 12) < 1 + δ := by
    apply (div_lt_iff₀ hq₁).mpr
    nlinarith
  have hlow' : q / (q + ε / 10) < q * D / (3 * ε) := by
    apply (div_lt_div_iff₀ hq₂ hε₃).mpr
    have h := (div_lt_iff₀ hq₂).mp hl
    nlinarith [mul_lt_mul_of_pos_left h hq₀]
  have hupp' : q * D / (3 * ε) ≤ q / (q - 12) := by
    apply (div_le_div_iff₀ hε₃ hq₁).mpr
    have h := (le_div_iff₀ hq₁).mp hu
    nlinarith [mul_le_mul_of_nonneg_left h hq₀.le]
  rw [abs_lt]
  constructor <;> linarith

private lemma sixty_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ φ : ℝ, 60 < φ → φ ≤ 90 →
      |(q : ℝ) * deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) / (3 * (φ - 60)) - 1| < δ := by
  intro δ hd
  obtain ⟨Q, hQ⟩ := exists_nat_gt (12 + 12 / δ)
  refine ⟨Q, ?_⟩
  intro q hq φ hφ hφ'
  have hq' : 12 + 12 / δ < (q : ℝ) := hQ.trans_le (by exact_mod_cast hq)
  have hq₁ : 12 < (q : ℝ) := by linarith [show 0 < 12 / δ by positivity]
  have hq₂ : 12 < q := by exact_mod_cast hq₁
  obtain ⟨hl, hu⟩ := sixty_clique_bounds hφ hφ' hq₂
  exact sixty_squeeze (by linarith) (by linarith) hd hq' hl
    (hu.trans (min_le_right _ _))

end Clique

section Projection

private lemma sixty_ortho_action (U : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    ∃ (θ₀ s : ℝ), (s = 1 ∨ s = -1) ∧
      ∀ θ : ℝ, U (unitVecDeg θ) = unitVecDeg (θ₀ + s * θ) := by
  have he0_norm : ‖U (unitVecDeg 0)‖ = 1 := by
    rw [U.norm_map, unitVecDeg_norm]
  have he1_norm : ‖U (unitVecDeg 90)‖ = 1 := by
    rw [U.norm_map, unitVecDeg_norm]
  obtain ⟨θ₀, _, hθ₀⟩ := exists_angle_unitVecDeg he0_norm
  obtain ⟨φ, _, hφ⟩ := exists_angle_unitVecDeg he1_norm
  have horth : inner ℝ (unitVecDeg θ₀) (unitVecDeg φ) = 0 := by
    rw [← hθ₀, ← hφ, U.inner_map_map, unitVecDeg_inner]
    rw [show degToRad (0 - 90) = -(Real.pi / 2) by unfold degToRad; ring,
      Real.cos_neg, Real.cos_pi_div_two]
  rw [unitVecDeg_inner, ← Real.sin_pi_div_two_sub, Real.sin_eq_zero_iff] at horth
  obtain ⟨k, hk⟩ := horth
  have hdiff : θ₀ - φ = 180 * ((-k : ℤ) : ℝ) + 90 := by
    unfold degToRad at hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast
    field_simp [hpi] at hk ⊢
    linarith
  have hdiff' : ∃ m : ℤ, θ₀ - φ = 180 * (m : ℝ) + 90 := ⟨-k, hdiff⟩
  obtain ⟨k', hk'⟩ := hdiff'
  clear k hk hdiff
  rename_i _
  have hdiff := hk'
  have hk_dummy := k'
  clear hk_dummy
  have hdecomp : ∀ θ : ℝ,
      unitVecDeg θ = Real.cos (degToRad θ) • unitVecDeg 0 +
        Real.sin (degToRad θ) • unitVecDeg 90 := by
    intro θ
    ext i; fin_cases i
    · change Real.cos (degToRad θ) = Real.cos (degToRad θ) * Real.cos (degToRad 0) +
        Real.sin (degToRad θ) * Real.cos (degToRad 90)
      rw [show degToRad 0 = 0 by unfold degToRad; ring, degToRad_90,
        Real.cos_zero, Real.cos_pi_div_two]; ring
    · change Real.sin (degToRad θ) = Real.cos (degToRad θ) * Real.sin (degToRad 0) +
        Real.sin (degToRad θ) * Real.sin (degToRad 90)
      rw [show degToRad 0 = 0 by unfold degToRad; ring, degToRad_90,
        Real.sin_zero, Real.sin_pi_div_two]; ring
  by_cases heven : k' % 2 = 0
  · refine ⟨θ₀, -1, Or.inr rfl, ?_⟩
    have hφ_eq : unitVecDeg φ = unitVecDeg (θ₀ - 90) := by
      have hk2 : k' = 2 * (k' / 2) := by omega
      have h1 : φ = (θ₀ - 90) + 360 * ((-(k' / 2) : ℤ) : ℝ) := by
        have hkR : (k' : ℝ) = 2 * ((k' / 2 : ℤ) : ℝ) := by exact_mod_cast hk2
        push_cast; linarith
      rw [h1, sixty_period]
    intro θ
    rw [hdecomp θ, map_add, map_smul, map_smul, hθ₀, hφ, hφ_eq]
    ext i; fin_cases i
    · change Real.cos (degToRad θ) * Real.cos (degToRad θ₀) +
        Real.sin (degToRad θ) * Real.cos (degToRad (θ₀ - 90)) =
        Real.cos (degToRad (θ₀ + -1 * θ))
      rw [degToRad_sub, degToRad_90, Real.cos_sub_pi_div_two,
        show degToRad (θ₀ + -1 * θ) = degToRad θ₀ - degToRad θ by unfold degToRad; ring,
        Real.cos_sub]; ring
    · change Real.cos (degToRad θ) * Real.sin (degToRad θ₀) +
        Real.sin (degToRad θ) * Real.sin (degToRad (θ₀ - 90)) =
        Real.sin (degToRad (θ₀ + -1 * θ))
      rw [degToRad_sub, degToRad_90, Real.sin_sub_pi_div_two,
        show degToRad (θ₀ + -1 * θ) = degToRad θ₀ - degToRad θ by unfold degToRad; ring,
        Real.sin_sub]; ring
  · refine ⟨θ₀, 1, Or.inl rfl, ?_⟩
    have hφ_eq : unitVecDeg φ = unitVecDeg (θ₀ + 90) := by
      have hk2 : k' = 2 * (k' / 2) + 1 := by omega
      have h1 : φ = (θ₀ + 90) + 360 * ((-(k' / 2) - 1 : ℤ) : ℝ) := by
        have hkR : (k' : ℝ) = 2 * ((k' / 2 : ℤ) : ℝ) + 1 := by exact_mod_cast hk2
        push_cast; linarith
      rw [h1, sixty_period]
    intro θ
    rw [hdecomp θ, map_add, map_smul, map_smul, hθ₀, hφ, hφ_eq]
    ext i; fin_cases i
    · change Real.cos (degToRad θ) * Real.cos (degToRad θ₀) +
        Real.sin (degToRad θ) * Real.cos (degToRad (θ₀ + 90)) =
        Real.cos (degToRad (θ₀ + 1 * θ))
      rw [degToRad_add, degToRad_90, Real.cos_add_pi_div_two,
        show degToRad (θ₀ + 1 * θ) = degToRad θ₀ + degToRad θ by unfold degToRad; ring,
        Real.cos_add]; ring
    · change Real.cos (degToRad θ) * Real.sin (degToRad θ₀) +
        Real.sin (degToRad θ) * Real.sin (degToRad (θ₀ + 90)) =
        Real.sin (degToRad (θ₀ + 1 * θ))
      rw [degToRad_add, degToRad_90, Real.sin_add_pi_div_two,
        show degToRad (θ₀ + 1 * θ) = degToRad θ₀ + degToRad θ by unfold degToRad; ring,
        Real.sin_add]; ring

private lemma sixty_isometry_preserves_angle (U : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    {C : Set (Euc 2)} {φ : ℝ}
    (hC : IsConvexBody C) (hangle : HasMinLightAngle C φ) :
    IsConvexBody (U '' C) ∧ HasMinLightAngle (U '' C) φ := by
  refine ⟨hC.affine_image U.toLinearEquiv.toAffineEquiv, ?_⟩
  obtain ⟨θ₀, s, hs, hU⟩ := sixty_ortho_action U
  have hill_map : ∀ {u z : Euc 2}, Illuminates C u z → Illuminates (U '' C) (U u) (U z) := by
    rintro u z ⟨hu, t, ht, hzt⟩
    refine ⟨fun h => hu (U.injective (h.trans (map_zero U).symm)), t, ht, ?_⟩
    rw [← map_smul, ← map_add]
    have hhi : U '' interior C = interior (U '' C) := U.toHomeomorph.image_interior C
    rw [← hhi]
    exact ⟨z + t • u, hzt, rfl⟩
  intro z' hz'
  have hhf : U '' frontier C = frontier (U '' C) := U.toHomeomorph.image_frontier C
  rw [← hhf] at hz'
  obtain ⟨z, hz, rfl⟩ := hz'
  obtain ⟨a, ha⟩ := hangle z hz
  rcases hs with rfl | rfl
  · refine ⟨θ₀ + a, ?_⟩
    rintro u ⟨θ, ⟨h1, h2⟩, rfl⟩
    have hm := ha ⟨θ - θ₀, ⟨by linarith, by linarith⟩, rfl⟩
    have hu_eq : U (unitVecDeg (θ - θ₀)) = unitVecDeg θ := by
      rw [hU (θ - θ₀), show θ₀ + 1 * (θ - θ₀) = θ by ring]
    exact ⟨unitVecDeg_norm θ, hu_eq ▸ hill_map hm.2⟩
  · refine ⟨θ₀ - a - φ, ?_⟩
    rintro u ⟨θ, ⟨h1, h2⟩, rfl⟩
    have hm := ha ⟨θ₀ - θ, ⟨by linarith, by linarith⟩, rfl⟩
    have hu_eq : U (unitVecDeg (θ₀ - θ)) = unitVecDeg θ := by
      rw [hU (θ₀ - θ), show θ₀ + -1 * (θ₀ - θ) = θ by ring]
    exact ⟨unitVecDeg_norm θ, hu_eq ▸ hill_map hm.2⟩

private lemma sixty_common_isometry {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) {K : Set (Euc (n + 2))}
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    {φ : ℝ} (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ) :
    ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π),
      ∀ p ∈ vertSet (π '' K), ∃ z₀ ∈ fiber π K p,
        IsConvexBody (ι ⁻¹' fiberInKer π K z₀) ∧
        HasMinLightAngle (ι ⁻¹' fiberInKer π K z₀) φ ∧
        HasFullFiber π K p := by
  have hVne : (vertSet (π '' K)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hch := hpoly.convexHull_extremePoints
    change convexHull ℝ (vertSet (π '' K)) = π '' K at hch
    rw [hemp, convexHull_empty] at hch
    obtain ⟨x, hx⟩ := hB.nonempty
    rw [← hch] at hx
    exact hx
  obtain ⟨p₀, hp₀⟩ := hVne
  obtain ⟨ι, _, _, _, _⟩ := hfib p₀ hp₀
  refine ⟨ι, fun p hp => ?_⟩
  obtain ⟨ι_p, z₀, hz₀, hbody_p, hangle_p⟩ := hfib p hp
  let U : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := ι_p.trans ι.symm
  have himg : ι ⁻¹' fiberInKer π K z₀ = U '' (ι_p ⁻¹' fiberInKer π K z₀) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_image, U, LinearIsometryEquiv.trans_apply]
    constructor
    · intro hv
      refine ⟨ι_p.symm (ι v), ?_, ?_⟩
      · simpa using hv
      · simp
    · rintro ⟨w, hw, rfl⟩
      simpa using hw
  obtain ⟨hbody, hangle⟩ := sixty_isometry_preserves_angle U hbody_p hangle_p
  rw [← himg] at hbody hangle
  have hfull : HasFullFiber π K p := by
    refine ⟨z₀, hz₀, ?_⟩
    have hker_eq : fiberInKer π K z₀ = ι '' (ι ⁻¹' fiberInKer π K z₀) :=
      (Set.image_preimage_eq _ ι.surjective).symm
    rw [hker_eq]
    exact hbody.affine_image ι.toLinearEquiv.toAffineEquiv
  exact ⟨z₀, hz₀, hbody, hangle, hfull⟩

private lemma sixty_relIllum_of_illum_fiber {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p)
    {v d : Euc 2}
    (hill : Illuminates (ι ⁻¹' fiberInKer π K z₀) d v) :
    RelIlluminates (fiber π K p) (ι d : Euc (n + 2)) (z₀ + (ι v : Euc (n + 2))) := by
  rcases hill with ⟨hd_ne, s, hs, hvs⟩
  have hιd_ne : (ι d : Euc (n + 2)) ≠ 0 := by
    intro h
    have h0 : ι d = 0 := Subtype.ext h
    exact hd_ne (ι.injective (h0.trans (map_zero ι).symm))
  refine ⟨hιd_ne, s, hs, ?_⟩
  have hmem_fib : z₀ + (ι (v + s • d) : Euc (n + 2)) ∈ fiber π K p := by
    have hvsm : v + s • d ∈ ι ⁻¹' fiberInKer π K z₀ := interior_subset hvs
    refine ⟨hvsm, ?_⟩
    show π (z₀ + (ι (v + s • d) : Euc (n + 2))) = p
    rw [map_add, (ι (v + s • d)).property, add_zero]
    exact hz₀.2
  have heq : (z₀ + (ι v : Euc (n + 2))) + s • (ι d : Euc (n + 2)) =
      z₀ + (ι (v + s • d) : Euc (n + 2)) := by
    rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
    abel
  rw [heq]
  refine ⟨⟨z₀ + (ι (v + s • d) : Euc (n + 2)), subset_affineSpan ℝ _ hmem_fib⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (v + s • d) hvs
  refine ⟨Metric.ball (z₀ + (ι (v + s • d) : Euc (n + 2))) r, Metric.ball_mem_nhds _ hr, ?_⟩
  rintro ⟨w, hw_span⟩ hw_ball
  change w ∈ Metric.ball (z₀ + (ι (v + s • d) : Euc (n + 2))) r at hw_ball
  have hsub_aff : affineSpan ℝ (fiber π K p) ≤
      AffineSubspace.mk' z₀ (LinearMap.ker π) := by
    refine affineSpan_le.mpr fun x hx => ?_
    change x -ᵥ z₀ ∈ LinearMap.ker π
    rw [vsub_eq_sub, LinearMap.mem_ker, map_sub, hx.2, hz₀.2, sub_self]
  have hw_ker : w - z₀ ∈ LinearMap.ker π := hsub_aff hw_span
  let u : Euc 2 := ι.symm ⟨w - z₀, hw_ker⟩
  have hu_eq : z₀ + (ι u : Euc (n + 2)) = w := by
    have : (ι u : Euc (n + 2)) = w - z₀ := by simp [u]
    rw [this]; abel
  have hu_ball : u ∈ Metric.ball (v + s • d) r := by
    rw [Metric.mem_ball, dist_eq_norm] at hw_ball ⊢
    have hdiff : w - (z₀ + (ι (v + s • d) : Euc (n + 2))) =
        (ι (u - (v + s • d)) : Euc (n + 2)) := by
      rw [← hu_eq, map_sub, Submodule.coe_sub]; abel
    rw [hdiff] at hw_ball
    change ‖ι (u - (v + s • d))‖ < r at hw_ball
    rwa [ι.norm_map] at hw_ball
  have hu_C : u ∈ ι ⁻¹' fiberInKer π K z₀ := interior_subset (hball hu_ball)
  change w ∈ fiber π K p
  rw [← hu_eq]
  refine ⟨hu_C, ?_⟩
  show π (z₀ + (ι u : Euc (n + 2))) = p
  rw [map_add, (ι u).property, add_zero]
  exact hz₀.2

private lemma sixty_fiber_rel_of_illum {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p)
    (hC : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {L : Finset (Euc 2)} (hLunit : ∀ d ∈ L, ‖d‖ = 1)
    (hLill : IlluminatesSet (ι ⁻¹' fiberInKer π K z₀) L (frontier (ι ⁻¹' fiberInKer π K z₀))) :
    L.Nonempty ∧ ∀ z ∈ fiber π K p, ∃ d ∈ L, RelIlluminates (fiber π K p) (ι d : Euc (n + 2)) z := by
  have hfr_ne : (frontier (ι ⁻¹' fiberInKer π K z₀)).Nonempty := by
    have : Nontrivial (Euc 2) := ⟨⟨0, unitVecDeg 0, fun h => by
      have := unitVecDeg_norm 0; rw [← h, norm_zero] at this; norm_num at this⟩⟩
    obtain ⟨x, hx⟩ := hC.nonempty
    have hch := closure_convexHull_extremePoints hC.isCompact hC.convex
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hext : (ι ⁻¹' fiberInKer π K z₀).extremePoints ℝ = ∅ :=
      Set.subset_eq_empty hC.extremePoints_subset_frontier hemp
    rw [hext, convexHull_empty, closure_empty] at hch
    rw [← hch] at hx
    exact hx
  obtain ⟨x₀, hx₀⟩ := hfr_ne
  obtain ⟨d₀, hd₀L, _⟩ := hLill x₀ hx₀
  refine ⟨⟨d₀, hd₀L⟩, fun z hz => ?_⟩
  have hker : z - z₀ ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
  let v : Euc 2 := ι.symm ⟨z - z₀, hker⟩
  have hv_eq : z₀ + (ι v : Euc (n + 2)) = z := by
    have : (ι v : Euc (n + 2)) = z - z₀ := by simp [v]
    rw [this]; abel
  have hv_C : v ∈ ι ⁻¹' fiberInKer π K z₀ := by
    change z₀ + (ι v : Euc (n + 2)) ∈ K
    rw [hv_eq]; exact hz.1
  by_cases hv_int : v ∈ interior (ι ⁻¹' fiberInKer π K z₀)
  · have hd₀_ne : d₀ ≠ 0 := fun h => by
      have := hLunit d₀ hd₀L; rw [h, norm_zero] at this; norm_num at this
    exact ⟨d₀, hd₀L, hv_eq ▸ sixty_relIllum_of_illum_fiber π ι hz₀
      (illuminates_of_mem_interior hd₀_ne hv_int)⟩
  · have hv_fr : v ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
      rw [hC.frontier_eq_sdiff]; exact ⟨hv_C, hv_int⟩
    obtain ⟨d, hdL, hdv⟩ := hLill v hv_fr
    exact ⟨d, hdL, hv_eq ▸ sixty_relIllum_of_illum_fiber π ι hz₀ hdv⟩

private lemma sixty_margin_of_edge_gap {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {α g_gap : ℝ}
    (hα0 : 0 ≤ α) (hg0 : 0 ≤ g_gap) (hg180 : g_gap < 180) (hsum : α + g_gap < 180) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (z : Euc (n + 2)) (M : Finset (Euc 2)),
        HasRestrictedNormalArcBound π K z α →
        M.Nonempty → (∀ d ∈ M, ‖d‖ = 1) → circularGapDeg M ≤ g_gap →
        ∃ d ∈ M, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c := by
  let β := degToRad (α / 2)
  let γ := Real.cos (degToRad (g_gap / 2))
  have hβ0 : 0 ≤ β := by unfold β degToRad; positivity
  have hβlt : β < Real.pi / 2 := by unfold β degToRad; nlinarith [Real.pi_pos]
  have hγgt : Real.sin β < γ := by
    unfold β γ
    rw [← Real.cos_pi_div_two_sub]
    have hsub : Real.pi / 2 - degToRad (α / 2) = degToRad (90 - α / 2) := by
      unfold degToRad; ring
    rw [hsub]
    apply Real.strictAntiOn_cos
    · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
    · unfold degToRad; constructor <;> nlinarith [Real.pi_pos]
    · unfold degToRad; nlinarith [Real.pi_pos]
  have hγle : γ ≤ 1 := Real.cos_le_one _
  have hc_pos : 0 < Real.cos (Real.arccos γ + β) := by
    have h1 : Real.arccos γ < Real.arccos (Real.sin β) :=
      Real.arccos_lt_arccos (by linarith [Real.neg_one_le_sin β]) hγgt hγle
    have h2 : Real.arccos (Real.sin β) = Real.pi / 2 - β := by
      rw [← Real.cos_pi_div_two_sub, Real.arccos_cos (by linarith) (by linarith)]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.arccos_nonneg γ]
    · linarith
  refine ⟨Real.cos (Real.arccos γ + β), hc_pos, fun z M harc hMne hMunit hMgap => ?_⟩
  have hγle_in : γ ≤ centeredInradius M :=
    cos_half_gap_le_centeredInradius hMne hg0 hg180 hMgap
  exact cap_margin_test π ι hβ0 hβlt harc hMne hMunit hγgt hγle_in

private lemma sixty_projection_bridge {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    {φ α g : ℝ} (_hφ : 60 < φ) (_hφ' : φ ≤ 90)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    (hα : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hw : sixtyWorks (polytopeGraph (π '' K)) IsFourUnitIllum φ g)
    (hgain : α < 90 + g) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, hι⟩ := sixty_common_isometry π hB hpoly hfib
  choose z₀ hz₀ hC hangle hfull using fun p : vertSet (π '' K) => hι p.1 p.2
  obtain ⟨L, hL, hLgap⟩ := hw (fun p => ι ⁻¹' fiberInKer π K (z₀ p)) (fun p => ⟨hC p, hangle p⟩)
  let L_u : Euc n → Finset (Euc 2) := fun p =>
    if hp : p ∈ vertSet (π '' K) then L ⟨p, hp⟩ else ∅
  let W_u : Euc n → Finset (Euc (n + 2)) := fun _ => ∅
  have hcm : IsCompatibleMatching (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 :=
    ⟨fun i => Fin.elim0 i, fun x => by cases x with | inl i => exact Fin.elim0 i | inr i => exact Fin.elim0 i⟩
  have hunm_eq : unmatchedVerts (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 = vertSet (π '' K) := by
    ext x; simp [unmatchedVerts]
  have hrel_all : ∀ p : vertSet (π '' K), (L p).Nonempty ∧
      ∀ z ∈ fiber π K p.1, ∃ d ∈ L p, RelIlluminates (fiber π K p.1) (ι d : Euc (n + 2)) z :=
    fun p => sixty_fiber_rel_of_illum π ι (hz₀ p) (hC p) (hL p).2.1 (hL p).2.2
  have hmargin_ex : ∃ c : ℝ, 0 < c ∧
      ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      ∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        p.1 ∈ minExposedFace (π '' K) (π z) → q.1 ∈ minExposedFace (π '' K) (π z) →
        ∃ v ∈ ({p.1, q.1} : Set (Euc n)),
          (∃ i : Fin 0, (v = Fin.elim0 i ∨ v = Fin.elim0 i) ∧
            ∃ d ∈ (Fin.elim0 : Fin 0 → Finset (Euc 2)) i,
              ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) ∨
          (v ∈ unmatchedVerts (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 ∧
            ∃ d ∈ L_u v, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) := by
    by_cases hedge : HasEdge (polytopeGraph (π '' K))
    · obtain ⟨p₁, q₁, hpq₁⟩ := hedge
      have hg0 : 0 ≤ 90 - g := (sixty_gap_nonneg _).trans (hLgap p₁ q₁ hpq₁)
      have hg180 : 90 - g < 180 := by linarith
      have hsum : α + (90 - g) < 180 := by linarith
      obtain ⟨c, hc, hcmarg⟩ := sixty_margin_of_edge_gap π ι hα hg0 hg180 hsum
      refine ⟨c, hc, fun z hz_ext hz_nv p q hadj _ _ => ?_⟩
      have hMne : (L p ∪ L q).Nonempty := (hrel_all p).1.mono Finset.subset_union_left
      have hMunit : ∀ d ∈ L p ∪ L q, ‖d‖ = 1 := fun d hd => by
        rcases Finset.mem_union.mp hd with h | h
        · exact (hL p).2.1 d h
        · exact (hL q).2.1 d h
      obtain ⟨d, hdM, hdu⟩ := hcmarg z (L p ∪ L q) (harc z hz_ext hz_nv) hMne hMunit (hLgap p q hadj)
      rcases Finset.mem_union.mp hdM with hdp | hdq
      · refine ⟨p.1, Set.mem_insert _ _, Or.inr ⟨by rw [hunm_eq]; exact p.2, d, ?_, hdu⟩⟩
        simpa [L_u, p.2] using hdp
      · refine ⟨q.1, Set.mem_insert_of_mem _ (Set.mem_singleton _), Or.inr ⟨by rw [hunm_eq]; exact q.2, d, ?_, hdu⟩⟩
        simpa [L_u, q.2] using hdq
    · refine ⟨1, one_pos, fun _ _ _ p q hadj _ _ => False.elim (hedge ⟨p, q, hadj⟩)⟩
  obtain ⟨c, hc, hmargin⟩ := hmargin_ex
  have hmain := inward_tilt_global_matching hn (by omega) π hπ ι hK hB hpoly
    (fun p hp => hfull ⟨p, hp⟩) Fin.elim0 Fin.elim0 hcm Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) L_u W_u
    (fun p hp d hd => by
      have hp' : p ∈ vertSet (π '' K) := by rw [← hunm_eq]; exact hp
      simp only [L_u, hp', ↓reduceDIte] at hd
      exact (hL ⟨p, hp'⟩).2.1 d hd)
    (fun p hp z hz => by
      have hp' : p ∈ vertSet (π '' K) := by rw [← hunm_eq]; exact hp
      obtain ⟨d, hd, hrel⟩ := (hrel_all ⟨p, hp'⟩).2 z hz
      exact Or.inr ⟨d, by simpa [L_u, hp'] using hd, hrel⟩)
    hc hmargin
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hmain
  let S_unm := (hpoly.extremePoints_finite.subset
    (Set.sdiff_subset : unmatchedVerts (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 ⊆
      vertSet (π '' K))).toFinset
  have hS_le : ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) ≤ 4 * S_unm.card := by
    calc ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)
        ≤ ∑ _p ∈ S_unm, 4 := by
          apply Finset.sum_le_sum
          intro p hp
          have hp' : p ∈ vertSet (π '' K) := by
            rw [← hunm_eq]
            exact (hpoly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset.mp hp
          simp only [L_u, W_u, hp', ↓reduceDIte, Finset.card_empty, add_zero]
          exact (hL ⟨p, hp'⟩).1
      _ = 4 * S_unm.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hS_card : S_unm.card = (vertSet (π '' K)).ncard := by
    have hcoe : (S_unm : Set (Euc n)) = vertSet (π '' K) := by
      simp [S_unm, unmatchedVerts]
    rw [← Set.ncard_coe_finset S_unm, hcoe]
  exact hmain.trans (hS_card ▸ hS_le)

private lemma sixty_unitVec_continuous : Continuous unitVecDeg := by
  unfold unitVecDeg degToRad
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp <|
    continuous_pi fun i => by
      fin_cases i
      · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
      · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)

private lemma sixty_max_light_interval {C : Set (Euc 2)} {φ : ℝ}
    (hC : IsConvexBody C) (hφ : 60 < φ)
    {z : Euc 2} (hz : z ∈ frontier C)
    {a : ℝ} (ha : openArcDeg a φ ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z}) :
    ∃ l r : ℝ, φ ≤ r - l ∧ r - l ≤ 180 ∧
      (∀ θ : ℝ, l < θ → θ < r → Illuminates C (unitVecDeg θ) z) ∧
      (∀ ψ : ℝ, r + 90 < ψ → ψ < l + 270 →
        ∀ y ∈ C, y ≠ z → inner ℝ (unitVecDeg ψ) (y - z) < 0) := by
  have hnot_opp : ∀ θ : ℝ, ¬ (Illuminates C (unitVecDeg θ) z ∧
      Illuminates C (unitVecDeg (θ + 180)) z) := by
    rintro θ ⟨h1, h2⟩
    rw [sixty_opposite] at h2
    have h0 := (convex_illuminating_dirs hC.convex hz hC.isClosed) h1 h2
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (1 / 2 : ℝ) • unitVecDeg θ + (1 / 2 : ℝ) • -unitVecDeg θ = 0 := by module
    rw [heq] at h0
    exact h0.1 rfl
  let Lset : Set ℝ := {θ : ℝ | Illuminates C (unitVecDeg θ) z}
  have hLopen : IsOpen Lset := (isOpen_illuminating_dirs C z).preimage sixty_unitVec_continuous
  let S_l : Set ℝ := {t : ℝ | t ≤ a ∧ ∀ θ : ℝ, t < θ → θ < a + φ → θ ∈ Lset}
  let S_r : Set ℝ := {t : ℝ | a + φ ≤ t ∧ ∀ θ : ℝ, a < θ → θ < t → θ ∈ Lset}
  have ha_mem : ∀ θ : ℝ, a < θ → θ < a + φ → θ ∈ Lset :=
    fun θ h1 h2 => (ha ⟨θ, ⟨h1, h2⟩, rfl⟩).2
  have hSl_ne : S_l.Nonempty := ⟨a, le_rfl, ha_mem⟩
  have hSr_ne : S_r.Nonempty := ⟨a + φ, le_rfl, ha_mem⟩
  have hSl_bdd : BddBelow S_l := by
    refine ⟨a + φ - 180, fun t ht => ?_⟩
    by_contra! hlt
    let θ₁ := (t + (a + φ - 180)) / 2
    exact hnot_opp θ₁ ⟨ht.2 θ₁ (by unfold θ₁; linarith) (by unfold θ₁; linarith),
      ht.2 (θ₁ + 180) (by unfold θ₁; linarith) (by unfold θ₁; linarith)⟩
  have hSr_bdd : BddAbove S_r := by
    refine ⟨a + 180, fun t ht => ?_⟩
    by_contra! hgt
    let θ₁ := (a + (t - 180)) / 2
    exact hnot_opp θ₁ ⟨ht.2 θ₁ (by unfold θ₁; linarith) (by unfold θ₁; linarith),
      ht.2 (θ₁ + 180) (by unfold θ₁; linarith) (by unfold θ₁; linarith)⟩
  let l := sInf S_l
  let r := sSup S_r
  have hl_le : l ≤ a := csInf_le hSl_bdd ⟨le_rfl, ha_mem⟩
  have hr_ge : a + φ ≤ r := le_csSup hSr_bdd ⟨le_rfl, ha_mem⟩
  have hcov : ∀ θ : ℝ, l < θ → θ < r → θ ∈ Lset := by
    intro θ h1 h2
    by_cases hmid : θ < a + φ
    · obtain ⟨t, ht, htl⟩ := exists_lt_of_csInf_lt hSl_ne h1
      exact ht.2 θ htl hmid
    · obtain ⟨t, ht, htr⟩ := exists_lt_of_lt_csSup hSr_ne h2
      exact ht.2 θ (by linarith) htr
  have hlen_le : r - l ≤ 180 := by
    by_contra! hgt
    let θ₁ := l + (r - l - 180) / 2
    exact hnot_opp θ₁ ⟨hcov θ₁ (by unfold θ₁; linarith) (by unfold θ₁; linarith),
      hcov (θ₁ + 180) (by unfold θ₁; linarith) (by unfold θ₁; linarith)⟩
  have hl_not : l ∉ Lset := by
    intro hl
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hLopen l hl
    have hmem : l - η / 2 ∈ S_l := by
      refine ⟨by linarith, fun θ h1 h2 => ?_⟩
      by_cases hle : θ ≤ l
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · exact hcov θ (lt_of_not_ge hle) (by linarith)
    linarith [csInf_le hSl_bdd hmem]
  have hr_not : r ∉ Lset := by
    intro hr
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hLopen r hr
    have hmem : r + η / 2 ∈ S_r := by
      refine ⟨by linarith, fun θ h1 h2 => ?_⟩
      by_cases hge : r ≤ θ
      · apply hball
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith
      · exact hcov θ (by linarith) (lt_of_not_ge hge)
    linarith [le_csSup hSr_bdd hmem]
  have hnormal_left : ∀ y ∈ C, inner ℝ (unitVecDeg (l + 270)) (y - z) ≤ 0 := by
    have hne : unitVecDeg l ≠ 0 := fun h => by
      have := unitVecDeg_norm l; rw [h, norm_zero] at this; norm_num at this
    have hnot_all := mt (illuminates_iff_forall_outwardNormal_neg hC hz hne).mpr hl_not
    push Not at hnot_all
    obtain ⟨N, hN, hNl_ge⟩ := hnot_all
    have hNl_le : N (unitVecDeg l) ≤ 0 := by
      have hcont : Continuous (fun x : ℝ => N (unitVecDeg x)) :=
        N.continuous_of_finiteDimensional.comp sixty_unitVec_continuous
      have hseq : Filter.Tendsto (fun n : ℕ => l + 15 / ((n : ℝ) + 1)) Filter.atTop (𝓝 l) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 := (tendsto_const_nhds (x := l)).add ((tendsto_const_nhds (x := (15 : ℝ))).mul h1)
        refine (by simpa using h2 : Filter.Tendsto _ _ (𝓝 l)).congr fun n => ?_
        ring
      apply le_of_tendsto (hcont.continuousAt.tendsto.comp hseq)
      refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < 15 / ((n : ℝ) + 1) := div_pos (by norm_num) hpos
      have hdiv_le : 15 / ((n : ℝ) + 1) ≤ 15 := by
        rw [div_le_iff₀ hpos]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hin : l + 15 / ((n : ℝ) + 1) ∈ Lset := hcov _ (by linarith) (by linarith)
      exact ((illuminates_iff_forall_outwardNormal_neg hC hz hin.1).mp hin N hN).le
    have hNl0 : N (unitVecDeg l) = 0 := le_antisymm hNl_le hNl_ge
    have hN_eq : ∀ v : Euc 2, N v = inner ℝ (unitVecDeg (l + 90)) v * N (unitVecDeg (l + 90)) := by
      intro v
      obtain ⟨c, d, hcd⟩ := sixty_axes l v
      have hdot : inner ℝ (unitVecDeg (l + 90)) v = d := by
        rw [hcd, inner_add_right, inner_smul_right, inner_smul_right, unitVecDeg_inner,
          unitVecDeg_inner, show l + 90 - l = (90 : ℝ) by ring, degToRad_90,
          Real.cos_pi_div_two, sub_self, show degToRad 0 = 0 by unfold degToRad; ring,
          Real.cos_zero]
        ring
      rw [hdot, hcd, map_add, map_smul, map_smul, hNl0, smul_eq_mul, smul_eq_mul]
      ring
    have hN90_neg : N (unitVecDeg (l + 90)) < 0 := by
      have hin30 : l + 30 ∈ Lset := hcov (l + 30) (by linarith) (by linarith)
      have hlt := (illuminates_iff_forall_outwardNormal_neg hC hz hin30.1).mp hin30 N hN
      rw [hN_eq (unitVecDeg (l + 30)), unitVecDeg_inner,
        show degToRad (l + 90 - (l + 30)) = Real.pi / 3 by unfold degToRad; ring,
        Real.cos_pi_div_three] at hlt
      linarith
    intro y hy
    have hNy : N (y - z) ≤ 0 := by rw [map_sub]; linarith [hN.2.2 y hy]
    rw [hN_eq (y - z)] at hNy
    have h270 : unitVecDeg (l + 270) = -unitVecDeg (l + 90) := by
      rw [show l + 270 = (l + 90) + 180 by ring, sixty_opposite]
    rw [h270, inner_neg_left]
    nlinarith
  have hnormal_right : ∀ y ∈ C, inner ℝ (unitVecDeg (r + 90)) (y - z) ≤ 0 := by
    have hne : unitVecDeg r ≠ 0 := fun h => by
      have := unitVecDeg_norm r; rw [h, norm_zero] at this; norm_num at this
    have hnot_all := mt (illuminates_iff_forall_outwardNormal_neg hC hz hne).mpr hr_not
    push Not at hnot_all
    obtain ⟨N, hN, hNr_ge⟩ := hnot_all
    have hNr_le : N (unitVecDeg r) ≤ 0 := by
      have hcont : Continuous (fun x : ℝ => N (unitVecDeg x)) :=
        N.continuous_of_finiteDimensional.comp sixty_unitVec_continuous
      have hseq : Filter.Tendsto (fun n : ℕ => r - 15 / ((n : ℝ) + 1)) Filter.atTop (𝓝 r) := by
        have h1 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 := (tendsto_const_nhds (x := r)).sub ((tendsto_const_nhds (x := (15 : ℝ))).mul h1)
        refine (by simpa using h2 : Filter.Tendsto _ _ (𝓝 r)).congr fun n => ?_
        ring
      apply le_of_tendsto (hcont.continuousAt.tendsto.comp hseq)
      refine Filter.Eventually.of_forall fun n => ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < 15 / ((n : ℝ) + 1) := div_pos (by norm_num) hpos
      have hdiv_le : 15 / ((n : ℝ) + 1) ≤ 15 := by
        rw [div_le_iff₀ hpos]; linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
      have hin : r - 15 / ((n : ℝ) + 1) ∈ Lset := hcov _ (by linarith) (by linarith)
      exact ((illuminates_iff_forall_outwardNormal_neg hC hz hin.1).mp hin N hN).le
    have hNr0 : N (unitVecDeg r) = 0 := le_antisymm hNr_le hNr_ge
    have hN_eq : ∀ v : Euc 2, N v = inner ℝ (unitVecDeg (r + 90)) v * N (unitVecDeg (r + 90)) := by
      intro v
      obtain ⟨c, d, hcd⟩ := sixty_axes r v
      have hdot : inner ℝ (unitVecDeg (r + 90)) v = d := by
        rw [hcd, inner_add_right, inner_smul_right, inner_smul_right, unitVecDeg_inner,
          unitVecDeg_inner, show r + 90 - r = (90 : ℝ) by ring, degToRad_90,
          Real.cos_pi_div_two, sub_self, show degToRad 0 = 0 by unfold degToRad; ring,
          Real.cos_zero]
        ring
      rw [hdot, hcd, map_add, map_smul, map_smul, hNr0, smul_eq_mul, smul_eq_mul]
      ring
    have hN90_pos : 0 < N (unitVecDeg (r + 90)) := by
      have hin30 : r - 30 ∈ Lset := hcov (r - 30) (by linarith) (by linarith)
      have hlt := (illuminates_iff_forall_outwardNormal_neg hC hz hin30.1).mp hin30 N hN
      rw [hN_eq (unitVecDeg (r - 30)), unitVecDeg_inner,
        show degToRad (r + 90 - (r - 30)) = Real.pi - Real.pi / 3 by unfold degToRad; ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] at hlt
      linarith
    intro y hy
    have hNy : N (y - z) ≤ 0 := by rw [map_sub]; linarith [hN.2.2 y hy]
    rw [hN_eq (y - z)] at hNy
    nlinarith
  refine ⟨l, r, by linarith, hlen_le, hcov, ?_⟩
  intro ψ hψ₁ hψ₂ y hy hyz
  let A := r + 90
  let B := l + 270
  have hBA_pos : 0 < B - A := by unfold A B; linarith
  have hBA_lt : B - A < 180 := by unfold A B; linarith
  have hD_pos : 0 < Real.sin (degToRad (B - A)) :=
    Real.sin_pos_of_pos_of_lt_pi (by unfold degToRad; positivity)
      (by unfold degToRad; nlinarith [Real.pi_pos])
  have hα_pos : 0 < Real.sin (degToRad (B - ψ)) / Real.sin (degToRad (B - A)) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by unfold degToRad; nlinarith [Real.pi_pos])
      (by unfold degToRad; nlinarith [Real.pi_pos])) hD_pos
  have hβ_pos : 0 < Real.sin (degToRad (ψ - A)) / Real.sin (degToRad (B - A)) :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (by unfold degToRad; nlinarith [Real.pi_pos])
      (by unfold degToRad; nlinarith [Real.pi_pos])) hD_pos
  have hcomb : unitVecDeg ψ =
      (Real.sin (degToRad (B - ψ)) / Real.sin (degToRad (B - A))) • unitVecDeg A +
      (Real.sin (degToRad (ψ - A)) / Real.sin (degToRad (B - A))) • unitVecDeg B := by
    ext i; fin_cases i
    · change Real.cos (degToRad ψ) =
        Real.sin (degToRad (B - ψ)) / Real.sin (degToRad (B - A)) * Real.cos (degToRad A) +
        Real.sin (degToRad (ψ - A)) / Real.sin (degToRad (B - A)) * Real.cos (degToRad B)
      field_simp [hD_pos.ne']
      rw [degToRad_sub, degToRad_sub, degToRad_sub, Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
    · change Real.sin (degToRad ψ) =
        Real.sin (degToRad (B - ψ)) / Real.sin (degToRad (B - A)) * Real.sin (degToRad A) +
        Real.sin (degToRad (ψ - A)) / Real.sin (degToRad (B - A)) * Real.sin (degToRad B)
      field_simp [hD_pos.ne']
      rw [degToRad_sub, degToRad_sub, degToRad_sub, Real.sin_sub, Real.sin_sub, Real.sin_sub]
      ring
  have hA_le : inner ℝ (unitVecDeg A) (y - z) ≤ 0 := hnormal_right y hy
  have hB_le : inner ℝ (unitVecDeg B) (y - z) ≤ 0 := hnormal_left y hy
  rw [hcomb, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]
  have hnot_both : ¬ (inner ℝ (unitVecDeg A) (y - z) = 0 ∧ inner ℝ (unitVecDeg B) (y - z) = 0) := by
    rintro ⟨hA0, hB0⟩
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hA0 hB0
    simp only [unitVecDeg, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at hA0 hB0
    have hdet : Real.sin (degToRad B) * Real.cos (degToRad A) -
        Real.cos (degToRad B) * Real.sin (degToRad A) = Real.sin (degToRad (B - A)) := by
      rw [degToRad_sub, Real.sin_sub]
    have hx0 : (y - z) 0 * Real.sin (degToRad (B - A)) = 0 := by
      rw [← hdet]; linear_combination Real.sin (degToRad B) * hA0 - Real.sin (degToRad A) * hB0
    have hx1 : (y - z) 1 * Real.sin (degToRad (B - A)) = 0 := by
      rw [← hdet]; linear_combination Real.cos (degToRad A) * hB0 - Real.cos (degToRad B) * hA0
    have hy0 : (y - z) 0 = 0 := (mul_eq_zero.mp hx0).resolve_right hD_pos.ne'
    have hy1 : (y - z) 1 = 0 := (mul_eq_zero.mp hx1).resolve_right hD_pos.ne'
    apply hyz
    apply sub_eq_zero.mp
    ext i; fin_cases i
    · exact hy0
    · exact hy1
  rcases hA_le.eq_or_lt with hA0 | hAlt
  · have hBlt : inner ℝ (unitVecDeg B) (y - z) < 0 :=
      lt_of_le_of_ne hB_le (fun hB0 => hnot_both ⟨hA0, hB0⟩)
    nlinarith
  · nlinarith

private lemma sixty_disjoint_arcs_sum_le {ι : Type} (S : Finset ι)
    (a b : ι → ℝ)
    (hpos : ∀ i ∈ S, 0 < b i - a i)
    (hlt : ∀ i ∈ S, b i - a i < 360)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ (ψ : ℝ) (k : ℤ), a i < ψ → ψ < b i →
        ¬ (a j < ψ + 360 * (k : ℝ) ∧ ψ + 360 * (k : ℝ) < b j)) :
    ∑ i ∈ S, (b i - a i) ≤ 360 := by
  by_cases hSne : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hSne
    let k : ι → ℤ := fun i => ⌊(a i - a i₀) / 360⌋
    let A : ι → ℝ := fun i => a i - 360 * (k i : ℝ)
    let B : ι → ℝ := fun i => b i - 360 * (k i : ℝ)
    have hAB : ∀ i, B i - A i = b i - a i := fun i => by unfold A B; ring
    have hA_lo : ∀ i, a i₀ ≤ A i := fun i => by
      unfold A k; linarith [Int.floor_le ((a i - a i₀) / 360)]
    have hA_hi : ∀ i, A i < a i₀ + 360 := fun i => by
      unfold A k; linarith [Int.lt_floor_add_one ((a i - a i₀) / 360)]
    have hB_hi : ∀ i ∈ S, B i ≤ a i₀ + 360 := by
      intro i hi
      by_cases hii : i = i₀
      · subst hii
        have hk0 : k i = 0 := by unfold k; simp
        unfold B; rw [hk0]; simp; linarith [hlt i hi]
      · by_contra! hgt
        let δ := min ((b i₀ - a i₀) / 2) ((B i - (a i₀ + 360)) / 2)
        have hδ : 0 < δ := lt_min (by linarith [hpos i₀ hi₀]) (by linarith)
        have hδ₁ : δ ≤ (b i₀ - a i₀) / 2 := min_le_left _ _
        have hδ₂ : δ ≤ (B i - (a i₀ + 360)) / 2 := min_le_right _ _
        apply hdisj i₀ hi₀ i hi (Ne.symm hii) (a i₀ + δ) (1 + k i) (by linarith) (by linarith)
        have hAi := hA_hi i
        dsimp only [A, B] at hAi hgt hδ₂
        push_cast; constructor <;> linarith
    have hsum_eq : ∑ i ∈ S, (b i - a i) = ∑ i ∈ S, (B i - A i) :=
      Finset.sum_congr rfl fun i _ => (hAB i).symm
    rw [hsum_eq]
    have hpack := sixty_interval_pack A B S (a i₀) (a i₀ + 360) (by linarith)
      (fun i hi _ => ⟨hA_lo i, hB_hi i hi⟩)
      (fun i hi j hj hij _ _ h1 h2 => by
        have hABi : A i < B i := by linarith [hpos i hi, hAB i]
        have hABj : A j < B j := by linarith [hpos j hj, hAB j]
        have hltm : max (A i) (A j) < min (B i) (B j) := max_lt (lt_min hABi h1) (lt_min h2 hABj)
        let ψ := (max (A i) (A j) + min (B i) (B j)) / 2
        have hψ₁ : A i < ψ := by unfold ψ; linarith [le_max_left (A i) (A j)]
        have hψ₂ : ψ < B i := by unfold ψ; linarith [min_le_left (B i) (B j)]
        have hψ₃ : A j < ψ := by unfold ψ; linarith [le_max_right (A i) (A j)]
        have hψ₄ : ψ < B j := by unfold ψ; linarith [min_le_right (B i) (B j)]
        apply hdisj i hi j hj hij (ψ + 360 * (k i : ℝ)) (k j - k i)
          (by dsimp only [A] at hψ₁; linarith) (by dsimp only [B] at hψ₂; linarith)
        dsimp only [A] at hψ₃; dsimp only [B] at hψ₄; push_cast; constructor <;> linarith)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.sum_empty]
    norm_num

private lemma sixty_avoid_closed_arcs {m : ℕ} (u v : Fin m → ℝ)
    (hlen : ∀ i : Fin m, 0 ≤ v i - u i)
    (hsum : ∑ i : Fin m, (v i - u i) < 90) :
    ∃ a₀ : ℝ, ∀ i : Fin m, ∀ n : ℤ, ¬ (u i ≤ a₀ + 90 * (n : ℝ) ∧ a₀ + 90 * (n : ℝ) ≤ v i) := by
  have hrem : 0 < 90 - ∑ i : Fin m, (v i - u i) := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (90 * ((m : ℝ) + 1) / (90 - ∑ i : Fin m, (v i - u i)))
  have hKpos : 0 < K := by
    by_contra! hK0
    have : K = 0 := by omega
    rw [this, Nat.cast_zero] at hK
    have : (0 : ℝ) < 90 * ((m : ℝ) + 1) / (90 - ∑ i : Fin m, (v i - u i)) := by positivity
    linarith
  have hKR : 0 < (K : ℝ) := by exact_mod_cast hKpos
  let g := 90 / (K : ℝ)
  have hg : 0 < g := by unfold g; positivity
  have hKg : (K : ℝ) * g = 90 := by unfold g; field_simp
  have hbad_card : ∀ i : Fin m,
      ∃ B : Finset (Fin K), (B.card : ℝ) ≤ (K : ℝ) * (v i - u i) / 90 + 1 ∧
        ∀ t : Fin K, (∃ n : ℤ, u i ≤ (t : ℝ) * g + 90 * (n : ℝ) ∧
          (t : ℝ) * g + 90 * (n : ℝ) ≤ v i) → t ∈ B := by
    intro i
    let c₀ : ℤ := ⌈u i / g⌉
    let lenN : ℕ := ⌊(v i - u i) / g⌋₊ + 1
    let f : ℕ → Fin K := fun s =>
      ⟨((c₀ + (s : ℤ)) % (K : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos (c₀ + (s : ℤ)) (show 0 < (K : ℤ) by omega)
        have h2 := Int.emod_nonneg (c₀ + (s : ℤ)) (show (K : ℤ) ≠ 0 by omega)
        omega⟩
    refine ⟨(Finset.range lenN).image f, ?_, ?_⟩
    · have hc : ((Finset.range lenN).image f).card ≤ lenN :=
        Finset.card_image_le.trans (by simp)
      have hcR : (((Finset.range lenN).image f).card : ℝ) ≤ (lenN : ℝ) := by exact_mod_cast hc
      have hfl : (⌊(v i - u i) / g⌋₊ : ℝ) ≤ (v i - u i) / g :=
        Nat.floor_le (div_nonneg (hlen i) hg.le)
      have hdiv : (v i - u i) / g = (K : ℝ) * (v i - u i) / 90 := by
        unfold g; field_simp
      dsimp [lenN] at hcR; push_cast at hcR; linarith
    · rintro t ⟨n, h1, h2⟩
      let r : ℤ := (t.val : ℤ) + (K : ℤ) * n
      have hrg : (t : ℝ) * g + 90 * (n : ℝ) = (r : ℝ) * g := by
        dsimp [r]; push_cast; linear_combination -(n : ℝ) * hKg
      rw [hrg] at h1 h2
      have hr_ge : c₀ ≤ r := Int.ceil_le.mpr ((div_le_iff₀ hg).mpr h1)
      have hr_diff : (r - c₀ : ℝ) ≤ (v i - u i) / g := by
        rw [le_div_iff₀ hg]
        have hc0_ge : u i ≤ (c₀ : ℝ) * g := (div_le_iff₀ hg).mp (Int.le_ceil _)
        nlinarith
      have hnat_lt : (r - c₀).toNat < lenN := by
        have hnn : 0 ≤ r - c₀ := by omega
        have hcast : ((r - c₀).toNat : ℝ) = (r - c₀ : ℝ) := by
          have : ((r - c₀).toNat : ℤ) = r - c₀ := Int.toNat_of_nonneg hnn
          exact_mod_cast this
        have hle_fl : (r - c₀).toNat ≤ ⌊(v i - u i) / g⌋₊ :=
          Nat.le_floor (by rw [hcast]; exact hr_diff)
        dsimp [lenN]; omega
      refine Finset.mem_image.mpr ⟨(r - c₀).toNat, Finset.mem_range.mpr hnat_lt, ?_⟩
      apply Fin.ext
      change ((c₀ + ((r - c₀).toNat : ℤ)) % (K : ℤ)).toNat = t.val
      have heq_r : c₀ + ((r - c₀).toNat : ℤ) = r := by omega
      rw [heq_r]
      have hmod : r % (K : ℤ) = (t.val : ℤ) := by
        dsimp [r]
        rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
        exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast t.isLt)
      rw [hmod]; simp
  choose B hBcard hBmem using hbad_card
  have hsum_card : ((Finset.univ.biUnion B).card : ℝ) < (K : ℝ) := by
    have h1 : (Finset.univ.biUnion B).card ≤ ∑ i : Fin m, (B i).card := Finset.card_biUnion_le
    have h1R : ((Finset.univ.biUnion B).card : ℝ) ≤ ∑ i : Fin m, ((B i).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ i : Fin m, ((B i).card : ℝ) ≤
        ∑ i : Fin m, ((K : ℝ) * (v i - u i) / 90 + 1) :=
      Finset.sum_le_sum fun i _ => hBcard i
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h2
    have h3 : ∑ i : Fin m, (K : ℝ) * (v i - u i) / 90 =
        (K : ℝ) * (∑ i : Fin m, (v i - u i)) / 90 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [h3] at h2
    have hKprod := (div_lt_iff₀ hrem).mp hK
    nlinarith
  have hcard_lt : (Finset.univ.biUnion B).card < (Finset.univ : Finset (Fin K)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact_mod_cast hsum_card
  have hne : (Finset.univ \ Finset.univ.biUnion B).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨t, ht⟩ := hne
  have ht_not : t ∉ Finset.univ.biUnion B := (Finset.mem_sdiff.mp ht).2
  refine ⟨(t : ℝ) * g, fun i n ⟨h1, h2⟩ => ht_not ?_⟩
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hBmem i t ⟨n, h1, h2⟩⟩

private lemma sixty_robust_cross_interval {C : Set (Euc 2)} {φ : ℝ}
    (hC : IsConvexBody C) (hangle : HasMinLightAngle C φ)
    (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    ∃ a₀ : ℝ, ∀ x : ℝ, a₀ ≤ x → x ≤ a₀ + (φ - 60) / 2 →
      ∀ δ : Fin 4 → ℝ, (∀ i : Fin 4, |δ i| < (φ - 60) / 16) →
        IlluminatesSet C (sixtyRays (fun i => x + 90 * (i : ℝ) + δ i)) (frontier C) := by
  let ε := φ - 60
  let s := ε / 16
  have hε : 0 < ε := by unfold ε; linarith
  have hε30 : ε ≤ 30 := by unfold ε; linarith
  have hs : 0 < s := by unfold s; positivity
  have hmax_all : ∀ z : frontier C, ∃ l r : ℝ, φ ≤ r - l ∧ r - l ≤ 180 ∧
      (∀ θ : ℝ, l < θ → θ < r → Illuminates C (unitVecDeg θ) z.1) ∧
      (∀ ψ : ℝ, r + 90 < ψ → ψ < l + 270 →
        ∀ y ∈ C, y ≠ z.1 → inner ℝ (unitVecDeg ψ) (y - z.1) < 0) := by
    intro z
    obtain ⟨a, ha⟩ := hangle z.1 z.2
    exact sixty_max_light_interval hC hφ z.2 ha
  choose l r hlen_lo hlen_hi hill_int hnorm_int using hmax_all
  let sharp : Set (frontier C) := {z | r z - l z ≤ 90 + 2 * s}
  have hfin_sum : ∀ S : Finset (frontier C), (∀ z ∈ S, z ∈ sharp) →
      ∑ z ∈ S, (180 - (r z - l z)) ≤ 360 := by
    intro S hS
    have hnorm_sum := sixty_disjoint_arcs_sum_le S (fun z => r z + 90) (fun z => l z + 270)
      (fun z hz => by
        have h1 : r z - l z ≤ 90 + 2 * s := hS z hz
        dsimp only [s, ε] at h1 ⊢; linarith)
      (fun z _ => by linarith [hlen_lo z])
      (fun z₁ _ z₂ _ hne ψ k h1 h2 ⟨h3, h4⟩ => by
        have hne1 : z₁.1 ≠ z₂.1 := fun h => hne (Subtype.ext h)
        have hlt1 := hnorm_int z₁ ψ h1 h2 z₂.1 (hC.frontier_subset z₂.2) hne1.symm
        have hlt2 := hnorm_int z₂ (ψ + 360 * (k : ℝ)) h3 h4 z₁.1 (hC.frontier_subset z₁.2) hne1
        rw [sixty_period] at hlt2
        rw [inner_sub_right] at hlt1 hlt2
        linarith)
    refine le_trans ?_ hnorm_sum
    exact le_of_eq (Finset.sum_congr rfl fun z _ => by ring)
  have hcard_le4 : ∀ S : Finset (frontier C), (∀ z ∈ S, z ∈ sharp) → S.card ≤ 4 := by
    intro S hS
    have h1 := hfin_sum S hS
    have h2 : (S.card : ℝ) * (90 - 2 * s) ≤ ∑ z ∈ S, (180 - (r z - l z)) := by
      calc (S.card : ℝ) * (90 - 2 * s)
          = ∑ _z ∈ S, (90 - 2 * s) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ z ∈ S, (180 - (r z - l z)) :=
            Finset.sum_le_sum fun z hz => by linarith [show r z - l z ≤ 90 + 2 * s from hS z hz]
    have h3 : (S.card : ℝ) < 5 := by
      dsimp only [s, ε] at h2 ⊢; nlinarith
    have h4 : S.card < 5 := by exact_mod_cast h3
    omega
  -- Extract a maximal finite set `Smax` of sharp boundary points (contains ALL sharp points!)
  have hex_max : ∃ S : Finset (frontier C), (∀ z ∈ S, z ∈ sharp) ∧ ∀ z, z ∈ sharp → z ∈ S := by
    have hup : ∀ d : ℕ, ∀ S : Finset (frontier C),
        (∀ z ∈ S, z ∈ sharp) → 4 - S.card ≤ d →
        ∃ T : Finset (frontier C), (∀ z ∈ T, z ∈ sharp) ∧ ∀ z, z ∈ sharp → z ∈ T := by
      intro d
      induction d with
      | zero =>
        intro S hS hd
        refine ⟨S, hS, fun z hz => ?_⟩
        by_contra hnot
        have hS' : ∀ w ∈ insert z S, w ∈ sharp := fun w hw => by
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact hz
          · exact hS w hwS
        have hle4 := hcard_le4 (insert z S) hS'
        rw [Finset.card_insert_of_notMem hnot] at hle4
        omega
      | succ d ih =>
        intro S hS hd
        by_cases hall : ∀ z, z ∈ sharp → z ∈ S
        · exact ⟨S, hS, hall⟩
        · push Not at hall
          obtain ⟨z, hz_sh, hz_not⟩ := hall
          have hS' : ∀ w ∈ insert z S, w ∈ sharp := fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact hz_sh
            · exact hS w hwS
          apply ih (insert z S) hS'
          rw [Finset.card_insert_of_notMem hz_not]; omega
    exact hup 4 ∅ (by simp) (by simp)
  obtain ⟨S, hS_sh, hS_all⟩ := hex_max
  let m := S.card
  have hm4 : m ≤ 4 := hcard_le4 S hS_sh
  let eS : Fin m ≃ ↥S := S.equivFin.symm
  let u : Fin m → ℝ := fun i => r (eS i).1 - s - ε / 2
  let v : Fin m → ℝ := fun i => l (eS i).1 + 90 + s
  have hlen_uv : ∀ i : Fin m, 0 ≤ v i - u i := by
    intro i
    have hsh : r (eS i).1 - l (eS i).1 ≤ 90 + 2 * s := hS_sh (eS i).1 (eS i).2
    dsimp [u, v]; linarith
  have hsum_uv : ∑ i : Fin m, (v i - u i) < 90 := by
    have hsum_eq : ∑ i : Fin m, (v i - u i) =
        ∑ z ∈ S, (90 - (r z - l z) + 2 * s + ε / 2) := by
      have hbij : ∑ i : Fin m, (v i - u i) = ∑ z : ↥S, (90 - (r z.1 - l z.1) + 2 * s + ε / 2) := by
        rw [← Equiv.sum_comp eS]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [u, v]; ring
      rw [hbij, Finset.sum_coe_sort S (fun z => 90 - (r z - l z) + 2 * s + ε / 2)]
    rw [hsum_eq]
    by_cases hm3 : m ≤ 3
    · have hle : ∑ z ∈ S, (90 - (r z - l z) + 2 * s + ε / 2) ≤
          (m : ℝ) * (30 - ε + 2 * s + ε / 2) := by
        calc ∑ z ∈ S, (90 - (r z - l z) + 2 * s + ε / 2)
            ≤ ∑ _z ∈ S, (30 - ε + 2 * s + ε / 2) :=
              Finset.sum_le_sum fun z _ => by unfold ε; linarith [hlen_lo z]
          _ = (m : ℝ) * (30 - ε + 2 * s + ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      have hmR : (m : ℝ) ≤ 3 := by exact_mod_cast hm3
      have hterm : 0 ≤ 30 - ε + 2 * s + ε / 2 := by unfold s ε; linarith
      dsimp only [s, ε] at hle hterm ⊢
      nlinarith
    · have hm_eq : m = 4 := by omega
      have hsum_w := hfin_sum S hS_sh
      have hrew : ∑ z ∈ S, (90 - (r z - l z) + 2 * s + ε / 2) =
          (∑ z ∈ S, (180 - (r z - l z))) - (m : ℝ) * (90 - 2 * s - ε / 2) := by
        have hconst : (m : ℝ) * (90 - 2 * s - ε / 2) = ∑ _z ∈ S, (90 - 2 * s - ε / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hconst, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun z _ => by ring
      have hmR : (m : ℝ) = 4 := by exact_mod_cast hm_eq
      rw [hrew, hmR]
      dsimp only [s, ε] at hsum_w hε hε30 ⊢
      linarith
  obtain ⟨a₀, ha₀⟩ := sixty_avoid_closed_arcs u v hlen_uv hsum_uv
  refine ⟨a₀, fun x hx₁ hx₂ δ hδ z hz => ?_⟩
  let z' : frontier C := ⟨z, hz⟩
  have hhit : ∃ n : ℤ, l z' + s < x + 90 * (n : ℝ) ∧ x + 90 * (n : ℝ) < r z' - s := by
    obtain ⟨n, hn₁, hn₂⟩ := sixty_next x (l z' + s)
    by_cases hlt : x + 90 * (n : ℝ) < r z' - s
    · exact ⟨n, hn₁, hlt⟩
    · push Not at hlt
      have hz_sh : z' ∈ sharp := by change r z' - l z' ≤ 90 + 2 * s; linarith
      have hzS : z' ∈ S := hS_all z' hz_sh
      let i : Fin m := eS.symm ⟨z', hzS⟩
      have hei : (eS i).1 = z' := by simp [i]
      exfalso
      apply ha₀ i n
      dsimp [u, v]
      rw [hei]
      constructor <;> linarith
  obtain ⟨n, hn₁, hn₂⟩ := hhit
  obtain ⟨idx, t, ht⟩ := sixty_mod_four n
  have hmem : unitVecDeg (x + 90 * (idx : ℝ) + δ idx) ∈
      sixtyRays (fun i => x + 90 * (i : ℝ) + δ i) :=
    Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩
  refine ⟨_, hmem, ?_⟩
  have hper : unitVecDeg (x + 90 * (idx : ℝ) + δ idx) =
      unitVecDeg (x + 90 * (n : ℝ) + δ idx) := by
    rw [ht, show x + 90 * ((idx : ℝ) + 4 * (t : ℝ)) + δ idx =
      (x + 90 * (idx : ℝ) + δ idx) + 360 * (t : ℝ) by ring, sixty_period]
  rw [hper]
  have hδi := abs_lt.mp (hδ idx)
  exact hill_int z' _ (by dsimp only [s, ε] at hn₁ ⊢; linarith) (by dsimp only [s, ε] at hn₂ ⊢; linarith)

private lemma sixty_perturb_gap {e g : ℝ} (he : 0 ≤ e)
    {a b : Fin 4 → ℝ} {x y : ℝ}
    (ha : ∀ i : Fin 4, |a i - (x + 90 * (i : ℝ))| ≤ e)
    (hb : ∀ i : Fin 4, |b i - (y + 90 * (i : ℝ))| ≤ e)
    (hcross : circularGapDeg (sixtyCross x ∪ sixtyCross y) ≤ g) :
    circularGapDeg (sixtyRays a ∪ sixtyRays b) ≤ g + 2 * e := by
  unfold circularGapDeg
  apply csSup_le
  · exact ⟨0, le_rfl, by norm_num, 0, sixty_empty_zero _⟩
  · rintro L ⟨hL0, hL360, s, hs⟩
    by_contra! hgt
    have hg0 : 0 ≤ L - 2 * e := by linarith [sixty_gap_nonneg (sixtyCross x ∪ sixtyCross y)]
    have hg360 : L - 2 * e ≤ 360 := by linarith
    have hdisj : Disjoint (↑(sixtyCross x ∪ sixtyCross y) : Set (Euc 2))
        (openArcDeg (s + e) (L - 2 * e)) := by
      rw [Set.disjoint_left]
      rintro u hu ⟨θ, ⟨hθ₁, hθ₂⟩, rfl⟩
      rw [Finset.mem_coe, Finset.mem_union] at hu
      rcases hu with hux | huy
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hux
        obtain ⟨t, ht⟩ := (sixty_angle_eq_iff (x + 90 * (i : ℝ)) θ).mp hi
        have hai := abs_le.mp (ha i)
        rw [Set.disjoint_left] at hs
        apply hs (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        refine ⟨a i - 360 * (t : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        rw [show a i - 360 * (t : ℝ) = a i + 360 * ((-t : ℤ) : ℝ) by push_cast; ring, sixty_period]
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp huy
        obtain ⟨t, ht⟩ := (sixty_angle_eq_iff (y + 90 * (i : ℝ)) θ).mp hi
        have hbi := abs_le.mp (hb i)
        rw [Set.disjoint_left] at hs
        apply hs (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
        refine ⟨b i - 360 * (t : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        rw [show b i - 360 * (t : ℝ) = b i + 360 * ((-t : ℤ) : ℝ) by push_cast; ring, sixty_period]
    have hle := (sixty_gap_of_empty hg0 hg360 hdisj).trans hcross
    linarith

set_option maxHeartbeats 600000 in
private lemma sixty_special_fiber_saving {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hpoly : IsPolytope (π '' K))
    {φ α : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    (hα : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hgain : α < 90 + (φ - 60) / (24 * (q : ℝ)))
    (hnot : ¬ IsAffineProductWithBox (r := 2) K (π '' K)) :
    illuminationNumber K < 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, hι⟩ := sixty_common_isometry π hB hpoly hfib
  choose z₀ hz₀ hC hangle hfull using fun p : vertSet (π '' K) => hι p.1 p.2
  have hbox_iff : ∀ p : vertSet (π '' K),
      IsBoxFiber π ι K p.1 ↔ IsParallelotope (ι ⁻¹' fiberInKer π K (z₀ p)) := by
    intro p
    constructor
    · rintro ⟨z₁, hz₁, e, he⟩
      have hdiff_ker : z₁ - z₀ p ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hz₁.2, (hz₀ p).2, sub_self]
      let shift : Euc 2 := ι.symm ⟨z₁ - z₀ p, hdiff_ker⟩
      refine ⟨e.trans (AffineEquiv.constVAdd ℝ (Euc 2) shift), ?_⟩
      ext v
      simp only [Set.mem_image, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply,
        vadd_eq_add, Set.mem_preimage, fiberInKer]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have h1 : e u ∈ ι ⁻¹' fiberInKer π K z₁ := he ▸ ⟨u, hu, rfl⟩
        change z₁ + (ι (e u) : Euc (n + 2)) ∈ K at h1
        have h2 : z₀ p + (ι (shift + e u) : Euc (n + 2)) = z₁ + (ι (e u) : Euc (n + 2)) := by
          rw [map_add, Submodule.coe_add]
          have hsh : (ι shift : Euc (n + 2)) = z₁ - z₀ p := by simp [shift]
          rw [hsh]; abel
        change z₀ p + (ι (shift + e u) : Euc (n + 2)) ∈ K
        rwa [h2]
      · intro hv
        have h1 : v - shift ∈ ι ⁻¹' fiberInKer π K z₁ := by
          change z₁ + (ι (v - shift) : Euc (n + 2)) ∈ K
          rw [map_sub, Submodule.coe_sub]
          have hsh : (ι shift : Euc (n + 2)) = z₁ - z₀ p := by simp [shift]
          rw [hsh]
          have heq : z₁ + ((ι v : Euc (n + 2)) - (z₁ - z₀ p)) = z₀ p + (ι v : Euc (n + 2)) := by abel
          rw [heq]; exact hv
        rw [← he] at h1
        obtain ⟨u, hu, hue⟩ := h1
        exact ⟨u, hu, by rw [hue]; abel⟩
    · intro hp; exact ⟨z₀ p, hz₀ p, hp⟩
  have hex_special : ∃ p₀ : vertSet (π '' K),
      ¬ (IsParallelotope (ι ⁻¹' fiberInKer π K (z₀ p₀)) ∧
        ∀ x ∈ vertSet (fiber π K p₀.1), ∀ y ∈ vertSet (fiber π K p₀.1),
          x ≠ y → ¬ AreCompatible K x y) := by
    by_contra! hall
    apply hnot
    exact product_rigidity hn (by norm_num) π hπ ι hK hB hpoly
      (fun p hp => (hbox_iff ⟨p, hp⟩).mpr (hall ⟨p, hp⟩).1)
      (fun p hp => (hall ⟨p, hp⟩).2)
  obtain ⟨p₀, hp₀_spec⟩ := hex_special
  obtain ⟨u_sp, w₀, U₀, _, _, hU₀_ill, hsave⟩ :=
    planar_antipodal_pair_saving hn π hπ ι hK (hz₀ p₀) (hC p₀) hp₀_spec
  obtain ⟨u₁, u₂, hu₁, hu₂, _, _, hu12_ill⟩ := hsave 1 one_pos
  obtain ⟨θ, _, hu₁_eq⟩ := exists_angle_unitVecDeg hu₁
  -- Grid parameters
  let ε := φ - 60
  have hε : 0 < ε := by unfold ε; linarith
  have hε30 : ε ≤ 30 := by unfold ε; linarith
  let N_P : ℕ := ⌈180 / ε⌉₊
  have hNP_ge : 180 / ε ≤ (N_P : ℝ) := Nat.le_ceil _
  have hNP_lt : (N_P : ℝ) < 180 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNP_pos : 0 < N_P := by
    have : (1 : ℝ) ≤ (N_P : ℝ) := by
      have : (6 : ℝ) ≤ 180 / ε := by rw [le_div_iff₀ hε]; linarith
      linarith
    exact_mod_cast (show (0 : ℝ) < (N_P : ℝ) by linarith)
  have hNP_R : 0 < (N_P : ℝ) := by exact_mod_cast hNP_pos
  have hq_pos : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq_pos
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let P_step : ℝ := 90 / (N_P : ℝ)
  let g_step : ℝ := P_step / (q : ℝ)
  let η : ℝ := g_step / 8
  have hP_pos : 0 < P_step := by unfold P_step; positivity
  have hg_pos : 0 < g_step := by unfold g_step; positivity
  have hη_pos : 0 < η := by unfold η; positivity
  have hP_le : P_step ≤ ε / 2 := by
    unfold P_step
    rw [div_le_iff₀ hNP_R]
    have := (div_le_iff₀ hε).mp hNP_ge
    linarith
  have hP_gt : ε / 3 < P_step := by
    unfold P_step
    rw [lt_div_iff₀ hNP_R]
    have h1 : (N_P : ℝ) < 270 / ε := by
      have h30 : (1 : ℝ) ≤ 90 / ε := by rw [le_div_iff₀ hε]; linarith
      have hadd : 180 / ε + 90 / ε = 270 / ε := by ring
      linarith
    have h2 := (lt_div_iff₀ hε).mp h1
    nlinarith
  have hg_gt : ε / (3 * (q : ℝ)) < g_step := by
    unfold g_step
    rw [div_lt_div_iff₀ (by positivity) hqR]
    nlinarith
  have hη_gt : ε / (24 * (q : ℝ)) < η := by
    unfold η
    have h1 : ε / (24 * (q : ℝ)) = (ε / (3 * (q : ℝ))) / 8 := by ring
    rw [h1]; linarith
  have hg_le : g_step ≤ ε / 4 := by
    unfold g_step
    rw [div_le_iff₀ hqR]
    nlinarith
  have hshift_lt : 3 * η / 2 < ε / 16 := by unfold η; linarith
  let N_tot : ℕ := q * N_P
  have hNtot_pos : 0 < N_tot := Nat.mul_pos hq_pos hNP_pos
  have hg_eq : g_step = 90 / (N_tot : ℝ) := by
    unfold g_step P_step N_tot; push_cast; field_simp
  have hq_g : (q : ℝ) * g_step = P_step := by unfold g_step; field_simp
  have hNtot_g : (N_tot : ℝ) * g_step = 90 := by rw [hg_eq]; field_simp
  -- Pick robust intervals for all vertices
  choose a_rob ha_rob using fun p : vertSet (π '' K) =>
    sixty_robust_cross_interval (hC p) (hangle p) hφ hφ'
  obtain ⟨col⟩ := hcol
  let x₀ : ℝ := θ + g_step / 2
  -- For each vertex p, pick grid point `x_p = x₀ + (col p + q * t_p) * g_step ∈ [a_rob p, a_rob p + ε/2]`
  have hex_grid : ∀ p : vertSet (π '' K), ∃ t : ℤ,
      a_rob p ≤ x₀ + (((col p).val : ℝ) + (q : ℝ) * (t : ℝ)) * g_step ∧
      x₀ + (((col p).val : ℝ) + (q : ℝ) * (t : ℝ)) * g_step ≤ a_rob p + ε / 2 := by
    intro p
    let base := x₀ + ((col p).val : ℝ) * g_step
    let t : ℤ := ⌈(a_rob p - base) / P_step⌉
    have h2 : x₀ + (((col p).val : ℝ) + (q : ℝ) * (t : ℝ)) * g_step = base + (t : ℝ) * P_step := by
      dsimp [base]; linear_combination (t : ℝ) * hq_g
    refine ⟨t, ?_, ?_⟩
    · have h1 := (div_le_iff₀ hP_pos).mp (Int.le_ceil ((a_rob p - base) / P_step))
      rw [h2]; linarith
    · have h1 : ((t : ℝ) - 1) * P_step < a_rob p - base :=
        (lt_div_iff₀ hP_pos).mp (by linarith [Int.ceil_lt_add_one ((a_rob p - base) / P_step)])
      rw [h2]; linarith
  choose t_grid ht_lo ht_hi using hex_grid
  let x_grid : vertSet (π '' K) → ℝ := fun p =>
    x₀ + (((col p).val : ℝ) + (q : ℝ) * (t_grid p : ℝ)) * g_step
  -- Shift `x_grid p` by `90 * k_p` to `y_p` such that `y_p + g_step/2 ≤ θ ≤ y_p + 90 - g_step/2`
  have hex_y : ∀ p : vertSet (π '' K), ∃ k : ℤ,
      x_grid p + 90 * (k : ℝ) + g_step / 2 ≤ θ ∧
      θ ≤ x_grid p + 90 * (k : ℝ) + 90 - g_step / 2 := by
    intro p
    let M_int : ℤ := ((col p).val : ℤ) + (q : ℤ) * t_grid p
    let k : ℤ := ⌊(-(M_int : ℝ) - 1 / 2) / (N_tot : ℝ)⌋
    refine ⟨k, ?_, ?_⟩
    · have h1 : (M_int : ℝ) + (N_tot : ℝ) * (k : ℝ) ≤ -1 / 2 := by
        have hfl := Int.floor_le ((-(M_int : ℝ) - 1 / 2) / (N_tot : ℝ))
        have hNtotR : 0 < (N_tot : ℝ) := by exact_mod_cast hNtot_pos
        have := (le_div_iff₀ hNtotR).mp hfl
        linarith
      have h2 : x_grid p + 90 * (k : ℝ) - θ =
          ((M_int : ℝ) + (N_tot : ℝ) * (k : ℝ) + 1 / 2) * g_step := by
        dsimp [x_grid, x₀, M_int]; push_cast
        linear_combination -(k : ℝ) * hNtot_g
      have h3 : (M_int : ℝ) + (N_tot : ℝ) * (k : ℝ) + 1 / 2 ≤ -1 / 2 := by
        have hint : M_int + (N_tot : ℤ) * k ≤ -1 := by
          have : ((M_int + (N_tot : ℤ) * k : ℤ) : ℝ) < 0 := by push_cast; linarith
          have hlt : M_int + (N_tot : ℤ) * k < 0 := by exact_mod_cast this
          omega
        have hintR : (M_int : ℝ) + (N_tot : ℝ) * (k : ℝ) ≤ -1 := by exact_mod_cast hint
        linarith
      nlinarith
    · have h1 : -(M_int : ℝ) - 1 / 2 < ((k : ℝ) + 1) * (N_tot : ℝ) := by
        have hfl := Int.lt_floor_add_one ((-(M_int : ℝ) - 1 / 2) / (N_tot : ℝ))
        have hNtotR : 0 < (N_tot : ℝ) := by exact_mod_cast hNtot_pos
        exact (div_lt_iff₀ hNtotR).mp hfl
      have h2 : x_grid p + 90 * (k : ℝ) + 90 - θ =
          ((M_int : ℝ) + (N_tot : ℝ) * ((k : ℝ) + 1) + 1 / 2) * g_step := by
        dsimp [x_grid, x₀, M_int]; push_cast
        linear_combination -((k : ℝ) + 1) * hNtot_g
      have h3 : 1 / 2 ≤ (M_int : ℝ) + (N_tot : ℝ) * ((k : ℝ) + 1) + 1 / 2 := by
        have hint : 0 ≤ M_int + (N_tot : ℤ) * (k + 1) := by
          have : (-1 : ℝ) < ((M_int + (N_tot : ℤ) * (k + 1) : ℤ) : ℝ) := by push_cast; linarith
          have hlt : -1 < M_int + (N_tot : ℤ) * (k + 1) := by exact_mod_cast this
          omega
        have hintR : 0 ≤ (M_int : ℝ) + (N_tot : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast hint
        linarith
      nlinarith
  choose k_y hy_lo hy_hi using hex_y
  let y_grid : vertSet (π '' K) → ℝ := fun p => x_grid p + 90 * (k_y p : ℝ)
  let shiftVec : Fin 4 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => -3 * η / 2
    | ⟨1, _⟩ => 3 * η / 2
    | ⟨2, _⟩ => η / 2
    | ⟨3, _⟩ => -η / 2
  let a_ord : vertSet (π '' K) → Fin 4 → ℝ := fun p i => y_grid p + 90 * (i : ℝ) + shiftVec i
  let L_ord : vertSet (π '' K) → Finset (Euc 2) := fun p => sixtyRays (a_ord p)
  have hshift_small : ∀ i : Fin 4, |shiftVec i| < ε / 16 := by
    intro i; fin_cases i <;> dsimp only [shiftVec]
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hshift_le : ∀ i : Fin 4, |shiftVec i| ≤ 3 * η / 2 := by
    intro i; fin_cases i <;> dsimp only [shiftVec]
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
  have hLord_illum : ∀ p : vertSet (π '' K),
      IlluminatesSet (ι ⁻¹' fiberInKer π K (z₀ p)) (L_ord p)
        (frontier (ι ⁻¹' fiberInKer π K (z₀ p))) := by
    intro p
    obtain ⟨idx0, t0, ht0⟩ := sixty_mod_four (k_y p)
    let δ' : Fin 4 → ℝ := fun j => shiftVec ⟨(j.val + 4 - idx0.val) % 4, Nat.mod_lt _ (by omega)⟩
    have hδ' : ∀ j : Fin 4, |δ' j| < ε / 16 := fun j => hshift_small _
    have hill := ha_rob p (x_grid p) (ht_lo p) (ht_hi p) δ' hδ'
    have hset_eq : sixtyRays (fun j => x_grid p + 90 * (j : ℝ) + δ' j) = L_ord p := by
      ext u; simp only [L_ord, sixtyRays, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, rfl⟩
        let i : Fin 4 := ⟨(j.val + 4 - idx0.val) % 4, Nat.mod_lt _ (by omega)⟩
        refine ⟨i, ?_⟩
        let q4 : ℤ := ((i.val : ℤ) + (idx0.val : ℤ) - (j.val : ℤ)) / 4
        have hmod : (i.val : ℤ) + (idx0.val : ℤ) - (j.val : ℤ) = 4 * q4 := by
          dsimp [q4, i]; omega
        have hangle_eq : a_ord p i = (x_grid p + 90 * (j : ℝ) + δ' j) + 360 * ((t0 + q4 : ℤ) : ℝ) := by
          have hmR : ((i.val : ℤ) : ℝ) + ((idx0.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ) =
              4 * (q4 : ℝ) := by exact_mod_cast hmod
          dsimp [a_ord, y_grid, δ', i]
          rw [ht0]; push_cast at hmR ⊢; linarith
        rw [hangle_eq, sixty_period]
      · rintro ⟨i, rfl⟩
        let j : Fin 4 := ⟨(i.val + idx0.val) % 4, Nat.mod_lt _ (by omega)⟩
        have hi_eq : (⟨(j.val + 4 - idx0.val) % 4, Nat.mod_lt _ (by omega)⟩ : Fin 4) = i := by
          apply Fin.ext; dsimp [j]; omega
        refine ⟨j, ?_⟩
        let q4 : ℤ := ((i.val : ℤ) + (idx0.val : ℤ) - (j.val : ℤ)) / 4
        have hmod : (i.val : ℤ) + (idx0.val : ℤ) - (j.val : ℤ) = 4 * q4 := by
          dsimp [q4, j]; omega
        have hangle_eq : a_ord p i = (x_grid p + 90 * (j : ℝ) + δ' j) + 360 * ((t0 + q4 : ℤ) : ℝ) := by
          have hmR : ((i.val : ℤ) : ℝ) + ((idx0.val : ℤ) : ℝ) - ((j.val : ℤ) : ℝ) =
              4 * (q4 : ℝ) := by exact_mod_cast hmod
          dsimp [a_ord, y_grid, δ']
          rw [hi_eq, ht0]; push_cast at hmR ⊢; linarith
        rw [hangle_eq, sixty_period]
    rwa [hset_eq] at hill
  -- Edge gap bounds!
  have hgap_special : ∀ p : vertSet (π '' K),
      circularGapDeg (L_ord p ∪ ({u₁, u₂} : Finset (Euc 2))) ≤ 90 - η := by
    intro p
    let c5 : Fin 5 → ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => y_grid p - 3 * η / 2
      | ⟨1, _⟩ => θ
      | ⟨2, _⟩ => y_grid p + 90 + 3 * η / 2
      | ⟨3, _⟩ => y_grid p + 180 + η / 2
      | ⟨4, _⟩ => y_grid p + 270 - η / 2
    have hmem_ord : ∀ k : Fin 4, unitVecDeg (a_ord p k) ∈ L_ord p ∪ ({u₁, u₂} : Finset (Euc 2)) :=
      fun k => Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    apply sixty_gap_of_cyclic (by omega) c5
    · intro k; fin_cases k <;> dsimp only [c5]
      · convert hmem_ord 0 using 2; dsimp [a_ord, shiftVec]; ring
      · exact Finset.mem_union_right _ (by rw [← hu₁_eq]; exact Finset.mem_insert_self _ _)
      · convert hmem_ord 1 using 2; dsimp [a_ord, shiftVec]; ring
      · convert hmem_ord 2 using 2; dsimp [a_ord, shiftVec]; ring
      · convert hmem_ord 3 using 2; dsimp [a_ord, shiftVec]; ring
    · have h01 : c5 0 ≤ c5 1 := by dsimp [c5, η]; linarith [hy_lo p]
      have h12 : c5 1 ≤ c5 2 := by dsimp [c5, η]; linarith [hy_hi p]
      have h23 : c5 2 ≤ c5 3 := by dsimp [c5, η]; linarith
      have h34 : c5 3 ≤ c5 4 := by dsimp [c5, η]; linarith
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · fin_cases i <;> fin_cases j <;> (try exact absurd hlt (by decide)) <;>
          dsimp only [c5] at h01 h12 h23 h34 ⊢ <;> linarith
    · change y_grid p + 270 - η / 2 ≤ (y_grid p - 3 * η / 2) + 360
      dsimp only [η]; linarith
    · intro k; fin_cases k
      · change θ - (y_grid p - 3 * η / 2) ≤ 90 - η
        dsimp only [η]; linarith [hy_hi p]
      · change (y_grid p + 90 + 3 * η / 2) - θ ≤ 90 - η
        dsimp only [η]; linarith [hy_lo p]
      · change (y_grid p + 180 + η / 2) - (y_grid p + 90 + 3 * η / 2) ≤ 90 - η
        linarith
      · change (y_grid p + 270 - η / 2) - (y_grid p + 180 + η / 2) ≤ 90 - η
        linarith
      · change ((y_grid p - 3 * η / 2) + 360) - (y_grid p + 270 - η / 2) ≤ 90 - η
        linarith
  have hgap_ord : ∀ p r : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p r →
      circularGapDeg (L_ord p ∪ L_ord r) ≤ 90 - η := by
    intro p r hadj
    have hcol_ne : col p ≠ col r := col.valid hadj
    -- Both `y_grid p` and `y_grid r` lie on the `N_tot`-grid offset by `x₀` with distinct indices mod `N_tot`
    let idx_fn : vertSet (π '' K) → Fin N_tot := fun v =>
      ⟨((((col v).val : ℤ) + (q : ℤ) * t_grid v) % (N_tot : ℤ)).toNat, by
        have h1 := Int.emod_lt_of_pos (((col v).val : ℤ) + (q : ℤ) * t_grid v) (show 0 < (N_tot : ℤ) by omega)
        have h2 := Int.emod_nonneg (((col v).val : ℤ) + (q : ℤ) * t_grid v) (show (N_tot : ℤ) ≠ 0 by omega)
        omega⟩
    have hidx_ne : (idx_fn p).val ≠ (idx_fn r).val := by
      intro heq
      apply hcol_ne
      apply Fin.ext
      have h1 : (((col p).val : ℤ) + (q : ℤ) * t_grid p) % (N_tot : ℤ) =
          (((col r).val : ℤ) + (q : ℤ) * t_grid r) % (N_tot : ℤ) := by
        have hp_nn := Int.emod_nonneg (((col p).val : ℤ) + (q : ℤ) * t_grid p) (show (N_tot : ℤ) ≠ 0 by omega)
        have hr_nn := Int.emod_nonneg (((col r).val : ℤ) + (q : ℤ) * t_grid r) (show (N_tot : ℤ) ≠ 0 by omega)
        dsimp [idx_fn] at heq; omega
      have hq_dvd : (q : ℤ) ∣ (N_tot : ℤ) := ⟨(N_P : ℤ), Nat.cast_mul q N_P⟩
      have h2 := congrArg (fun z : ℤ => z % (q : ℤ)) h1
      rw [Int.emod_emod_of_dvd _ hq_dvd, Int.emod_emod_of_dvd _ hq_dvd,
        Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod,
        Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod,
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast (col p).isLt),
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast (col r).isLt)] at h2
      omega
    have hcross_eq : ∀ v : vertSet (π '' K),
        sixtyCross (y_grid v) = sixtyCross (x₀ + ((idx_fn v).val : ℝ) * (90 / (N_tot : ℝ))) := by
      intro v
      let M_v : ℤ := ((col v).val : ℤ) + (q : ℤ) * t_grid v
      let d_v : ℤ := M_v / (N_tot : ℤ)
      have hMv : M_v = (N_tot : ℤ) * d_v + ((idx_fn v).val : ℤ) := by
        have h1 := Int.mul_ediv_add_emod M_v (N_tot : ℤ)
        have hnn := Int.emod_nonneg M_v (show (N_tot : ℤ) ≠ 0 by omega)
        have htoNat : ((M_v % (N_tot : ℤ)).toNat : ℤ) = M_v % (N_tot : ℤ) :=
          Int.toNat_of_nonneg hnn
        change M_v = (N_tot : ℤ) * (M_v / (N_tot : ℤ)) + ((M_v % (N_tot : ℤ)).toNat : ℤ)
        rw [htoNat, h1]
      have hy_eq : y_grid v = (x₀ + ((idx_fn v).val : ℝ) * (90 / (N_tot : ℝ))) +
          90 * ((k_y v + d_v : ℤ) : ℝ) := by
        have hMvR : (M_v : ℝ) = (N_tot : ℝ) * (d_v : ℝ) + ((idx_fn v).val : ℝ) := by exact_mod_cast hMv
        dsimp [y_grid, x_grid]
        rw [hg_eq]
        have hNtotR : (N_tot : ℝ) ≠ 0 := by exact_mod_cast hNtot_pos.ne'
        push_cast; field_simp [hNtotR]; dsimp [M_v] at hMvR; push_cast at hMvR; nlinarith
      ext w
      constructor
      · intro hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        dsimp only
        rw [hy_eq, show x₀ + ((idx_fn v).val : ℝ) * (90 / (N_tot : ℝ)) +
          90 * ((k_y v + d_v : ℤ) : ℝ) + 90 * (i : ℝ) =
          (x₀ + ((idx_fn v).val : ℝ) * (90 / (N_tot : ℝ))) +
          90 * (((k_y v + d_v + (i.val : ℤ) : ℤ)) : ℝ) by push_cast; ring]
        exact sixty_cross_mem _ _
      · intro hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        dsimp only
        have heq2 : x₀ + ((idx_fn v).val : ℝ) * (90 / (N_tot : ℝ)) + 90 * (i : ℝ) =
            y_grid v + 90 * ((((i.val : ℤ) - (k_y v + d_v) : ℤ)) : ℝ) := by
          rw [hy_eq]; push_cast; ring
        rw [heq2]
        exact sixty_cross_mem _ _
    have hcross_gap : circularGapDeg (sixtyCross (y_grid p) ∪ sixtyCross (y_grid r)) ≤
        90 - g_step := by
      rw [hcross_eq p, hcross_eq r, hg_eq]
      exact sixty_grid_gap hNtot_pos x₀ (idx_fn p).isLt (idx_fn r).isLt hidx_ne
    have hpert := sixty_perturb_gap (e := 3 * η / 2) (by positivity)
      (a := a_ord p) (b := a_ord r) (x := y_grid p) (y := y_grid r)
      (fun i => by dsimp [a_ord]; rw [add_sub_cancel_left]; exact hshift_le i)
      (fun i => by dsimp [a_ord]; rw [add_sub_cancel_left]; exact hshift_le i)
      hcross_gap
    unfold η at hpert ⊢
    linarith
  -- Assemble `L_u` and `W_u` for `inward_tilt_global_matching`!
  let L_u : Euc n → Finset (Euc 2) := fun p =>
    if p = p₀.1 then {u₁, u₂}
    else if hp : p ∈ vertSet (π '' K) then L_ord ⟨p, hp⟩
    else ∅
  let W_u : Euc n → Finset (Euc (n + 2)) := fun p =>
    if p = p₀.1 then {w₀} else ∅
  have hcm : IsCompatibleMatching (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 :=
    ⟨fun i => Fin.elim0 i, fun x => by cases x with | inl i => exact Fin.elim0 i | inr i => exact Fin.elim0 i⟩
  have hunm_eq : unmatchedVerts (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 = vertSet (π '' K) := by
    ext x; simp [unmatchedVerts]
  have hη_lt90 : η < 90 := by unfold η; linarith
  obtain ⟨c, hc, hcmarg⟩ := sixty_margin_of_edge_gap (K := K) π ι hα (by linarith : 0 ≤ 90 - η)
    (by linarith : 90 - η < 180) (by unfold ε at hη_gt; linarith : α + (90 - η) < 180)
  have hmain := inward_tilt_global_matching hn (by omega) π hπ ι hK hB hpoly
    (fun p hp => hfull ⟨p, hp⟩) Fin.elim0 Fin.elim0 hcm Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) L_u W_u
    (fun p hp d hd => by
      have hp' : p ∈ vertSet (π '' K) := by rw [← hunm_eq]; exact hp
      dsimp [L_u] at hd
      split_ifs at hd with h1
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      · exact sixty_rays_unit _ d hd)
    (fun p hp z hz => by
      have hp' : p ∈ vertSet (π '' K) := by rw [← hunm_eq]; exact hp
      by_cases hpp0 : p = p₀.1
      · subst hpp0
        have hker : z - z₀ p₀ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, hz.2, (hz₀ p₀).2, sub_self]
        let v : Euc 2 := ι.symm ⟨z - z₀ p₀, hker⟩
        have hv_eq : z₀ p₀ + (ι v : Euc (n + 2)) = z := by
          have : (ι v : Euc (n + 2)) = z - z₀ p₀ := by simp [v]
          rw [this]; abel
        have hv_C : v ∈ ι ⁻¹' fiberInKer π K (z₀ p₀) := by
          change z₀ p₀ + (ι v : Euc (n + 2)) ∈ K; rw [hv_eq]; exact hz.1
        by_cases hvU : v ∈ U₀
        · refine Or.inl ⟨w₀, by simp [W_u], ?_⟩
          rw [← hv_eq]; exact hU₀_ill v hvU hv_C
        · by_cases hvint : v ∈ interior (ι ⁻¹' fiberInKer π K (z₀ p₀))
          · have hu1_ne : u₁ ≠ 0 := fun h => by rw [h, norm_zero] at hu₁; norm_num at hu₁
            refine Or.inr ⟨u₁, by simp [L_u], ?_⟩
            rw [← hv_eq]
            exact sixty_relIllum_of_illum_fiber π ι (hz₀ p₀)
              (illuminates_of_mem_interior hu1_ne hvint)
          · have hvfr : v ∈ frontier (ι ⁻¹' fiberInKer π K (z₀ p₀)) \ U₀ := by
              rw [(hC p₀).frontier_eq_sdiff]; exact ⟨⟨hv_C, hvint⟩, hvU⟩
            obtain ⟨d, hd, hdv⟩ := hu12_ill v hvfr
            refine Or.inr ⟨d, by simp [L_u, hd], ?_⟩
            rw [← hv_eq]
            exact sixty_relIllum_of_illum_fiber π ι (hz₀ p₀) hdv
      · have hrel := (sixty_fiber_rel_of_illum π ι (hz₀ ⟨p, hp'⟩) (hC ⟨p, hp'⟩)
          (sixty_rays_unit _) (hLord_illum ⟨p, hp'⟩)).2 z hz
        obtain ⟨d, hd, hdv⟩ := hrel
        exact Or.inr ⟨d, by simpa [L_u, hpp0, hp'] using hd, hdv⟩)
    hc
    (fun z hz_ext hz_nv p r hadj _ _ => by
      have hMne : (L_u p.1 ∪ L_u r.1).Nonempty := by
        by_cases hpp0 : p.1 = p₀.1
        · exact ⟨u₁, Finset.mem_union_left _ (by simp [L_u, hpp0])⟩
        · exact ⟨unitVecDeg (a_ord p 0), Finset.mem_union_left _
            (by simp [L_u, hpp0, p.2]; exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)⟩
      have hMunit : ∀ d ∈ L_u p.1 ∪ L_u r.1, ‖d‖ = 1 := fun d hd => by
        rcases Finset.mem_union.mp hd with h | h
        · dsimp [L_u] at h; split_ifs at h with h1 h2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> assumption
          · exact sixty_rays_unit _ d h
          · exact False.elim (h2 p.2)
        · dsimp [L_u] at h; split_ifs at h with h1 h2
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h; rcases h with rfl | rfl <;> assumption
          · exact sixty_rays_unit _ d h
          · exact False.elim (h2 r.2)
      have hMgap : circularGapDeg (L_u p.1 ∪ L_u r.1) ≤ 90 - η := by
        by_cases hpp0 : p.1 = p₀.1
        · have hrp0 : r.1 ≠ p₀.1 := fun h => hadj.ne (Subtype.ext (hpp0.trans h.symm))
          have heq : L_u p.1 ∪ L_u r.1 = L_ord r ∪ ({u₁, u₂} : Finset (Euc 2)) := by
            rw [Finset.union_comm]; simp [L_u, hpp0, hrp0, r.2]
          rw [heq]; exact hgap_special r
        · by_cases hrp0 : r.1 = p₀.1
          · have heq : L_u p.1 ∪ L_u r.1 = L_ord p ∪ ({u₁, u₂} : Finset (Euc 2)) := by
              simp [L_u, hpp0, hrp0, p.2]
            rw [heq]; exact hgap_special p
          · have heq : L_u p.1 ∪ L_u r.1 = L_ord p ∪ L_ord r := by
              simp [L_u, hpp0, hrp0, p.2, r.2]
            rw [heq]; exact hgap_ord p r hadj
      obtain ⟨d, hdM, hdu⟩ := hcmarg z (L_u p.1 ∪ L_u r.1) (harc z hz_ext hz_nv) hMne hMunit hMgap
      rcases Finset.mem_union.mp hdM with hdp | hdr
      · exact ⟨p.1, Set.mem_insert _ _, Or.inr ⟨by rw [hunm_eq]; exact p.2, d, hdp, hdu⟩⟩
      · exact ⟨r.1, Set.mem_insert_of_mem _ (Set.mem_singleton _), Or.inr ⟨by rw [hunm_eq]; exact r.2, d, hdr, hdu⟩⟩)
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hmain
  let S_unm := (hpoly.extremePoints_finite.subset
    (Set.sdiff_subset : unmatchedVerts (π '' K) (Fin.elim0 : Fin 0 → Euc n) Fin.elim0 ⊆
      vertSet (π '' K))).toFinset
  have hp₀_mem : p₀.1 ∈ S_unm :=
    (hpoly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset.mpr
      ⟨p₀.2, by simp⟩
  have hS_lt : ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) < 4 * S_unm.card := by
    rw [← Finset.add_sum_erase S_unm (fun p => (L_u p).card + (W_u p).card) hp₀_mem]
    have hp0_le : (L_u p₀.1).card + (W_u p₀.1).card ≤ 3 := by
      simp only [L_u, W_u, ↓reduceIte, Finset.card_singleton]
      have h2 : ({u₁, u₂} : Finset (Euc 2)).card ≤ 2 :=
        (Finset.card_insert_le _ _).trans (by simp)
      omega
    have hrest_le : ∑ p ∈ S_unm.erase p₀.1, ((L_u p).card + (W_u p).card) ≤
        4 * (S_unm.card - 1) := by
      calc ∑ p ∈ S_unm.erase p₀.1, ((L_u p).card + (W_u p).card)
          ≤ ∑ _p ∈ S_unm.erase p₀.1, 4 := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hneq, hpS⟩ := Finset.mem_erase.mp hp
            have hpV : p ∈ vertSet (π '' K) := by
              rw [← hunm_eq]
              exact (hpoly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset.mp hpS
            simp only [L_u, W_u, hneq, ↓reduceIte, hpV, ↓reduceDIte, Finset.card_empty, add_zero]
            exact Finset.card_image_le.trans (by simp)
        _ = 4 * (S_unm.erase p₀.1).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ = 4 * (S_unm.card - 1) := by rw [Finset.card_erase_of_mem hp₀_mem]
    have hpos_S : 1 ≤ S_unm.card := Finset.card_pos.mpr ⟨p₀.1, hp₀_mem⟩
    omega
  have hS_card : S_unm.card = (vertSet (π '' K)).ncard := by
    have hcoe : (S_unm : Set (Euc n)) = vertSet (π '' K) := by
      simp [S_unm, unmatchedVerts]
    rw [← Set.ncard_coe_finset S_unm, hcoe]
  exact lt_of_le_of_lt hmain (hS_card ▸ hS_lt)

private lemma sixty_rigidity_conclusion {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Euc (n + 2))} {B : Set (Euc n)}
    (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (halt : illuminationNumber K < 4 * (vertSet B).ncard ∨
      IsAffineProductWithBox (r := 2) K B) :
    illuminationNumber K ≤ 4 * (vertSet B).ncard ∧
      (illuminationNumber K < 4 * (vertSet B).ncard ∨
        IsAffineProductWithBox (r := 2) K B) ∧
      ((vertSet B).ncard ≤ 2 ^ n →
        illuminationNumber K ≤ 2 ^ (n + 2) ∧
        (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)) := by
  rcases halt with hlt | hprod
  · refine ⟨hlt.le, Or.inl hlt, ?_⟩
    intro hv
    have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
      rw [pow_add]
      ring
    have hstrict : illuminationNumber K < 2 ^ (n + 2) := by
      rw [hpow]
      omega
    refine ⟨hstrict.le, ⟨?_, ?_⟩⟩
    · intro heq
      exact False.elim (hstrict.ne heq)
    · intro hpar
      exact IsParallelotope.illuminationNumber (by omega) hpar
  · obtain ⟨_, hle, heq⟩ :=
      illuminationNumber_le_of_isAffineProductWithBox hn (r := 2) (by norm_num)
        hB hpoly hprod
    exact ⟨by simpa using hle, Or.inr hprod, heq⟩

private lemma sixty_projection {φ : ℝ} (hφ : 60 < φ) (hφ' : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q)
    {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    (α : ℝ) (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α) :
    (α < 90 + (φ - 60) / (24 * (q : ℝ)) →
      illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
      (illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
        IsAffineProductWithBox (r := 2) K (π '' K)) ∧
      ((vertSet (π '' K)).ncard ≤ 2 ^ n →
        illuminationNumber K ≤ 2 ^ (n + 2) ∧
        (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K))) ∧
    (α < 90 + 90 / ((q : ℝ) * (kBody φ : ℝ)) →
      illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard) ∧
    (IsDegenerate (polytopeGraph (π '' K)) (q - 1) →
      α < 90 + 3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) →
      illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard) := by
  letI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
  refine ⟨?_, ?_, ?_⟩
  · intro hg
    apply sixty_rigidity_conclusion hn hB_body hB_poly
    by_cases hp : IsAffineProductWithBox (r := 2) K (π '' K)
    · exact Or.inr hp
    · exact Or.inl (sixty_special_fiber_saving hn π hπ hK hB_body hB_poly
        hφ hφ' hq hcol hfib hα0 harc hg hp)
  · intro hg
    exact sixty_projection_bridge hn π hπ hK hB_body hB_poly hφ hφ' hfib hα0 harc
      (sixty_forget_antipodal (sixty_color_grid hφ hφ' hq hcol)) hg
  · intro hd hg
    obtain ⟨g, hgain, hw⟩ := sixty_degenerate_grid hφ hφ' hq hd
    exact sixty_projection_bridge hn π hπ hK hB_body hB_poly hφ hφ' hfib hα0 harc
      (sixty_forget_antipodal hw) (by linarith)

end Projection

/-- **Theorem 3.3 (`thm:sixty`):** General planar bodies above `60°`: three-arc law and sharp
cliques. -/
theorem thm_sixty_proof :
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G → 7 ≤ finChromaticNumber G →
      ∀ φ : ℝ, 0 < φ → φ ≤ 60 → deltaBodyAngle φ G = 0) ∧
    (∃ T_eq : Set (Euc 2), IsTriangle T_eq ∧ IsConvexBody T_eq ∧ HasMinLightAngle T_eq 60 ∧
      ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
        ((∃ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum T_eq (L u)) ∧ maxEdgeGap G L < 90) ↔
          G.Colorable 6) ∧
        (G.Colorable 6 → ∃ L : V → Finset (Euc 2),
          (∀ u, IsFourUnitIllum T_eq (L u)) ∧ maxEdgeGap G L ≤ 80)) ∧
    (∀ φ : ℝ, 60 < φ → φ ≤ 90 →
      let ε := φ - 60
      (∀ (q : ℕ), 2 ≤ q → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        HasEdge G → G.Colorable q →
        ε / (3 * (q : ℝ)) ≤ 90 / ((q : ℝ) * (kBody φ : ℝ)) ∧
        90 / ((q : ℝ) * (kBody φ : ℝ)) ≤ deltaBodyAngle φ G) ∧
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G → 7 ≤ finChromaticNumber G →
        deltaBodyAngle φ G ≤ 24 * ε / (finChromaticNumber G : ℝ)) ∧
      (∃ Q₀ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, Q₀ ≤ q →
        deltaBodyAngle φ (completeMultipartiteGraph q k) = 90 / ((q : ℝ) * (kBody φ : ℝ)) ∧
        deltaBodyAngleAntipodal φ (completeMultipartiteGraph q k) =
          90 / ((q : ℝ) * (kBody φ : ℝ)))) ∧
    (∀ φ : ℝ, 60 < φ → φ ≤ 90 →
      let ε := φ - 60
      (∀ q : ℕ, 12 < q →
        3 * ε / ((q : ℝ) + ε / 10) < deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ∧
        deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) ≤
          min (90 / (q : ℝ)) (3 * ε / ((q : ℝ) - 12))) ∧
      (∀ q : ℕ, 2 ≤ q → ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
        HasEdge G → IsDegenerate G (q - 1) →
        3 * ε / ((q : ℝ) + ε / 10) < deltaBodyAngle φ G)) ∧
    (∀ δ : ℝ, 0 < δ → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ φ : ℝ, 60 < φ → φ ≤ 90 →
      |(q : ℝ) * deltaBodyAngle φ (⊤ : SimpleGraph (Fin q)) / (3 * (φ - 60)) - 1| < δ) ∧
    (∀ φ : ℝ, 60 < φ → φ ≤ 90 → ∀ q : ℕ, 2 ≤ q →
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
        (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
        (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
        (hcol : (polytopeGraph (π '' K)).Colorable q)
        (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
        (α : ℝ) (hα0 : 0 ≤ α)
        (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
          HasRestrictedNormalArcBound π K z α),
        (α < 90 + (φ - 60) / (24 * (q : ℝ)) →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
          (illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
            IsAffineProductWithBox (r := 2) K (π '' K)) ∧
          ((vertSet (π '' K)).ncard ≤ 2 ^ n →
            illuminationNumber K ≤ 2 ^ (n + 2) ∧
            (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K))) ∧
        (α < 90 + 90 / ((q : ℝ) * (kBody φ : ℝ)) →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard) ∧
        (IsDegenerate (polytopeGraph (π '' K)) (q - 1) →
          α < 90 + 3 * (φ - 60) / ((q : ℝ) + (φ - 60) / 10) →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard)) := by
  refine ⟨?_, sixty_triangle, ?_, ?_, sixty_uniform, ?_⟩
  · intro V _ G he hq φ _ hφ
    exact sixty_threshold he hq hφ
  · intro φ hφ hφ'
    dsimp only
    refine ⟨?_, ?_, sixty_sharp hφ hφ'⟩
    · intro q hq V _ G he hc
      exact ⟨sixty_k_numerical hφ hφ' hq,
        sixty_lower he (sixty_body_exists hφ hφ')
          (sixty_forget_antipodal (sixty_color_grid hφ hφ' hq hc))⟩
    · intro V _ G he hq
      exact sixty_general_upper he hq hφ hφ'
  · intro φ hφ hφ'
    dsimp only
    refine ⟨?_, ?_⟩
    · intro q hq
      exact sixty_clique_bounds hφ hφ' hq
    · intro q hq V _ G he hd
      exact sixty_degenerate_lower hφ hφ' hq he hd
  · intro φ hφ hφ' q hq n hn π hπ K hK hB hpoly hcol hfib α hα harc
    exact sixty_projection hφ hφ' hq hn π hπ K hK hB hpoly hcol hfib α hα harc

end HadwigerChromatic.Planar
