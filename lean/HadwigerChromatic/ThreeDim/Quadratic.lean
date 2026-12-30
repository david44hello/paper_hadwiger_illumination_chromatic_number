-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.FiberTilt
public import Mathlib.Tactic

/-!
# Theorem 10.3 (`thm:quadratic`): Quadratic Law for Cliques and Degenerate Graphs

Proves Section 14 (`sec:quadratic`, including Lemmas `lem:motion-1` and `lem:vandermonde`) of
the paper (version 1).
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.ThreeDim

private abbrev QList := (Fin 3 → Bool) → Euc 3

private abbrev QForms := Fin 3 → (Euc 3 →ₗ[ℝ] ℝ)

private lemma qInnerLe (x y : Euc 3) :
    inner ℝ x y ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm x y)

private lemma qRBounds : 1 / 2 ≤ R_const ∧ R_const ≤ 1 := by
  have h₁ : 0 ≤ R_const := Real.sqrt_nonneg _
  have h₂ : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

private lemma qListNonempty (L : QList) : (transversalSet L).Nonempty := by
  exact ⟨L (fun _ => false), Finset.mem_image.mpr
    ⟨fun _ => false, Finset.mem_univ _, rfl⟩⟩

private lemma qMem {L : QList} {u : Euc 3} :
    u ∈ transversalSet L ↔ ∃ σ, L σ = u := by
  simp [transversalSet]

private lemma qUnionNonempty (L M : QList) :
    (transversalSet L ∪ transversalSet M).Nonempty := by
  obtain ⟨u, hu⟩ := qListNonempty L
  exact ⟨u, Finset.mem_union_left _ hu⟩

private lemma qRadiusBounds {S : Finset (Euc 3)} (hne : S.Nonempty)
    (hu : ∀ u ∈ S, ‖u‖ = 1) :
    -1 ≤ centeredInradius S ∧ centeredInradius S ≤ 1 := by
  obtain ⟨u, hus⟩ := hne
  constructor
  · apply le_centeredInradius_of_forall (by decide : 1 ≤ 3) ⟨u, hus⟩
    intro y hy
    refine ⟨u, hus, ?_⟩
    have h := qInnerLe y (-u)
    rw [inner_neg_right, norm_neg, hy, hu u hus] at h
    linarith
  · obtain ⟨v, hv, h⟩ :=
      exists_mem_ge_centeredInradius (show S.Nonempty from ⟨u, hus⟩) (hu u hus)
    exact h.trans ((qInnerLe u v).trans (by rw [hu u hus, hu v hv, one_mul]))

private lemma qRadiusTransfer {S P : Finset (Euc 3)}
    (hs : S.Nonempty) (hp : P.Nonempty) {δ : ℝ}
    (h : ∀ u ∈ S, ∃ v ∈ P, ‖u - v‖ ≤ δ) :
    centeredInradius S ≤ centeredInradius P + δ := by
  have hb : centeredInradius S - δ ≤ centeredInradius P := by
    apply le_centeredInradius_of_forall (by decide : 1 ≤ 3) hp
    intro y hy
    obtain ⟨u, hu, hru⟩ := exists_mem_ge_centeredInradius hs hy
    obtain ⟨v, hv, huv⟩ := h u hu
    refine ⟨v, hv, ?_⟩
    have hi := qInnerLe y (u - v)
    rw [inner_sub_right, hy, one_mul] at hi
    linarith
  linarith

private lemma qUnionTransfer {L M L' M' : QList} {δ : ℝ}
    (hl : ∀ σ, ‖L σ - L' σ‖ ≤ δ)
    (hm : ∀ σ, ‖M σ - M' σ‖ ≤ δ) :
    centeredInradius (transversalSet L ∪ transversalSet M) ≤
      centeredInradius (transversalSet L' ∪ transversalSet M') + δ := by
  apply qRadiusTransfer (qUnionNonempty L M) (qUnionNonempty L' M')
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact ⟨L' σ, Finset.mem_union_left _ (qMem.mpr ⟨σ, rfl⟩), hl σ⟩
  · obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact ⟨M' σ, Finset.mem_union_right _ (qMem.mpr ⟨σ, rfl⟩), hm σ⟩

private lemma qPairRadius (L M : QList) :
    centeredInradius (transversalSet L ∪ transversalSet M) ≤
      centeredInradius (transversalSet L) + ‖L - M‖ := by
  apply qRadiusTransfer (qUnionNonempty L M) (qListNonempty L)
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · exact ⟨u, hu, by simp⟩
  · obtain ⟨σ, rfl⟩ := qMem.mp hu
    refine ⟨L σ, qMem.mpr ⟨σ, rfl⟩, ?_⟩
    rw [norm_sub_rev]
    exact norm_le_pi_norm (L - M) σ

private lemma qMinDirection {S : Finset (Euc 3)} (hs : S.Nonempty)
    (hu : ∀ u ∈ S, ‖u‖ = 1) :
    ∃ y : Euc 3, ‖y‖ = 1 ∧
      ∀ u ∈ S, inner ℝ y u ≤ centeredInradius S := by
  obtain ⟨u, hus⟩ := hs
  have hne : (Metric.sphere (0 : Euc 3) 1).Nonempty :=
    ⟨u, by simpa [Metric.mem_sphere] using hu u hus⟩
  obtain ⟨y, hy, hmin⟩ :=
    (isCompact_sphere (0 : Euc 3) 1).exists_isMinOn hne
      (continuous_supportFunc S).continuousOn
  have hy' : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
  have hle : supportFunc S y ≤ centeredInradius S := by
    unfold centeredInradius
    apply le_csInf
    · exact ⟨_, y, hy', rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hmin (show z ∈ Metric.sphere (0 : Euc 3) 1 from
        by simpa [Metric.mem_sphere] using hz)
  refine ⟨y, hy', fun v hv => le_trans ?_ hle⟩
  unfold supportFunc
  rw [dif_pos (show S.Nonempty from ⟨u, hus⟩)]
  exact Finset.le_sup' (fun w => inner ℝ y w) hv

private lemma qEdgeMinimum {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) (L : V → Finset (Euc 3)) :
    ∃ x y, G.Adj x y ∧
      minEdgeInradius G L = centeredInradius (L x ∪ L y) ∧
      ∀ u v, G.Adj u v →
        centeredInradius (L x ∪ L y) ≤ centeredInradius (L u ∪ L v) := by
  obtain ⟨a, b, hab⟩ := hG
  let s := Finset.univ.filter (fun p : V × V => G.Adj p.1 p.2)
  let r := fun p : V × V => centeredInradius (L p.1 ∪ L p.2)
  have hs : s.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  obtain ⟨p, hp, hmin⟩ := s.exists_min_image r hs
  have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
  have hm : ∀ u v, G.Adj u v → r p ≤ centeredInradius (L u ∪ L v) :=
    fun u v huv => hmin (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hleast : IsLeast
      {t : ℝ | ∃ x y, G.Adj x y ∧ t = centeredInradius (L x ∪ L y)} (r p) := by
    refine ⟨⟨p.1, p.2, hadj, rfl⟩, ?_⟩
    rintro _ ⟨u, v, huv, rfl⟩
    exact hm u v huv
  exact ⟨p.1, p.2, hadj, hleast.csInf_eq, hm⟩

private lemma qEdgeLe {V : Type} [Fintype V] (G : SimpleGraph V)
    (L : V → Finset (Euc 3)) {x y : V} (hxy : G.Adj x y) :
    minEdgeInradius G L ≤ centeredInradius (L x ∪ L y) := by
  obtain ⟨a, b, _, he, hm⟩ := qEdgeMinimum G ⟨x, y, hxy⟩ L
  rw [he]
  exact hm x y hxy

private noncomputable def qScores {V : Type} (G : SimpleGraph V)
    (f : V → QForms) : Set ℝ :=
  {m : ℝ | ∃ L : V → QList,
    (∀ x, IsOrthantTransversal (f x) (L x)) ∧
    m = minEdgeInradius G (fun x => transversalSet (L x))}

private lemma qScoreBounds {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) (f : V → QForms) {m : ℝ} (hm : m ∈ qScores G f) :
    -1 ≤ m ∧ m ≤ 1 := by
  obtain ⟨L, hL, rfl⟩ := hm
  obtain ⟨x, y, _, he, _⟩ := qEdgeMinimum G hG (fun x => transversalSet (L x))
  rw [he]
  apply qRadiusBounds (qUnionNonempty (L x) (L y))
  intro u hu
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact (hL x σ).1
  · obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact (hL y σ).1

private lemma qSupLower {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) (f : V → QForms) :
    -1 ≤ sSup (qScores G f) := by
  by_cases h : (qScores G f).Nonempty
  · obtain ⟨m, hm⟩ := h
    have hb : BddAbove (qScores G f) :=
      ⟨1, fun _ ht => (qScoreBounds G hG f ht).2⟩
    exact (qScoreBounds G hG f hm).1.trans (le_csSup hb hm)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num

private lemma qUpperAssignment {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) (f : QForms) (hf : LinearIndependent ℝ f)
    (hv : IsVandermondeBasis f) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ L : V → QList, (∀ x, IsOrthantTransversal f (L x)) →
      minEdgeInradius G (fun x => transversalSet (L x)) ≤ b) :
    gammaGraph G ≤ b ∧ gammaGraphVandermonde G ≤ b := by
  have hs : sSup (qScores G (fun _ => f)) ≤ b := by
    by_cases hn : (qScores G (fun _ => f)).Nonempty
    · apply csSup_le hn
      rintro _ ⟨L, hL, rfl⟩
      exact h L hL
    · rw [Set.not_nonempty_iff_eq_empty.mp hn, Real.sSup_empty]
      exact hb
  constructor
  · unfold gammaGraph
    apply le_trans _ hs
    apply csInf_le
    · refine ⟨-1, ?_⟩
      rintro _ ⟨g, _, rfl⟩
      exact qSupLower G hG g
    · exact ⟨fun _ => f, fun _ => hf, rfl⟩
  · unfold gammaGraphVandermonde
    apply le_trans _ hs
    apply csInf_le
    · refine ⟨-1, ?_⟩
      rintro _ ⟨g, _, rfl⟩
      exact qSupLower G hG (fun _ => g)
    · exact ⟨f, hv, rfl⟩

private noncomputable def qNodes (ε : ℝ) : Fin 3 → ℝ :=
  ![-ε, 0, ε]

private noncomputable def qVandermonde (ε : ℝ) : QForms :=
  fun i =>
    { toFun := fun x => x 0 + qNodes ε i * x 1 + (qNodes ε i) ^ 2 * x 2
      map_add' := by
        intro x y
        simp only [PiLp.add_apply]
        ring
      map_smul' := by
        intro c x
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

private lemma qVandermondeBasis {ε : ℝ} (hε : 0 < ε) :
    IsVandermondeBasis (qVandermonde ε) := by
  refine ⟨qNodes ε, ?_, fun _ _ => rfl⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [qNodes] at hij ⊢ <;> linarith

private lemma qVandermondeIndependent {ε : ℝ} (hε : 0 < ε) :
    LinearIndependent ℝ (qVandermonde ε) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hev (x : Euc 3) :
      c 0 * (x 0 + -ε * x 1 + (-ε) ^ 2 * x 2) +
      c 1 * (x 0 + 0 * x 1 + 0 ^ 2 * x 2) +
      c 2 * (x 0 + ε * x 1 + ε ^ 2 * x 2) = 0 := by
    have h := DFunLike.congr_fun hc x
    simpa [Fin.sum_univ_succ, qVandermonde, qNodes, add_assoc] using h
  have h₀ := hev (WithLp.toLp 2 ![1, 0, 0])
  have h₁ := hev (WithLp.toLp 2 ![0, 1, 0])
  have h₂ := hev (WithLp.toLp 2 ![0, 0, 1])
  norm_num at h₀ h₁ h₂
  have ha : c 2 - c 0 = 0 := by
    apply (mul_eq_zero.mp (show (c 2 - c 0) * ε = 0 by linarith)).resolve_right
    exact hε.ne'
  have hb : c 0 + c 2 = 0 := by
    apply (mul_eq_zero.mp (show (c 0 + c 2) * ε ^ 2 = 0 by linarith)).resolve_right
    exact pow_ne_zero _ hε.ne'
  intro i
  fin_cases i
  · change c 0 = 0
    linarith
  · change c 1 = 0
    linarith
  · change c 2 = 0
    linarith

private lemma qGammaLower {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) {ρ : ℝ}
    (h : ∀ f : V → QForms, (∀ x, LinearIndependent ℝ (f x)) →
      HasStrictEdgeInradiusGain G f ρ) :
    ρ ≤ gammaGraph G := by
  unfold gammaGraph
  apply le_csInf
  · exact ⟨_, fun _ => qVandermonde 1,
      fun _ => qVandermondeIndependent (by norm_num), rfl⟩
  · rintro _ ⟨f, hf, rfl⟩
    obtain ⟨L, hL, hgain⟩ := h f hf
    let m := minEdgeInradius G (fun x => transversalSet (L x))
    have hm : m ∈ qScores G f := ⟨L, hL, rfl⟩
    have hb : BddAbove (qScores G f) :=
      ⟨1, fun _ ht => (qScoreBounds G hG f ht).2⟩
    apply le_trans _ (le_csSup hb hm)
    obtain ⟨x, y, hxy, he, _⟩ := qEdgeMinimum G hG (fun x => transversalSet (L x))
    dsimp [m]
    rw [he]
    exact (hgain x y hxy).le

private lemma qDualUnitBasis (f : QForms) (hf : LinearIndependent ℝ f) :
    ∃ (d : Fin 3 → Euc 3) (r : Fin 3 → ℝ),
      (∀ i, ‖d i‖ = 1) ∧ (∀ i, 0 < r i) ∧
      ∀ i j, f i (d j) = if i = j then r i else 0 := by
  let e : Fin 3 → Euc 3 := fun j => WithLp.toLp 2 (Pi.single j (1 : ℝ))
  let u : Fin 3 → Euc 3 := fun i => WithLp.toLp 2 (fun j => f i (e j))
  have hx_decomp (x : Euc 3) :
      x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 := by
    ext j
    fin_cases j <;> simp [e]
  have hu_inner (i : Fin 3) (x : Euc 3) : inner ℝ (u i) x = f i x := by
    conv_rhs => rw [hx_decomp x]
    rw [map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [u, RCLike.inner_apply, conj_trivial]
  let A : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun c => c 0 • u 0 + c 1 • u 1 + c 2 • u 2
      map_add' := fun a b => by simp only [PiLp.add_apply]; module
      map_smul' := fun r a => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; module }
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have hlin : ∑ i : Fin 3, c i • f i = 0 := by
      ext x
      have h0 : inner ℝ (A c) x = 0 := by rw [hc, inner_zero_left]
      simp only [A, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
        real_inner_smul_left, hu_inner] at h0
      simpa [Fin.sum_univ_three, LinearMap.sum_apply, LinearMap.smul_apply,
        smul_eq_mul] using h0
    have hci := Fintype.linearIndependent_iff.mp hf c hlin
    ext i
    exact hci i
  have hA_surj : Function.Surjective A :=
    LinearMap.injective_iff_surjective.mp hA_inj
  let M : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => f i x)
      map_add' := fun x y => by ext i; simp [map_add]
      map_smul' := fun r x => by ext i; simp [map_smul] }
  have hM_inj : Function.Injective M := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hfx (i : Fin 3) : f i x = 0 := by
      have := congrArg (fun v : Euc 3 => v i) hx
      simpa [M] using this
    obtain ⟨c, hc⟩ := hA_surj x
    have hsq : ‖x‖ ^ 2 = 0 := by
      calc
        ‖x‖ ^ 2 = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
        _ = inner ℝ (A c) x := by rw [hc]
        _ = 0 := by
          simp only [A, LinearMap.coe_mk, AddHom.coe_mk, inner_add_left,
            real_inner_smul_left, hu_inner, hfx, mul_zero, add_zero]
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])
  have hM_surj : Function.Surjective M :=
    LinearMap.injective_iff_surjective.mp hM_inj
  choose w hw using fun j : Fin 3 => hM_surj (e j)
  have hfw (i j : Fin 3) : f i (w j) = if i = j then 1 else 0 := by
    have h := congrArg (fun v : Euc 3 => v i) (hw j)
    simpa [M, e, Pi.single_apply, eq_comm] using h
  have hwn (j : Fin 3) : 0 < ‖w j‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have h := hfw j j
    simp [h0] at h
  refine ⟨fun j => (‖w j‖)⁻¹ • w j, fun j => (‖w j‖)⁻¹, ?_, ?_, ?_⟩
  · intro j
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hwn j)),
      inv_mul_cancel₀ (hwn j).ne']
  · intro j
    exact inv_pos.mpr (hwn j)
  · intro i j
    rw [map_smul, smul_eq_mul, hfw]
    split_ifs with h
    · subst h; ring
    · ring

private lemma qOpenApprox {f : QForms} (hf : LinearIndependent ℝ f)
    {L : QList} (hL : IsClosedOrthantTransversal f L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : QList, IsOrthantTransversal f M ∧ ∀ σ, ‖L σ - M σ‖ ≤ δ := by
  obtain ⟨d, r, _, hr, hfd⟩ := qDualUnitBasis f hf
  let P : QList := fun σ =>
    signVal (σ 0) • d 0 + signVal (σ 1) • d 1 + signVal (σ 2) • d 2
  have hP (σ : Fin 3 → Bool) (i : Fin 3) : 0 < signVal (σ i) * f i (P σ) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    have hsq (b : Bool) : signVal b * signVal b = 1 := by cases b <;> norm_num [signVal]
    rcases hi with rfl | rfl | rfl
    · simp only [P, map_add, map_smul, smul_eq_mul, hfd, ↓reduceIte,
        show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
        mul_zero, add_zero]
      rw [← mul_assoc, hsq, one_mul]; exact hr 0
    · simp only [P, map_add, map_smul, smul_eq_mul, hfd, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
        mul_zero, zero_add, add_zero]
      rw [← mul_assoc, hsq, one_mul]; exact hr 1
    · simp only [P, map_add, map_smul, smul_eq_mul, hfd, ↓reduceIte,
        show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
        mul_zero, zero_add]
      rw [← mul_assoc, hsq, one_mul]; exact hr 2
  have hx (σ : Fin 3 → Bool) :
      ∃ v : Euc 3, (‖v‖ = 1 ∧ v ∈ openOrthant f σ) ∧ ‖L σ - v‖ ≤ δ := by
    let z := fun t : ℝ => L σ + t • P σ
    let w := fun t : ℝ => ‖z t‖⁻¹ • z t
    have hz₀ : z 0 = L σ := by simp [z]
    have hw₀ : w 0 = L σ := by simp [w, hz₀, (hL σ).1]
    have hc : ContinuousAt w 0 := by
      have hzc : ContinuousAt z 0 := by
        dsimp [z]
        fun_prop
      exact (hzc.norm.inv₀ (by rw [hz₀, (hL σ).1]; norm_num)).smul hzc
    obtain ⟨a, ha, ha'⟩ := Metric.continuousAt_iff.mp hc δ hδ
    let t := a / 2
    have ht : 0 < t := by dsimp [t]; linarith
    have hta : dist t 0 < a := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp [t]
      linarith
    have hz (i : Fin 3) : 0 < signVal (σ i) * f i (z t) := by
      have h₁ := (hL σ).2 i
      have h₂ := hP σ i
      dsimp [z]
      rw [map_add, map_smul, smul_eq_mul]
      nlinarith [mul_pos ht h₂]
    have hne : z t ≠ 0 := by
      intro he
      have h := hz 0
      simp [he] at h
    have hn : 0 < ‖z t‖ := norm_pos_iff.mpr hne
    refine ⟨w t, ⟨?_, ?_⟩, ?_⟩
    · dsimp [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    · intro i
      dsimp [w]
      rw [map_smul, smul_eq_mul, mul_left_comm]
      exact mul_pos (inv_pos.mpr hn) (hz i)
    · have h := ha' hta
      rw [hw₀, dist_eq_norm, norm_sub_rev] at h
      exact h.le
  choose M hM using hx
  exact ⟨M, fun σ => (hM σ).1, fun σ => (hM σ).2⟩

private lemma qOpenGain {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) (f : V → QForms) (hf : ∀ x, LinearIndependent ℝ (f x))
    (L : V → QList) (hL : ∀ x, IsClosedOrthantTransversal (f x) (L x))
    {ρ : ℝ} (h : ∀ x y, G.Adj x y →
      ρ < centeredInradius (transversalSet (L x) ∪ transversalSet (L y))) :
    HasStrictEdgeInradiusGain G f ρ := by
  obtain ⟨a, b, hab, _, hm⟩ :=
    qEdgeMinimum G hG (fun x => transversalSet (L x))
  let r := centeredInradius (transversalSet (L a) ∪ transversalSet (L b))
  let δ := (r - ρ) / 2
  have hr : ρ < r := h a b hab
  have hδ : 0 < δ := by dsimp [δ]; linarith
  choose M hM hclose using fun x => qOpenApprox (hf x) (hL x) hδ
  refine ⟨M, hM, ?_⟩
  intro x y hxy
  have ht := qUnionTransfer (hclose x) (hclose y)
  have hmin : r ≤ centeredInradius (transversalSet (L x) ∪ transversalSet (L y)) :=
    hm x y hxy
  dsimp [δ] at ht
  linarith

private structure QFace (U : QList) where
  a : Fin 3 → Bool
  b : Fin 3 → Bool
  c : Fin 3 → Bool
  ha : ‖U a‖ = 1
  hb : ‖U b‖ = 1
  hc : ‖U c‖ = 1
  hab : inner ℝ (U a) (U b) = 1 / 2
  hac : inner ℝ (U a) (U c) = 0
  hbc : inner ℝ (U b) (U c) = 0

private noncomputable def qSolve {U : QList} (F : QFace U) (x y z : ℝ) : Euc 3 :=
  ((4 * x - 2 * y) / 3) • U F.a +
    ((4 * y - 2 * x) / 3) • U F.b + z • U F.c

private lemma qSolveEval {U : QList} (F : QFace U) (x y z : ℝ) :
    inner ℝ (qSolve F x y z) (U F.a) = x ∧
    inner ℝ (qSolve F x y z) (U F.b) = y ∧
    inner ℝ (qSolve F x y z) (U F.c) = z := by
  have hba : inner ℝ (U F.b) (U F.a) = 1 / 2 := by
    rw [real_inner_comm, F.hab]
  have hca : inner ℝ (U F.c) (U F.a) = 0 := by
    rw [real_inner_comm, F.hac]
  have hcb : inner ℝ (U F.c) (U F.b) = 0 := by
    rw [real_inner_comm, F.hbc]
  simp only [qSolve, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, F.ha, F.hb, F.hc, F.hab, F.hac, F.hbc,
    hba, hca, hcb]
  constructor
  · ring
  constructor <;> ring

private lemma qSolveSize {U : QList} (F : QFace U) (x y z : ℝ) :
    ‖qSolve F x y z‖ ^ 2 = 4 / 3 * (x ^ 2 - x * y + y ^ 2) + z ^ 2 := by
  obtain ⟨ha, hb, hc⟩ := qSolveEval F x y z
  calc
    _ = inner ℝ (qSolve F x y z)
        (((4 * x - 2 * y) / 3) • U F.a +
          ((4 * y - 2 * x) / 3) • U F.b + z • U F.c) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = _ := by
      rw [inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, ha, hb, hc]
      ring

private lemma qSolveUnique {U : QList} (F : QFace U) (v : Euc 3) :
    qSolve F (inner ℝ v (U F.a)) (inner ℝ v (U F.b))
      (inner ℝ v (U F.c)) = v := by
  let E : Euc 3 →ₗ[ℝ] Euc 3 :=
    { toFun := fun w => WithLp.toLp 2
        ![inner ℝ w (U F.a), inner ℝ w (U F.b), inner ℝ w (U F.c)]
      map_add' := by
        intro v w
        ext i
        fin_cases i <;> simp [inner_add_left]
      map_smul' := by
        intro r w
        ext i
        fin_cases i <;> simp [real_inner_smul_left] }
  have hsur : Function.Surjective E := by
    intro w
    refine ⟨qSolve F (w 0) (w 1) (w 2), ?_⟩
    obtain ⟨ha, hb, hc⟩ := qSolveEval F (w 0) (w 1) (w 2)
    ext i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hinj : Function.Injective E :=
    LinearMap.injective_iff_surjective.mpr hsur
  apply hinj
  obtain ⟨ha, hb, hc⟩ := qSolveEval F (inner ℝ v (U F.a))
    (inner ℝ v (U F.b)) (inner ℝ v (U F.c))
  ext i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private lemma qFaceSize {U : QList} (F : QFace U) (v : Euc 3)
    {M : ℝ} (hM : 0 ≤ M)
    (ha : |inner ℝ v (U F.a)| ≤ M)
    (hb : |inner ℝ v (U F.b)| ≤ M)
    (hc : |inner ℝ v (U F.c)| ≤ M) :
    ‖v‖ ≤ 3 * M := by
  have hs := qSolveSize F (inner ℝ v (U F.a))
    (inner ℝ v (U F.b)) (inner ℝ v (U F.c))
  rw [qSolveUnique] at hs
  have ha' := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs] at ha' hb' hc'
  have hn : ‖v‖ ^ 2 ≤ 5 * M ^ 2 := by
    nlinarith only [hs, ha', hb', hc',
      sq_nonneg (inner ℝ v (U F.a) + inner ℝ v (U F.b))]
  nlinarith [norm_nonneg v, sq_nonneg M]

private noncomputable def qNormal {U : QList} (F : QFace U) : Euc 3 :=
  qSolve F R_const R_const R_const

private lemma qNormalUnit {U : QList} (F : QFace U) :
    ‖qNormal F‖ = 1 := by
  have hs := qSolveSize F R_const R_const R_const
  have hR : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  unfold qNormal
  nlinarith [norm_nonneg (qSolve F R_const R_const R_const)]

private lemma qNormalSum {U : QList} (F : QFace U) (v : Euc 3) :
    3 * inner ℝ v (qNormal F) =
      R_const * (2 * inner ℝ v (U F.a) + 2 * inner ℝ v (U F.b) +
        3 * inner ℝ v (U F.c)) := by
  unfold qNormal qSolve
  rw [inner_add_right, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right]
  ring

private lemma qFaceOneSided {U : QList} (F : QFace U) (v : Euc 3)
    (b : ℝ) (hb : 0 ≤ b)
    (ha : inner ℝ v (U F.a) ≤ b)
    (hb' : inner ℝ v (U F.b) ≤ b)
    (hc : inner ℝ v (U F.c) ≤ b) :
    ‖v‖ ≤ 8 * b + 11 * |inner ℝ v (qNormal F)| := by
  let d := |inner ℝ v (qNormal F)|
  have hd : 0 ≤ d := abs_nonneg _
  let M := 5 / 2 * b + 7 / 2 * d
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hsum : -7 * d ≤ 2 * inner ℝ v (U F.a) +
      2 * inner ℝ v (U F.b) + 3 * inner ℝ v (U F.c) := by
    have hR : 0 < R_const := by linarith [qRBounds.1]
    have hinner : -d ≤ inner ℝ v (qNormal F) :=
      neg_le.mp (neg_le_abs _)
    apply (mul_le_mul_iff_right₀ hR).mp
    rw [← qNormalSum]
    have hm := mul_le_mul_of_nonneg_right qRBounds.1 hd
    linarith
  have h₁ : |inner ℝ v (U F.a)| ≤ M := by
    rw [abs_le]
    dsimp [M]
    constructor <;> linarith
  have h₂ : |inner ℝ v (U F.b)| ≤ M := by
    rw [abs_le]
    dsimp [M]
    constructor <;> linarith
  have h₃ : |inner ℝ v (U F.c)| ≤ M := by
    rw [abs_le]
    dsimp [M]
    constructor <;> linarith
  apply (qFaceSize F v hM h₁ h₂ h₃).trans
  change 3 * M ≤ 8 * b + 11 * d
  dsimp [M]
  linarith

private lemma qRadialFace {U : QList} (F : QFace U)
    (y : Euc 3) (hy : ‖y‖ = 1)
    (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (he : y = a • U F.a + b • U F.b + c • U F.c) :
    ∃ σ, 0 ≤ inner ℝ y (qNormal F) ∧
      R_const ≤ inner ℝ y (qNormal F) * inner ℝ y (U σ) := by
  obtain ⟨σ, _, hm⟩ := Finset.univ.exists_max_image
    (fun σ => inner ℝ y (U σ)) Finset.univ_nonempty
  have hlin (v : Euc 3) :
      inner ℝ v y = a * inner ℝ v (U F.a) + b * inner ℝ v (U F.b) +
        c * inner ℝ v (U F.c) := by
    calc
      _ = inner ℝ v (a • U F.a + b • U F.b + c • U F.c) :=
        congrArg (fun z => inner ℝ v z) he
      _ = _ := by
        rw [inner_add_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right]
  have hliny := hlin y
  rw [real_inner_self_eq_norm_sq, hy] at hliny
  have hnorm : inner ℝ y (qNormal F) = (a + b + c) * R_const := by
    obtain ⟨h₁, h₂, h₃⟩ := qSolveEval F R_const R_const R_const
    rw [real_inner_comm, hlin]
    unfold qNormal
    rw [h₁, h₂, h₃]
    ring
  have hR : 0 ≤ R_const := by linarith [qRBounds.1]
  refine ⟨σ, by rw [hnorm]; positivity, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left (hm F.a (Finset.mem_univ _)) ha
  have h₂ := mul_le_mul_of_nonneg_left (hm F.b (Finset.mem_univ _)) hb
  have h₃ := mul_le_mul_of_nonneg_left (hm F.c (Finset.mem_univ _)) hc
  have hle : 1 ≤ (a + b + c) * inner ℝ y (U σ) := by linarith
  rw [hnorm]
  have ht := mul_le_mul_of_nonneg_left hle hR
  linarith

private noncomputable def qFaceSpeed {U : QList} (F : QFace U) (B : QList)
    (σ : Fin 3 → Bool) : ℝ :=
  -inner ℝ (qNormal F) (B σ)

private structure QAxes where
  X : Euc 3
  Y : Euc 3
  P : Euc 3
  xx : inner ℝ X X = 1
  yy : inner ℝ Y Y = 3
  pp : inner ℝ P P = 1
  xy : inner ℝ X Y = 0
  xp : inner ℝ X P = 0
  yp : inner ℝ Y P = 0

private abbrev QKey := Bool × Fin 4

private abbrev QLabel := Fin 3 → Bool

private noncomputable def qXYZ (g : QAxes) (x y z : ℝ) : Euc 3 :=
  x • g.X + y • g.Y + z • g.P

private lemma qXYZInner (g : QAxes) (x y z a b c : ℝ) :
    inner ℝ (qXYZ g x y z) (qXYZ g a b c) = x * a + 3 * y * b + z * c := by
  have hyx : inner ℝ g.Y g.X = 0 := by rw [real_inner_comm, g.xy]
  have hpx : inner ℝ g.P g.X = 0 := by rw [real_inner_comm, g.xp]
  have hpy : inner ℝ g.P g.Y = 0 := by rw [real_inner_comm, g.yp]
  simp only [qXYZ, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, g.xx, g.yy, g.pp, g.xy, g.xp, g.yp, hyx, hpx, hpy]
  ring

private lemma qXYZNorm (g : QAxes) (x y z : ℝ) :
    ‖qXYZ g x y z‖ ^ 2 = x ^ 2 + 3 * y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, qXYZInner]
  ring

private lemma qXYZAdd (g : QAxes) (x y z a b c t : ℝ) :
    qXYZ g x y z + t • qXYZ g a b c =
      qXYZ g (x + t * a) (y + t * b) (z + t * c) := by
  unfold qXYZ
  module

private lemma qXYZSub (g : QAxes) (x y z a b c : ℝ) :
    qXYZ g x y z - qXYZ g a b c = qXYZ g (x - a) (y - b) (z - c) := by
  unfold qXYZ
  module

private lemma qBoolSignSq (s : Bool) : signVal s ^ 2 = 1 := by
  cases s <;> norm_num [signVal]

private lemma qBoolSignNeg (s : Bool) : signVal (!s) = -signVal s := by
  cases s <;> norm_num [signVal]

private lemma qBoolCases (s t : Bool) : t = s ∨ t = !s := by
  cases s <;> cases t <;> decide

private noncomputable def qHVertex (g : QAxes) (k : QKey) : Euc 3 :=
  let s := signVal k.1
  ![qXYZ g s 0 0, qXYZ g (s / 2) (s / 2) 0,
    qXYZ g (s / 2) (-s / 2) 0, qXYZ g 0 0 s] k.2

private noncomputable def qHVelocity (g : QAxes) (r z c w : ℝ) (k : QKey) : Euc 3 :=
  let s := signVal k.1
  ![qXYZ g 0 (s * r) (-s * z),
    qXYZ g (-(3 / 2) * s * r - 9 / 4 * c) (s * r / 2 + 3 / 4 * c) (-s * z / 2),
    qXYZ g (3 / 2 * s * r - 9 / 4 * c) (s * r / 2 - 3 / 4 * c) (-s * z / 2),
    qXYZ g (s * z + c) w 0] k.2

private noncomputable def qHList (g : QAxes) (e : QKey ≃ QLabel) : QList :=
  fun σ => qHVertex g (e.symm σ)

private noncomputable def qBList (g : QAxes) (e : QKey ≃ QLabel)
    (r z c : ℝ) : QList :=
  fun σ => qHVelocity g r z c 0 (e.symm σ)

private lemma qHListEval (g : QAxes) (e : QKey ≃ QLabel) (k : QKey) :
    qHList g e (e k) = qHVertex g k := by
  simp [qHList]

private lemma qBListEval (g : QAxes) (e : QKey ≃ QLabel)
    (r z c : ℝ) (k : QKey) :
    qBList g e r z c (e k) = qHVelocity g r z c 0 k := by
  simp [qBList]

private lemma qHUnit (g : QAxes) (k : QKey) : ‖qHVertex g k‖ = 1 := by
  have hs : ‖qHVertex g k‖ ^ 2 = 1 := by
    obtain ⟨s, j⟩ := k
    cases s <;> fin_cases j <;> norm_num [qHVertex, qXYZNorm, signVal]
  nlinarith [norm_nonneg (qHVertex g k)]

private def qKeyA (s : Bool) (i : Fin 3) : QKey :=
  ![(s, 0), (s, 0), (s, 1)] i

private def qKeyB (s : Bool) (i : Fin 3) : QKey :=
  ![(s, 1), (s, 2), (!s, 2)] i

private lemma qHAdjacent (g : QAxes) (s : Bool) (i : Fin 3) :
    inner ℝ (qHVertex g (qKeyA s i)) (qHVertex g (qKeyB s i)) = 1 / 2 := by
  fin_cases i <;>
    norm_num [qKeyA, qKeyB, qHVertex, qXYZInner, qBoolSignNeg] <;>
    linarith [qBoolSignSq s]

private lemma qHPoleOrthogonal (g : QAxes) (s p : Bool) (i : Fin 3) :
    inner ℝ (qHVertex g (qKeyA s i)) (qHVertex g (p, 3)) = 0 ∧
    inner ℝ (qHVertex g (qKeyB s i)) (qHVertex g (p, 3)) = 0 := by
  fin_cases i <;> norm_num [qKeyA, qKeyB, qHVertex, qXYZInner]

private noncomputable def qHFace (g : QAxes) (e : QKey ≃ QLabel)
    (s p : Bool) (i : Fin 3) : QFace (qHList g e) where
  a := e (qKeyA s i)
  b := e (qKeyB s i)
  c := e (p, 3)
  ha := by rw [qHListEval]; exact qHUnit _ _
  hb := by rw [qHListEval]; exact qHUnit _ _
  hc := by rw [qHListEval]; exact qHUnit _ _
  hab := by
    rw [qHListEval, qHListEval]
    exact qHAdjacent g s i
  hac := by
    rw [qHListEval, qHListEval]
    exact (qHPoleOrthogonal g s p i).1
  hbc := by
    rw [qHListEval, qHListEval]
    exact (qHPoleOrthogonal g s p i).2

private noncomputable def qProbe (s p : Bool) (i : Fin 3) (x y z : ℝ) : ℝ :=
  ![signVal s * (x + y) + signVal p * z,
    signVal s * (x - y) + signVal p * z,
    2 * signVal s * y + signVal p * z] i

private lemma qHProjection (g : QAxes) (e : QKey ≃ QLabel)
    (s p : Bool) (i : Fin 3) (x y z : ℝ) :
    inner ℝ (qNormal (qHFace g e s p i)) (qXYZ g x y z) =
      R_const * qProbe s p i x y z := by
  have h := qNormalSum (qHFace g e s p i) (qXYZ g x y z)
  change 3 * inner ℝ (qXYZ g x y z) (qNormal (qHFace g e s p i)) =
    R_const * (2 * inner ℝ (qXYZ g x y z) (qHList g e (e (qKeyA s i))) +
      2 * inner ℝ (qXYZ g x y z) (qHList g e (e (qKeyB s i))) +
      3 * inner ℝ (qXYZ g x y z) (qHList g e (e (p, 3)))) at h
  rw [qHListEval, qHListEval, qHListEval] at h
  rw [real_inner_comm]
  fin_cases i <;>
    norm_num [qKeyA, qKeyB, qHVertex, qXYZInner, qBoolSignNeg, qProbe] at h ⊢ <;>
    linarith only [h]

private lemma qHFaceExact (g : QAxes) (e : QKey ≃ QLabel)
    (s p : Bool) (i : Fin 3) (σ : QLabel)
    (hσ : inner ℝ (qNormal (qHFace g e s p i)) (qHList g e σ) = R_const) :
    σ = (qHFace g e s p i).a ∨ σ = (qHFace g e s p i).b ∨
      σ = (qHFace g e s p i).c := by
  obtain ⟨⟨t, j⟩, rfl⟩ := e.surjective σ
  rw [qHListEval] at hσ
  change e (t, j) = e (qKeyA s i) ∨ e (t, j) = e (qKeyB s i) ∨
    e (t, j) = e (p, 3)
  have hR : 0 < R_const := by linarith [qRBounds.1]
  by_cases hj : j = 3
  · subst j
    rcases qBoolCases p t with ht | ht
    · subst t
      exact Or.inr (Or.inr rfl)
    · subst t
      have hp : R_const * signVal p ^ 2 = R_const := by
        rw [qBoolSignSq, mul_one]
      fin_cases i <;>
        norm_num [qHVertex, qHProjection, qProbe, qBoolSignNeg] at hσ <;>
        linarith only [hσ, hp, hR]
  · have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    have hs : R_const * signVal s ^ 2 = R_const := by
      rw [qBoolSignSq, mul_one]
    rcases hj' with rfl | rfl | rfl <;>
      rcases qBoolCases s t with ht | ht <;> subst t <;>
      fin_cases i <;>
      norm_num [qHVertex, qHProjection, qProbe, qKeyA, qKeyB,
        qBoolSignNeg] at hσ ⊢ <;>
      linarith only [hσ, hs, hR]

private lemma qHStationary (g : QAxes) (e : QKey ≃ QLabel)
    (s p : Bool) (i : Fin 3) (r z c : ℝ) :
    let F := qHFace g e s p i
    let B := qBList g e r z c
    2 * qFaceSpeed F B F.a + 2 * qFaceSpeed F B F.b +
      3 * qFaceSpeed F B F.c = 0 := by
  change 2 * -inner ℝ (qNormal (qHFace g e s p i))
      (qBList g e r z c (e (qKeyA s i))) +
    2 * -inner ℝ (qNormal (qHFace g e s p i))
      (qBList g e r z c (e (qKeyB s i))) +
    3 * -inner ℝ (qNormal (qHFace g e s p i))
      (qBList g e r z c (e (p, 3))) = 0
  rw [qBListEval, qBListEval, qBListEval]
  fin_cases i <;>
    norm_num [qKeyA, qKeyB, qHVelocity, qHProjection, qProbe, qBoolSignNeg] <;>
    ring

private def qMode (r z c : ℝ) : Prop :=
  (r = 1 ∧ c = 0 ∧ 0 ≤ z ∧ z ≤ 1 / 4) ∨
    (r = 0 ∧ c = 1 ∧ z = 0)

private lemma qHFast (g : QAxes) (e : QKey ≃ QLabel)
    (s p : Bool) (i : Fin 3) {r z c : ℝ} (hm : qMode r z c) :
    1 / 4 ≤ |qFaceSpeed (qHFace g e s p i) (qBList g e r z c)
      (qHFace g e s p i).b| := by
  have hfast (x y v : ℝ) (hx : 1 / 2 ≤ |qProbe s p i x y v|) :
      1 / 4 ≤ |-inner ℝ (qNormal (qHFace g e s p i)) (qXYZ g x y v)| := by
    rw [abs_neg, qHProjection, abs_mul,
      abs_of_nonneg (by linarith [qRBounds.1] : 0 ≤ R_const)]
    have h := mul_le_mul qRBounds.1 hx (by norm_num)
      (by linarith [qRBounds.1] : 0 ≤ R_const)
    linarith
  change 1 / 4 ≤ |-inner ℝ (qNormal (qHFace g e s p i))
    (qBList g e r z c (e (qKeyB s i)))|
  rw [qBListEval]
  rcases hm with ⟨rfl, rfl, hz, hz'⟩ | ⟨rfl, rfl, rfl⟩
  · fin_cases i <;> cases s <;> cases p <;>
      simp only [qKeyB, qHVelocity, Bool.not_false, Bool.not_true] <;>
      apply hfast <;>
      norm_num [qProbe, signVal] <;>
      first
      | exact le_trans (by linarith) (le_abs_self _)
      | exact le_trans (by linarith) (neg_le_abs _)
  · fin_cases i <;> cases s <;> cases p <;>
      simp only [qKeyB, qHVelocity, Bool.not_false, Bool.not_true] <;>
      apply hfast <;> norm_num [qProbe, signVal]

private lemma qHVelocityBounds (g : QAxes) (k : QKey)
    {r z c w : ℝ} (hm : qMode r z c) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    inner ℝ (qHVertex g k) (qHVelocity g r z c w k) = 0 ∧
      ‖qHVelocity g r z c w k‖ ≤ 3 := by
  have hw₂ : w ^ 2 ≤ 1 := by nlinarith
  have hsq : ‖qHVelocity g r z c w k‖ ^ 2 ≤ 9 := by
    obtain ⟨s, j⟩ := k
    rcases hm with ⟨rfl, rfl, hz, hz'⟩ | ⟨rfl, rfl, rfl⟩
    · have hz₂ : z ^ 2 ≤ 1 / 16 := by nlinarith
      fin_cases j <;> cases s <;>
        norm_num [qHVelocity, qXYZNorm, signVal] <;>
        nlinarith only [hz₂, hw₂]
    · fin_cases j <;> cases s <;>
        norm_num [qHVelocity, qXYZNorm, signVal] <;>
        nlinarith only [hw₂]
  refine ⟨?_, by nlinarith [norm_nonneg (qHVelocity g r z c w k)]⟩
  obtain ⟨s, j⟩ := k
  fin_cases j <;> norm_num [qHVertex, qHVelocity, qXYZInner] <;> ring

private lemma qHVelocityError (g : QAxes) (k : QKey)
    (r z c w T : ℝ) (hw : 0 ≤ w) (hw' : w ≤ T) :
    ‖qHVelocity g r z c 0 k - qHVelocity g r z c w k‖ ≤ 2 * T := by
  have hT : 0 ≤ T := hw.trans hw'
  have h₂ : ‖qHVelocity g r z c 0 k - qHVelocity g r z c w k‖ ^ 2 ≤
      4 * T ^ 2 := by
    obtain ⟨s, j⟩ := k
    fin_cases j <;> norm_num [qHVelocity, qXYZSub, qXYZNorm] <;>
      nlinarith [sq_nonneg T]
  nlinarith [norm_nonneg (qHVelocity g r z c 0 k - qHVelocity g r z c w k)]

private lemma qNormalizeMotion {f : QForms} {σ : QLabel}
    (u v b : Euc 3) {t T : ℝ} (ht : 0 ≤ t) (ht' : t ≤ T)
    (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 3) (ho : inner ℝ u v = 0)
    (he : ‖b - v‖ ≤ 2 * T) (hm : u + t • v ∈ closedOrthant f σ) :
    ∃ d : Euc 3, (‖d‖ = 1 ∧ d ∈ closedOrthant f σ) ∧
      ‖u + t • b - d‖ ≤ 10 * T ^ 2 := by
  let x := u + t • v
  have hx : ‖x‖ ^ 2 = 1 + t ^ 2 * ‖v‖ ^ 2 := by
    dsimp [x]
    rw [norm_add_sq_real, hu, real_inner_smul_right, ho, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht]
    ring
  have hx₁ : 1 ≤ ‖x‖ := by
    nlinarith [norm_nonneg x, mul_nonneg (sq_nonneg t) (sq_nonneg ‖v‖)]
  have hx₀ : 0 < ‖x‖ := by linarith
  have hv₂ : ‖v‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg v]
  have ht₂ : t ^ 2 ≤ T ^ 2 := by nlinarith
  have hx₂ : ‖x‖ - 1 ≤ 5 * T ^ 2 := by
    have h := mul_le_mul ht₂ hv₂ (sq_nonneg _) (sq_nonneg _)
    nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg T]
  let d := ‖x‖⁻¹ • x
  have hd : ‖d‖ = 1 := by
    dsimp [d]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx₀),
      inv_mul_cancel₀ hx₀.ne']
  have hdm : d ∈ closedOrthant f σ := by
    intro i
    dsimp [d]
    rw [map_smul, smul_eq_mul, mul_left_comm]
    exact mul_nonneg (inv_pos.mpr hx₀).le (hm i)
  have hxd : ‖x - d‖ ≤ 5 * T ^ 2 := by
    have heq : x - d = (‖x‖ - 1) • d := by
      rw [sub_smul, one_smul]
      dsimp [d]
      rw [smul_inv_smul₀ hx₀.ne']
    rw [heq, norm_smul, hd, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hx₁)]
    exact hx₂
  refine ⟨d, ⟨hd, hdm⟩, ?_⟩
  have hbx : ‖u + t • b - x‖ ≤ 2 * T ^ 2 := by
    dsimp [x]
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht]
    have h := mul_le_mul_of_nonneg_left he ht
    have h' := mul_le_mul_of_nonneg_right ht' (ht.trans ht')
    linarith
  have htri := norm_add_le (u + t • b - x) (x - d)
  rw [sub_add_sub_cancel] at htri
  linarith [sq_nonneg T]

private lemma qPlanarCones (g : QAxes) (x y : ℝ) :
    ∃ (s : Bool) (i : Fin 3) (a b : ℝ), 0 ≤ a ∧ 0 ≤ b ∧
      x • qHVertex g (true, 1) + y • qHVertex g (true, 2) =
        a • qHVertex g (qKeyA s i) + b • qHVertex g (qKeyB s i) := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y with hy | hy
    · rcases le_total y x with h | h
      · refine ⟨true, 0, y, x - y, hy, sub_nonneg.mpr h, ?_⟩
        norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
        <;> module
      · refine ⟨true, 1, x, y - x, hx, sub_nonneg.mpr h, ?_⟩
        norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
        <;> module
    · refine ⟨true, 2, x, -y, hx, neg_nonneg.mpr hy, ?_⟩
      norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
      <;> module
  · rcases le_total 0 y with hy | hy
    · refine ⟨false, 2, -x, y, neg_nonneg.mpr hx, hy, ?_⟩
      norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
      <;> module
    · rcases le_total x y with h | h
      · refine ⟨false, 0, -y, y - x, neg_nonneg.mpr hy, sub_nonneg.mpr h, ?_⟩
        norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
        <;> module
      · refine ⟨false, 1, -x, x - y, neg_nonneg.mpr hx, sub_nonneg.mpr h, ?_⟩
        norm_num [qHVertex, qKeyA, qKeyB, qXYZ, signVal]
        <;> module

private lemma qHCone (g : QAxes) (e : QKey ≃ QLabel) (v : Euc 3) :
    ∃ (s p : Bool) (i : Fin 3) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      v = a • qHVertex g (qKeyA s i) + b • qHVertex g (qKeyB s i) +
        c • qHVertex g (p, 3) := by
  let F := qHFace g e true true 0
  let x := inner ℝ v (qHList g e F.a)
  let y := inner ℝ v (qHList g e F.b)
  let z := inner ℝ v (qHList g e F.c)
  let a := (4 * x - 2 * y) / 3
  let b := (4 * y - 2 * x) / 3
  have hv : v = a • qHVertex g (true, 0) + b • qHVertex g (true, 1) +
      z • qHVertex g (true, 3) := by
    have he := (qSolveUnique F v).symm
    change v = a • qHList g e (e (true, 0)) + b • qHList g e (e (true, 1)) +
      z • qHList g e (e (true, 3)) at he
    rwa [qHListEval, qHListEval, qHListEval] at he
  have hplane : a • qHVertex g (true, 0) + b • qHVertex g (true, 1) =
      (a + b) • qHVertex g (true, 1) + a • qHVertex g (true, 2) := by
    norm_num [qHVertex, qXYZ, signVal]
    <;> module
  obtain ⟨s, i, α, β, hα, hβ, h⟩ := qPlanarCones g (a + b) a
  rw [hplane, h] at hv
  rcases le_total 0 z with hz | hz
  · exact ⟨s, true, i, α, β, z, hα, hβ, hz, hv⟩
  · refine ⟨s, false, i, α, β, -z, hα, hβ, neg_nonneg.mpr hz, ?_⟩
    have hp : z • qHVertex g (true, 3) = -z • qHVertex g (false, 3) := by
      norm_num [qHVertex, qXYZ, signVal]
      <;> module
    rw [hp] at hv
    exact hv

private def qSectorSigns (f : QForms) (g : QAxes) (e : QKey ≃ QLabel)
    (u a b : ℝ) : Prop :=
  ∀ (s : Bool) (j : Fin 4) (x y z : ℝ),
    (if j = 2 then signVal s * (u * x + y + a * z) ≤ 0
      else 0 ≤ signVal s * (u * x + y + a * z)) →
    (if j = 1 then signVal s * (u * x - y + b * z) ≤ 0
      else 0 ≤ signVal s * (u * x - y + b * z)) →
    (if j = 3 then 0 ≤ signVal s * z else signVal s * z ≤ 0) →
    qXYZ g x y z ∈ closedOrthant f (e (s, j))

private def qKeyToLabel (k : QKey) : QLabel :=
  match k.2 with
  | 0 => ![k.1, k.1, !k.1]
  | 1 => ![k.1, !k.1, !k.1]
  | 2 => ![!k.1, k.1, !k.1]
  | 3 => ![k.1, k.1, k.1]

private def qLabelToKey (ℓ : QLabel) : QKey :=
  if ℓ 0 = ℓ 1 then
    if ℓ 0 = ℓ 2 then (ℓ 0, 3) else (ℓ 0, 0)
  else
    if ℓ 0 = ℓ 2 then (!ℓ 0, 2) else (ℓ 0, 1)

private def qKeyLabelEquiv : QKey ≃ QLabel where
  toFun := qKeyToLabel
  invFun := qLabelToKey
  left_inv := by
    rintro ⟨s, j⟩
    cases s <;> fin_cases j <;> rfl
  right_inv := by
    intro ℓ
    funext i
    have h0 := Bool.eq_false_or_eq_true (ℓ 0)
    have h1 := Bool.eq_false_or_eq_true (ℓ 1)
    have h2 := Bool.eq_false_or_eq_true (ℓ 2)
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      fin_cases i <;> simp [qKeyToLabel, qLabelToKey, h0, h1, h2]

private def qFlipPerm (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → Bool) : QLabel ≃ QLabel where
  toFun ℓ i := if σ (π.symm i) then ℓ (π.symm i) else !(ℓ (π.symm i))
  invFun ℓ m := if σ m then ℓ (π m) else !(ℓ (π m))
  left_inv ℓ := by
    funext m
    simp only [Equiv.symm_apply_apply]
    cases σ m <;> simp
  right_inv ℓ := by
    funext i
    simp only [Equiv.apply_symm_apply]
    cases σ (π.symm i) <;> simp

private lemma qNormalizeTriple (f : QForms) (hf : LinearIndependent ℝ f) :
    ∃ (π : Equiv.Perm (Fin 3)) (σ : Fin 3 → Bool) (a₀ b₀ c₀ P : Euc 3)
      (r : Fin 3 → ℝ) (p q ν : ℝ),
      ‖a₀‖ = 1 ∧ ‖b₀‖ = 1 ∧ ‖c₀‖ = 1 ∧ ‖P‖ = 1 ∧
      0 ≤ q ∧ q ≤ p ∧ 0 < ν ∧
      inner ℝ P a₀ = 0 ∧ inner ℝ P b₀ = 0 ∧
      ν • P = p • a₀ + q • b₀ + c₀ ∧
      |inner ℝ a₀ b₀| ≤ |inner ℝ a₀ c₀| ∧
      |inner ℝ a₀ b₀| ≤ |inner ℝ b₀ c₀| ∧
      (∀ m, 0 < r m) ∧ σ 2 = true ∧
      (∀ m, f (π m) a₀ = if m = 0 then signVal (σ 0) * r 0 else 0) ∧
      (∀ m, f (π m) b₀ = if m = 1 then signVal (σ 1) * r 1 else 0) ∧
      (∀ m, f (π m) c₀ = if m = 2 then r 2 else 0) := by
  obtain ⟨d, r₀, hd, hr₀, hfd⟩ := qDualUnitBasis f hf
  let ip01 := |inner ℝ (d 0) (d 1)|
  let ip02 := |inner ℝ (d 0) (d 2)|
  let ip12 := |inner ℝ (d 1) (d 2)|
  obtain ⟨π₀, hmin0, hmin1⟩ : ∃ π₀ : Equiv.Perm (Fin 3),
      |inner ℝ (d (π₀ 0)) (d (π₀ 1))| ≤ |inner ℝ (d (π₀ 0)) (d (π₀ 2))| ∧
      |inner ℝ (d (π₀ 0)) (d (π₀ 1))| ≤ |inner ℝ (d (π₀ 1)) (d (π₀ 2))| := by
    by_cases h1 : ip01 ≤ ip02 ∧ ip01 ≤ ip12
    · exact ⟨Equiv.refl _, h1.1, h1.2⟩
    · by_cases h2 : ip02 ≤ ip01 ∧ ip02 ≤ ip12
      · refine ⟨Equiv.swap 1 2, ?_, ?_⟩
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1' : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2' : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h0, h1', h2']; exact h2.1
        · have h0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          have h1' : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
          have h2' : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
          rw [h0, h1', h2', real_inner_comm (d 1) (d 2)]; exact h2.2
      · refine ⟨Equiv.swap 0 2, ?_, ?_⟩
        · have hle1 : ip12 ≤ ip02 := by
            by_contra hlt; push Not at hlt
            by_cases h3 : ip01 ≤ ip02
            · exact h1 ⟨h3, h3.trans hlt.le⟩
            · exact h2 ⟨le_of_not_ge h3, hlt.le⟩
          have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h1' : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h2' : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h0, h1', h2', real_inner_comm (d 1) (d 2), real_inner_comm (d 0) (d 2)]
          exact hle1
        · have hle2 : ip12 ≤ ip01 := by
            by_contra hlt; push Not at hlt
            by_cases h3 : ip01 ≤ ip02
            · exact h1 ⟨h3, hlt.le⟩
            · exact h2 ⟨le_of_not_ge h3, (le_of_not_ge h3).trans hlt.le⟩
          have h0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
          have h1' : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          have h2' : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
          rw [h0, h1', h2', real_inner_comm (d 1) (d 2), real_inner_comm (d 0) (d 1)]
          exact hle2
  let v0 := d (π₀ 0)
  let v1 := d (π₀ 1)
  let v2 := d (π₀ 2)
  have hv0 : ‖v0‖ = 1 := hd (π₀ 0)
  have hv1 : ‖v1‖ = 1 := hd (π₀ 1)
  have hv2 : ‖v2‖ = 1 := hd (π₀ 2)
  let α₀ := inner ℝ v0 v1
  have hα_lt : α₀ ^ 2 < 1 := by
    have hne : v0 - α₀ • v1 ≠ 0 := by
      intro h0
      have hf0 := congrArg (f (π₀ 0)) h0
      have hne01 : π₀ 0 ≠ π₀ 1 := fun h => absurd (π₀.injective h) (by decide)
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, v0, v1, hfd,
        ↓reduceIte, hne01, mul_zero, sub_zero] at hf0
      linarith [hr₀ (π₀ 0)]
    have hpos : 0 < ‖v0 - α₀ • v1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real, hv0, norm_smul, hv1, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right] at hpos
    dsimp [α₀] at hpos ⊢
    linarith
  have hden : 0 < 1 - α₀ ^ 2 := by linarith
  let p₀ := (-inner ℝ v0 v2 + α₀ * inner ℝ v1 v2) / (1 - α₀ ^ 2)
  let q₀ := (-inner ℝ v1 v2 + α₀ * inner ℝ v0 v2) / (1 - α₀ ^ 2)
  let P₀ : Euc 3 := v2 + p₀ • v0 + q₀ • v1
  have hP0_v0 : inner ℝ P₀ v0 = 0 := by
    dsimp [P₀]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv0, real_inner_comm v0 v2, real_inner_comm v0 v1]
    have hden' : (1 : ℝ) - inner ℝ v0 v1 ^ 2 ≠ 0 := hden.ne'
    dsimp [p₀, q₀, α₀]
    field_simp [hden']
    ring
  have hP0_v1 : inner ℝ P₀ v1 = 0 := by
    dsimp [P₀]
    rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv1, real_inner_comm v1 v2]
    have hden' : (1 : ℝ) - inner ℝ v0 v1 ^ 2 ≠ 0 := hden.ne'
    dsimp [p₀, q₀, α₀]
    field_simp [hden']
    ring
  have hP0_ne : P₀ ≠ 0 := by
    intro h0
    have hf2 := congrArg (f (π₀ 2)) h0
    have h20 : π₀ 2 ≠ π₀ 0 := fun h => absurd (π₀.injective h) (by decide)
    have h21 : π₀ 2 ≠ π₀ 1 := fun h => absurd (π₀.injective h) (by decide)
    simp only [P₀, v0, v1, v2, map_add, map_smul, map_zero, smul_eq_mul, hfd,
      ↓reduceIte, h20, h21, mul_zero, add_zero] at hf2
    linarith [hr₀ (π₀ 2)]
  let ν := ‖P₀‖
  have hν : 0 < ν := norm_pos_iff.mpr hP0_ne
  let P : Euc 3 := ν⁻¹ • P₀
  have hP_norm : ‖P‖ = 1 := by
    dsimp [P]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν), inv_mul_cancel₀ hν.ne']
  have hP_v0 : inner ℝ P v0 = 0 := by
    dsimp [P]; rw [real_inner_smul_left, hP0_v0, mul_zero]
  have hP_v1 : inner ℝ P v1 = 0 := by
    dsimp [P]; rw [real_inner_smul_left, hP0_v1, mul_zero]
  have hP_eq : ν • P = v2 + p₀ • v0 + q₀ • v1 := by
    dsimp [P, P₀]; rw [smul_inv_smul₀ hν.ne']
  let s0 : Bool := decide (0 ≤ p₀)
  let s1 : Bool := decide (0 ≤ q₀)
  let p₁ := signVal s0 * p₀
  let q₁ := signVal s1 * q₀
  have hp₁ : 0 ≤ p₁ := by
    dsimp [p₁, s0]; by_cases h : 0 ≤ p₀ <;> simp [h, signVal] <;> linarith
  have hq₁ : 0 ≤ q₁ := by
    dsimp [q₁, s1]; by_cases h : 0 ≤ q₀ <;> simp [h, signVal] <;> linarith
  let u0 : Euc 3 := signVal s0 • v0
  let u1 : Euc 3 := signVal s1 • v1
  have hu0_norm : ‖u0‖ = 1 := by
    dsimp [u0]; rw [norm_smul, hv0, mul_one, Real.norm_eq_abs]
    cases s0 <;> norm_num [signVal]
  have hu1_norm : ‖u1‖ = 1 := by
    dsimp [u1]; rw [norm_smul, hv1, mul_one, Real.norm_eq_abs]
    cases s1 <;> norm_num [signVal]
  have hP_u0 : inner ℝ P u0 = 0 := by
    dsimp [u0]; rw [real_inner_smul_right, hP_v0, mul_zero]
  have hP_u1 : inner ℝ P u1 = 0 := by
    dsimp [u1]; rw [real_inner_smul_right, hP_v1, mul_zero]
  have hP_u : ν • P = p₁ • u0 + q₁ • u1 + v2 := by
    have hpa : p₁ • u0 = p₀ • v0 := by
      dsimp [p₁, u0]
      rw [smul_smul]
      congr 1
      calc
        signVal s0 * p₀ * signVal s0 = signVal s0 ^ 2 * p₀ := by ring
        _ = p₀ := by rw [qBoolSignSq, one_mul]
    have hqb : q₁ • u1 = q₀ • v1 := by
      dsimp [q₁, u1]
      rw [smul_smul]
      congr 1
      calc
        signVal s1 * q₀ * signVal s1 = signVal s1 ^ 2 * q₀ := by ring
        _ = q₀ := by rw [qBoolSignSq, one_mul]
    rw [hP_eq, hpa, hqb]; abel
  have hsign_abs (s : Bool) (x : ℝ) : |signVal s * x| = |x| := by
    cases s <;> simp [signVal]
  have hmin_u0 : |inner ℝ u0 u1| ≤ |inner ℝ u0 v2| := by
    dsimp [u0, u1]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      hsign_abs, hsign_abs, hsign_abs]
    exact hmin0
  have hmin_u1 : |inner ℝ u0 u1| ≤ |inner ℝ u1 v2| := by
    dsimp [u0, u1]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      hsign_abs, hsign_abs, hsign_abs]
    exact hmin1
  by_cases hsw : p₁ < q₁
  · let π : Equiv.Perm (Fin 3) := (Equiv.swap 0 1).trans π₀
    refine ⟨π, ![s1, s0, true], u1, u0, v2, P, fun m => r₀ (π m), q₁, p₁, ν,
      hu1_norm, hu0_norm, hv2, hP_norm, hp₁, hsw.le, hν, hP_u1, hP_u0, ?_, ?_, ?_,
      fun m => hr₀ (π m), rfl, ?_, ?_, ?_⟩
    · rw [hP_u]; abel
    · rw [real_inner_comm u0 u1]; exact hmin_u1
    · rw [real_inner_comm u0 u1]; exact hmin_u0
    · intro m
      dsimp [u1, v1, π]
      rw [map_smul, smul_eq_mul, hfd]
      have h10 : π₀ 0 ≠ π₀ 1 := fun h => absurd (π₀.injective h) (by decide)
      have h21 : π₀ 2 ≠ π₀ 1 := fun h => absurd (π₀.injective h) (by decide)
      fin_cases m <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne, h10, h21]
    · intro m
      dsimp [u0, v0, π]
      rw [map_smul, smul_eq_mul, hfd]
      have h10 : π₀ 1 ≠ π₀ 0 := fun h => absurd (π₀.injective h) (by decide)
      have h20 : π₀ 2 ≠ π₀ 0 := fun h => absurd (π₀.injective h) (by decide)
      fin_cases m <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne, h10, h20]
    · intro m
      dsimp [v2, π]
      rw [hfd]
      have h02 : π₀ 0 ≠ π₀ 2 := fun h => absurd (π₀.injective h) (by decide)
      have h12 : π₀ 1 ≠ π₀ 2 := fun h => absurd (π₀.injective h) (by decide)
      fin_cases m <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne, h02, h12]
  · refine ⟨π₀, ![s0, s1, true], u0, u1, v2, P, fun m => r₀ (π₀ m), p₁, q₁, ν,
      hu0_norm, hu1_norm, hv2, hP_norm, hq₁, le_of_not_gt hsw, hν, hP_u0, hP_u1,
      hP_u, hmin_u0, hmin_u1, fun m => hr₀ (π₀ m), rfl, ?_, ?_, ?_⟩
    · intro m
      dsimp [u0, v0]
      rw [map_smul, smul_eq_mul, hfd]
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : π₀ m ≠ π₀ 0 := fun h => hm (π₀.injective h)
        simp [hm, hne]
    · intro m
      dsimp [u1, v1]
      rw [map_smul, smul_eq_mul, hfd]
      by_cases hm : m = 1
      · subst hm; simp
      · have hne : π₀ m ≠ π₀ 1 := fun h => hm (π₀.injective h)
        simp [hm, hne]
    · intro m
      dsimp [v2]
      rw [hfd]
      by_cases hm : m = 2
      · subst hm; simp
      · have hne : π₀ m ≠ π₀ 2 := fun h => hm (π₀.injective h)
        simp [hm, hne]

private lemma qSectorExists (f : QForms) (hf : LinearIndependent ℝ f)
    (T : ℝ) (hT : 0 < T) (hsmall : T ≤ 1 / 10000000000) :
    ∃ (g : QAxes) (e : QKey ≃ QLabel) (u a b : ℝ),
      0 < u ∧ u ≤ 1 ∧ 0 ≤ b ∧ b ≤ a ∧
      (1 - 4 * T < u → 16 ≤ a) ∧
      (u < T → 2 * u * T ≤ a) ∧ qSectorSigns f g e u a b := by
  obtain ⟨π, σ, a₀, b₀, c₀, P, r, p, q, ν,
    ha₀_norm, hb₀_norm, hc₀_norm, hP_norm,
    hq_nn, hq_le_p, hν, hP_a₀, hP_b₀, hP_expand,
    hmin_β, hmin_γ, hr, hσ2, hf_a0, hf_b0, hf_c0⟩ := qNormalizeTriple f hf
  have hp_nn : 0 ≤ p := hq_nn.trans hq_le_p
  have hc₀_eq : c₀ = -p • a₀ - q • b₀ + ν • P := by
    rw [hP_expand]; module
  set μ := inner ℝ a₀ b₀
  set β := inner ℝ a₀ c₀
  set γ := inner ℝ b₀ c₀
  have hμ_sq : μ ^ 2 < 1 := by
    have hne : a₀ - μ • b₀ ≠ 0 := by
      intro h0
      have hf0 := congrArg (f (π 0)) h0
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, hf_a0, hf_b0,
        ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, mul_zero, sub_zero] at hf0
      have hne_s : signVal (σ 0) ≠ 0 := by cases σ 0 <;> norm_num [signVal]
      rcases mul_eq_zero.mp hf0 with hs | hr0
      · exact hne_s hs
      · linarith [hr 0]
    have hpos : 0 < ‖a₀ - μ • b₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real, ha₀_norm, norm_smul, hb₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right] at hpos
    linarith
  have hβ_sq : β ^ 2 < 1 := by
    have hne : c₀ - β • a₀ ≠ 0 := by
      intro h0
      have hf2 := congrArg (f (π 2)) h0
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, hf_a0, hf_c0,
        ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, mul_zero, sub_zero] at hf2
      linarith [hr 2]
    have hpos : 0 < ‖c₀ - β • a₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real, hc₀_norm, norm_smul, ha₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm a₀ c₀] at hpos
    linarith
  have hγ_sq : γ ^ 2 < 1 := by
    have hne : c₀ - γ • b₀ ≠ 0 := by
      intro h0
      have hf2 := congrArg (f (π 2)) h0
      simp only [map_sub, map_smul, map_zero, smul_eq_mul, hf_b0, hf_c0,
        ↓reduceIte, show (2 : Fin 3) ≠ 1 by decide, mul_zero, sub_zero] at hf2
      linarith [hr 2]
    have hpos : 0 < ‖c₀ - γ • b₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    rw [norm_sub_sq_real, hc₀_norm, norm_smul, hb₀_norm, mul_one,
      Real.norm_eq_abs, sq_abs, real_inner_smul_right, real_inner_comm b₀ c₀] at hpos
    linarith
  have ha₀P : inner ℝ a₀ P = 0 := by rw [real_inner_comm, hP_a₀]
  have hb₀P : inner ℝ b₀ P = 0 := by rw [real_inner_comm, hP_b₀]
  have hb₀a₀ : inner ℝ b₀ a₀ = μ := by rw [real_inner_comm]
  have hβ_eq : β = -p - q * μ := by
    calc
      β = inner ℝ a₀ (-p • a₀ - q • b₀ + ν • P) := by rw [← hc₀_eq]
      _ = -p * inner ℝ a₀ a₀ - q * inner ℝ a₀ b₀ + ν * inner ℝ a₀ P := by
        rw [inner_add_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right]
      _ = -p - q * μ := by
        rw [real_inner_self_eq_norm_sq, ha₀_norm, ha₀P]; ring
  have hγ_eq : γ = -p * μ - q := by
    calc
      γ = inner ℝ b₀ (-p • a₀ - q • b₀ + ν • P) := by rw [← hc₀_eq]
      _ = -p * inner ℝ b₀ a₀ - q * inner ℝ b₀ b₀ + ν * inner ℝ b₀ P := by
        rw [inner_add_right, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_smul_right]
      _ = -p * μ - q := by
        rw [real_inner_self_eq_norm_sq, hb₀_norm, hb₀a₀, hb₀P]; ring
  have hc₀_sq : p ^ 2 + q ^ 2 + 2 * p * q * μ + ν ^ 2 = 1 := by
    have h1 : inner ℝ c₀ c₀ = 1 := by rw [real_inner_self_eq_norm_sq, hc₀_norm]; norm_num
    rw [hc₀_eq] at h1
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ha₀_norm, hb₀_norm, hP_norm,
      hP_a₀, hP_b₀, ha₀P, hb₀P, hb₀a₀] at h1
    have hμdef : inner ℝ a₀ b₀ = μ := rfl
    rw [hμdef] at h1
    linarith only [h1]
  have hgram : ν ^ 2 * (1 - μ ^ 2) = 1 - μ ^ 2 - β ^ 2 - γ ^ 2 + 2 * μ * β * γ := by
    have h1 : (p ^ 2 + q ^ 2 + 2 * p * q * μ) * (1 - μ ^ 2) =
        β ^ 2 + γ ^ 2 - 2 * μ * β * γ := by
      rw [hβ_eq, hγ_eq]; ring
    nlinarith only [hc₀_sq, h1]
  have hneg_case (hμneg : μ < 0) :
      β ≤ μ ∧ γ ≤ μ ∧ -(1 / 2) < μ ∧
      ν ^ 2 * (1 - μ ^ 2) ≤ (1 - μ) ^ 2 * (1 + 2 * μ) ∧
      -μ ≤ (1 + μ) * p := by
    have hμ_abs : |μ| = -μ := abs_of_neg hμneg
    have hβ_lt1 : -1 < β := by nlinarith only [hβ_sq]
    have hγ_lt1 : -1 < γ := by nlinarith only [hγ_sq]
    have hβ_neg : β < 0 := by
      by_contra hge
      push Not at hge
      have hβ_ge : -μ ≤ β := by
        have := hmin_β; rw [hμ_abs, abs_of_nonneg hge] at this; exact this
      have hid : β - μ * γ = -(1 - μ ^ 2) * p := by rw [hβ_eq, hγ_eq]; ring
      have hle : β - μ * γ ≤ 0 := by nlinarith only [hid, hμ_sq, hp_nn]
      nlinarith only [hβ_ge, hle, hμneg, hγ_lt1]
    have hγ_neg : γ < 0 := by
      by_contra hge
      push Not at hge
      have hγ_ge : -μ ≤ γ := by
        have := hmin_γ; rw [hμ_abs, abs_of_nonneg hge] at this; exact this
      have hid : γ - μ * β = -(1 - μ ^ 2) * q := by rw [hβ_eq, hγ_eq]; ring
      have hle : γ - μ * β ≤ 0 := by nlinarith only [hid, hμ_sq, hq_nn]
      nlinarith only [hγ_ge, hle, hμneg, hβ_lt1]
    have hβ_le : β ≤ μ := by
      have := hmin_β; rw [hμ_abs, abs_of_neg hβ_neg] at this; linarith only [this]
    have hγ_le : γ ≤ μ := by
      have := hmin_γ; rw [hμ_abs, abs_of_neg hγ_neg] at this; linarith only [this]
    have hgram_le : ν ^ 2 * (1 - μ ^ 2) ≤ (1 - μ) ^ 2 * (1 + 2 * μ) := by
      have hβ2 : μ ^ 2 ≤ β ^ 2 := by nlinarith only [hβ_le, hμneg]
      have hγ2 : μ ^ 2 ≤ γ ^ 2 := by nlinarith only [hγ_le, hμneg]
      have hβγ : μ ^ 2 ≤ β * γ := by nlinarith only [hβ_le, hγ_le, hμneg]
      nlinarith only [hgram, hβ2, hγ2, hβγ, hμneg]
    have hμ_gt : -(1 / 2) < μ := by
      have hpos : 0 < ν ^ 2 * (1 - μ ^ 2) := mul_pos (sq_pos_of_pos hν) (by linarith only [hμ_sq])
      have h1 : 0 < (1 - μ) ^ 2 * (1 + 2 * μ) := lt_of_lt_of_le hpos hgram_le
      have hsq1 : 0 < (1 - μ) ^ 2 := sq_pos_of_pos (by linarith only [hμneg])
      nlinarith only [h1, hsq1]
    have hp_lo : -μ ≤ (1 + μ) * p := by
      have hid : (1 - μ ^ 2) * p = -β + μ * γ := by rw [hβ_eq, hγ_eq]; ring
      have hge : -μ * (1 - μ) ≤ (1 - μ ^ 2) * p := by nlinarith only [hid, hβ_le, hγ_le, hμneg]
      have h1m : 0 < 1 - μ := by linarith only [hμneg]
      nlinarith only [hge, h1m]
    exact ⟨hβ_le, hγ_le, hμ_gt, hgram_le, hp_lo⟩
  have hμ_gt_half : -(1 / 2) < μ := by
    by_cases hμneg : μ < 0
    · exact (hneg_case hμneg).2.2.1
    · linarith only [hμneg]
  have hμ_lt_one : μ < 1 := by nlinarith only [hμ_sq]
  let cX := Real.sqrt (2 * (1 + μ))
  let cY := Real.sqrt (2 * (1 - μ))
  have hcX_pos : 0 < cX := Real.sqrt_pos.mpr (by linarith only [hμ_gt_half])
  have hcY_pos : 0 < cY := Real.sqrt_pos.mpr (by linarith only [hμ_lt_one])
  have hcX_sq : cX ^ 2 = 2 * (1 + μ) := Real.sq_sqrt (by linarith only [hμ_gt_half])
  have hcY_sq : cY ^ 2 = 2 * (1 - μ) := Real.sq_sqrt (by linarith only [hμ_lt_one])
  have hrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let g : QAxes :=
    { X := cX⁻¹ • (a₀ + b₀)
      Y := (Real.sqrt 3 / cY) • (a₀ - b₀)
      P := P
      xx := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
          inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          ha₀_norm, hb₀_norm, hb₀a₀]
        have : cX⁻¹ * (cX⁻¹ * (1 ^ 2 + μ + (μ + 1 ^ 2))) = (2 * (1 + μ)) / cX ^ 2 := by
          field_simp [hcX_pos.ne']; ring
        rw [this, hcX_sq, div_self (by linarith only [hμ_gt_half])]
      yy := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          ha₀_norm, hb₀_norm, hb₀a₀]
        have : (Real.sqrt 3 / cY) * ((Real.sqrt 3 / cY) * (1 ^ 2 - μ - (μ - 1 ^ 2))) =
            Real.sqrt 3 ^ 2 * (2 * (1 - μ)) / cY ^ 2 := by
          field_simp [hcY_pos.ne']; ring
        rw [this, hrt3_sq, hcY_sq]
        field_simp [show (2 * (1 - μ) : ℝ) ≠ 0 by linarith only [hμ_lt_one]]
      pp := by rw [real_inner_self_eq_norm_sq, hP_norm]; norm_num
      xy := by
        rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
          inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          ha₀_norm, hb₀_norm, hb₀a₀]
        ring
      xp := by rw [real_inner_smul_left, inner_add_left, ha₀P, hb₀P]; ring
      yp := by rw [real_inner_smul_left, inner_sub_left, ha₀P, hb₀P]; ring }
  let k := cY / Real.sqrt 3
  have hk_pos : 0 < k := div_pos hcY_pos hrt3_pos
  have hk_sq : k ^ 2 = 2 * (1 - μ) / 3 := by
    dsimp [k]; rw [div_pow, hcY_sq, hrt3_sq]
  let u := k / cX
  let a := k * (p / ν)
  let b := k * (q / ν)
  have hu_pos : 0 < u := div_pos hk_pos hcX_pos
  have hu_sq : u ^ 2 = (1 - μ) / (3 * (1 + μ)) := by
    dsimp [u]
    rw [div_pow, hk_sq, hcX_sq]
    field_simp [show (1 + μ : ℝ) ≠ 0 by linarith only [hμ_gt_half]]
  have hu_le : u ≤ 1 := by
    have h1 : u ^ 2 ≤ 1 := by
      rw [hu_sq, div_le_one (by linarith only [hμ_gt_half])]
      linarith only [hμ_gt_half]
    nlinarith only [h1, hu_pos]
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hb_le_a : b ≤ a := by
    dsimp [a, b]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq_le_p hν.le) hk_pos.le
  have hwide : 1 - 4 * T < u → 16 ≤ a := by
    intro huw
    have hu2 : (1 - 4 * T) ^ 2 < u ^ 2 := by nlinarith only [huw, hT, hsmall]
    rw [hu_sq] at hu2
    have hmul : (1 - 4 * T) ^ 2 * (3 * (1 + μ)) < 1 - μ :=
      (lt_div_iff₀ (show (0 : ℝ) < 3 * (1 + μ) by linarith only [hμ_gt_half])).mp hu2
    have hmul' : (1 - 8 * T) * (3 * (1 + μ)) < 1 - μ := by
      have hsq : 1 - 8 * T ≤ (1 - 4 * T) ^ 2 := by nlinarith only [sq_nonneg T]
      have hpos : 0 < 3 * (1 + μ) := by linarith only [hμ_gt_half]
      nlinarith only [hmul, hsq, hpos]
    have hμ_small : μ < -(1 / 2) + 10 * T := by nlinarith only [hmul', hT, hsmall, hμ_gt_half]
    have hμ_neg : μ < 0 := by linarith only [hμ_small, hsmall]
    obtain ⟨_, _, _, hgram_le, hp_lo⟩ := hneg_case hμ_neg
    have h1m_pos : 0 < 1 - μ := by linarith only [hμ_neg]
    have hν2_le : ν ^ 2 * (1 + μ) ≤ (1 - μ) * (1 + 2 * μ) := by
      have hfac : ν ^ 2 * (1 - μ ^ 2) = (1 - μ) * (ν ^ 2 * (1 + μ)) := by ring
      have hfac2 : (1 - μ) ^ 2 * (1 + 2 * μ) = (1 - μ) * ((1 - μ) * (1 + 2 * μ)) := by ring
      rw [hfac, hfac2] at hgram_le
      exact le_of_mul_le_mul_left hgram_le h1m_pos
    have hν_lt : ν < 1 / 1000 := by
      have h1 : ν ^ 2 < 1 / 1000000 := by
        nlinarith only [hν2_le, hμ_gt_half, hμ_small, hT, hsmall]
      nlinarith only [h1, hν]
    have hp_gt : 1 / 2 < p := by nlinarith only [hp_lo, hμ_gt_half, hμ_small, hsmall]
    have hk_gt : 1 / 2 < k := by nlinarith only [hk_sq, hk_pos, hμ_neg]
    have ha_gt : 16 < a := by
      dsimp [a]
      rw [mul_div_assoc', lt_div_iff₀ hν]
      nlinarith only [hk_gt, hp_gt, hν_lt, hν]
    exact ha_gt.le
  have hnarrow : u < T → 2 * u * T ≤ a := by
    intro hun
    have hu2 : u ^ 2 < T ^ 2 := by nlinarith only [hun, hu_pos, hT]
    rw [hu_sq] at hu2
    have hmul : 1 - μ < T ^ 2 * (3 * (1 + μ)) :=
      (div_lt_iff₀ (show (0 : ℝ) < 3 * (1 + μ) by linarith only [hμ_gt_half])).mp hu2
    have hμ_gt : 1 / 2 < μ := by nlinarith only [hmul, hT, hsmall, hμ_lt_one]
    have hβ_le0 : β ≤ 0 := by rw [hβ_eq]; nlinarith only [hp_nn, hq_nn, hμ_gt]
    have hγ_le0 : γ ≤ 0 := by rw [hγ_eq]; nlinarith only [hp_nn, hq_nn, hμ_gt]
    have hβ_ge : μ ≤ p + q * μ := by
      have := hmin_β
      rw [abs_of_pos (by linarith only [hμ_gt]), abs_of_nonpos hβ_le0, hβ_eq] at this
      linarith only [this]
    have hγ_ge : μ ≤ p * μ + q := by
      have := hmin_γ
      rw [abs_of_pos (by linarith only [hμ_gt]), abs_of_nonpos hγ_le0, hγ_eq] at this
      linarith only [this]
    have hp_ge : 1 / 4 ≤ p := by nlinarith only [hβ_ge, hγ_ge, hq_le_p, hμ_gt, hμ_lt_one]
    have hν_le : ν ≤ 1 := by
      have hpq : 0 ≤ 2 * p * q * μ :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp_nn) hq_nn) (by linarith only [hμ_gt])
      have h1 : ν ^ 2 ≤ 1 := by nlinarith only [hc₀_sq, sq_nonneg p, sq_nonneg q, hpq]
      nlinarith only [h1, hν]
    have hcX_ge : 1 ≤ cX := by nlinarith only [hcX_sq, hcX_pos, hμ_gt]
    have hka : a = u * cX * (p / ν) := by
      dsimp [a, u]
      field_simp [hcX_pos.ne']
    rw [hka]
    have hpν : 1 / 4 ≤ p / ν := by
      rw [le_div_iff₀ hν]; nlinarith only [hp_ge, hν_le, hν]
    have h1 : 2 * T ≤ cX * (p / ν) := by nlinarith only [hcX_ge, hpν, hsmall]
    nlinarith only [h1, hu_pos]
  let e : QKey ≃ QLabel := qKeyLabelEquiv.trans (qFlipPerm π σ)
  refine ⟨g, e, u, a, b, hu_pos, hu_le, hb_nn, hb_le_a, hwide, hnarrow, ?_⟩
  intro s j x y z h1 h2 h3 i
  have hP_abc : P = (p / ν) • a₀ + (q / ν) • b₀ + ν⁻¹ • c₀ := by
    have h := congrArg (fun v : Euc 3 => ν⁻¹ • v) hP_expand
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hν.ne', one_smul] at h
    simpa [div_eq_mul_inv, mul_comm] using h
  have hw_abc : qXYZ g x y z =
      (k⁻¹ * (u * x + y + a * z)) • a₀ +
      (k⁻¹ * (u * x - y + b * z)) • b₀ +
      (ν⁻¹ * z) • c₀ := by
    have hkx : k⁻¹ * u = cX⁻¹ := by
      dsimp [u]; field_simp [hk_pos.ne', hcX_pos.ne']
    have hky : k⁻¹ = Real.sqrt 3 / cY := by
      dsimp [k]; field_simp [hcY_pos.ne', hrt3_pos.ne']
    have hka : k⁻¹ * a = p / ν := by
      dsimp [a]; field_simp [hk_pos.ne']
    have hkb : k⁻¹ * b = q / ν := by
      dsimp [b]; field_simp [hk_pos.ne']
    dsimp [qXYZ, g]
    rw [hP_abc]
    have hca : k⁻¹ * (u * x + y + a * z) = x * cX⁻¹ + y * (Real.sqrt 3 / cY) + z * (p / ν) := by
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hkx, hka, hky]; ring
    have hcb : k⁻¹ * (u * x - y + b * z) = x * cX⁻¹ - y * (Real.sqrt 3 / cY) + z * (q / ν) := by
      rw [mul_add, mul_sub, ← mul_assoc, ← mul_assoc, hkx, hkb, hky]; ring
    rw [hca, hcb]
    module
  obtain ⟨m, rfl⟩ := π.surjective i
  have hsign_e : signVal (e (s, j) (π m)) =
      signVal (σ m) * signVal (qKeyToLabel (s, j) m) := by
    dsimp [e, qKeyLabelEquiv, qFlipPerm]
    simp only [Equiv.symm_apply_apply]
    cases σ m <;> cases qKeyToLabel (s, j) m <;> norm_num [signVal]
  rw [hsign_e, hw_abc]
  simp only [map_add, map_smul, smul_eq_mul, hf_a0, hf_b0, hf_c0]
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
  rcases hm with rfl | rfl | rfl
  · simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      mul_zero, add_zero]
    have hfactor : signVal (σ 0) * signVal (qKeyToLabel (s, j) 0) *
        (k⁻¹ * (u * x + y + a * z) * (signVal (σ 0) * r 0)) =
        (k⁻¹ * r 0) * (signVal (qKeyToLabel (s, j) 0) * (u * x + y + a * z)) := by
      have hsq := qBoolSignSq (σ 0)
      calc
        _ = signVal (σ 0) ^ 2 * (k⁻¹ * r 0) *
            (signVal (qKeyToLabel (s, j) 0) * (u * x + y + a * z)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [hfactor]
    apply mul_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) (hr 0).le)
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp [qKeyToLabel, qBoolSignNeg] at h1 ⊢ <;> linarith
  · simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      mul_zero, zero_add, add_zero]
    have hfactor : signVal (σ 1) * signVal (qKeyToLabel (s, j) 1) *
        (k⁻¹ * (u * x - y + b * z) * (signVal (σ 1) * r 1)) =
        (k⁻¹ * r 1) * (signVal (qKeyToLabel (s, j) 1) * (u * x - y + b * z)) := by
      have hsq := qBoolSignSq (σ 1)
      calc
        _ = signVal (σ 1) ^ 2 * (k⁻¹ * r 1) *
            (signVal (qKeyToLabel (s, j) 1) * (u * x - y + b * z)) := by ring
        _ = _ := by rw [hsq, one_mul]
    rw [hfactor]
    apply mul_nonneg (mul_nonneg (inv_nonneg.mpr hk_pos.le) (hr 1).le)
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp [qKeyToLabel, qBoolSignNeg] at h2 ⊢ <;> linarith
  · simp only [↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_zero, zero_add, hσ2]
    have hfactor : signVal true * signVal (qKeyToLabel (s, j) 2) * (ν⁻¹ * z * r 2) =
        (ν⁻¹ * r 2) * (signVal (qKeyToLabel (s, j) 2) * z) := by
      norm_num [signVal]; ring
    rw [hfactor]
    apply mul_nonneg (mul_nonneg (inv_nonneg.mpr hν.le) (hr 2).le)
    rcases hj with rfl | rfl | rfl | rfl <;>
      simp [qKeyToLabel, qBoolSignNeg] at h3 ⊢ <;> linarith

private lemma qRotationSigns {f : QForms} {g : QAxes} {e : QKey ≃ QLabel}
    {u a b T z : ℝ} (hs : qSectorSigns f g e u a b)
    (hu : 0 < u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a)
    (hsmall : T ≤ 1 / 10000000000)
    (hz : 0 ≤ z) (hza : z * a ≤ 4)
    (hx : T + z * a * T ≤ u)
    (hd : u + 4 * T ≤ 1 ∨ z * a = 4)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : QKey) :
    qHVertex g k + t • qHVelocity g 1 z 0 0 k ∈ closedOrthant f (e k) := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have ha := hb.trans hba
  have hut := mul_le_mul_of_nonneg_right hu' ht₀
  have hut₀ := mul_nonneg hu.le ht₀
  have hzat₀ := mul_nonneg (mul_nonneg hz ha) ht₀
  have hzbt₀ := mul_nonneg (mul_nonneg hz hb) ht₀
  have hzat := mul_le_mul_of_nonneg_right hza ht₀
  have hzbt := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hba hz) ht₀
  have hxt : t + z * a * t ≤ u := by
    have h := mul_le_mul_of_nonneg_left ht₁ (mul_nonneg hz ha)
    linarith
  have hdt : u - 1 + (3 * u + 1) * t - z * a * t ≤ 0 := by
    rcases hd with hd | hd
    · linarith
    · have h : z * a * t = 4 * t := by rw [hd]
      linarith
  have hzt := mul_nonneg hz ht₀
  have huzt := mul_nonneg hu.le hzt
  obtain ⟨s, j⟩ := k
  fin_cases j <;> cases s <;>
    norm_num [qHVertex, qHVelocity, qXYZAdd, signVal] <;>
    apply hs <;> norm_num [signVal] <;>
    linarith

private lemma qCollapseSigns {f : QForms} {g : QAxes} {e : QKey ≃ QLabel}
    {u a b T : ℝ} (hs : qSectorSigns f g e u a b)
    (hu : 0 < u) (hu' : u ≤ T) (hb : 0 ≤ b)
    (ha : 2 * u * T ≤ a) (hsmall : T ≤ 1 / 10000000000)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (k : QKey) :
    qHVertex g k + t • qHVelocity g 0 0 1 u k ∈ closedOrthant f (e k) := by
  have ht₀ := ht.1
  have ht₁ := ht.2
  have hut₀ := mul_nonneg hu.le ht₀
  have hut := mul_le_mul_of_nonneg_left ht₁ hu.le
  have hut' := mul_le_mul_of_nonneg_right
    (show u ≤ 1 by linarith) ht₀
  obtain ⟨s, j⟩ := k
  fin_cases j <;> cases s <;>
    norm_num [qHVertex, qHVelocity, qXYZAdd, signVal] <;>
    apply hs <;> norm_num [signVal] <;>
    linarith

private lemma qChooseMode {f : QForms} {g : QAxes} {e : QKey ≃ QLabel}
    {u a b T : ℝ} (hT : 0 < T) (hsmall : T ≤ 1 / 10000000000)
    (hu : 0 < u) (hu' : u ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a)
    (hwide : 1 - 4 * T < u → 16 ≤ a)
    (hnarrow : u < T → 2 * u * T ≤ a)
    (hs : qSectorSigns f g e u a b) :
    ∃ r z c w : ℝ, qMode r z c ∧ 0 ≤ w ∧ w ≤ T ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : QKey,
        qHVertex g k + t • qHVelocity g r z c w k ∈ closedOrthant f (e k) := by
  by_cases h₁ : u < T
  · refine ⟨0, 0, 1, u, Or.inr ⟨rfl, rfl, rfl⟩, hu.le, h₁.le, ?_⟩
    exact qCollapseSigns hs hu h₁.le hb (hnarrow h₁) hsmall
  have htu : T ≤ u := le_of_not_gt h₁
  by_cases h₂ : u + 4 * T ≤ 1
  · refine ⟨1, 0, 0, 0, Or.inl ⟨rfl, rfl, le_rfl, by norm_num⟩,
      le_rfl, hT.le, ?_⟩
    exact qRotationSigns hs hu hu' hb hba hsmall le_rfl
      (by norm_num) (by simpa using htu) (Or.inl h₂)
  · have ha := hwide (by linarith)
    have ha₀ : 0 < a := by linarith
    let z := 4 / a
    have hz : 0 ≤ z := by dsimp [z]; positivity
    have hz' : z ≤ 1 / 4 := by
      dsimp [z]
      apply (div_le_iff₀ ha₀).mpr
      linarith
    have hza : z * a = 4 := div_mul_cancel₀ _ ha₀.ne'
    refine ⟨1, z, 0, 0, Or.inl ⟨rfl, rfl, hz, hz'⟩, le_rfl, hT.le, ?_⟩
    exact qRotationSigns hs hu hu' hb hba hsmall hz hza.le
      (by rw [hza]; linarith) (Or.inr hza)

private lemma qHRealize {f : QForms} {g : QAxes} {e : QKey ≃ QLabel}
    {T r z c w : ℝ} (hsmall : T ≤ 1 / 10000000000)
    (hm : qMode r z c) (hw : 0 ≤ w) (hw' : w ≤ T)
    (hs : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : QKey,
      qHVertex g k + t • qHVelocity g r z c w k ∈ closedOrthant f (e k)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ L : QList,
      IsClosedOrthantTransversal f L ∧
      ∀ σ, ‖qHList g e σ + t • qBList g e r z c σ - L σ‖ ≤ 10 * T ^ 2 := by
  intro t ht
  have hpoint (σ : QLabel) :
      ∃ d : Euc 3, (‖d‖ = 1 ∧ d ∈ closedOrthant f σ) ∧
        ‖qHList g e σ + t • qBList g e r z c σ - d‖ ≤ 10 * T ^ 2 := by
    obtain ⟨k, rfl⟩ := e.surjective σ
    rw [qHListEval, qBListEval]
    obtain ⟨ho, hv⟩ := qHVelocityBounds g k hm hw (by linarith)
    exact qNormalizeMotion _ _ _ ht.1 ht.2 (qHUnit g k) hv ho
      (qHVelocityError g k r z c w T hw hw') (hs t ht k)
  choose L hL he using hpoint
  exact ⟨L, hL, he⟩

private lemma qMotionFrame (f : QForms) (hf : LinearIndependent ℝ f)
    (T : ℝ) (hT : 0 < T) (hsmall : T ≤ 1 / 10000000000) :
    ∃ (U B : QList) (F : Fin 12 → QFace U),
      (∀ σ, ‖B σ‖ ≤ 3) ∧
      (∀ i, (∀ σ, inner ℝ (qNormal (F i)) (U σ) = R_const →
          σ = (F i).a ∨ σ = (F i).b ∨ σ = (F i).c) ∧
        2 * qFaceSpeed (F i) B (F i).a + 2 * qFaceSpeed (F i) B (F i).b +
          3 * qFaceSpeed (F i) B (F i).c = 0 ∧
        ∃ σ, inner ℝ (qNormal (F i)) (U σ) = R_const ∧
          1 / 4 ≤ |qFaceSpeed (F i) B σ|) ∧
      (∀ y : Euc 3, ‖y‖ = 1 →
        ∃ (i : Fin 12) (a b c : ℝ), 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
          y = a • U (F i).a + b • U (F i).b + c • U (F i).c) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ L : QList,
        IsClosedOrthantTransversal f L ∧
        ∀ σ, ‖U σ + t • B σ - L σ‖ ≤ 10 * T ^ 2 := by
  obtain ⟨g, e, u, a, b, hu, hu', hb, hba, hwide, hnarrow, hs⟩ :=
    qSectorExists f hf T hT hsmall
  obtain ⟨r, z, c, w, hm, hw, hw', hsign⟩ :=
    qChooseMode hT hsmall hu hu' hb hba hwide hnarrow hs
  let U := qHList g e
  let B := qBList g e r z c
  let E : Fin 12 ≃ Bool × Bool × Fin 3 :=
    Fintype.equivOfCardEq (by simp)
  let F := fun i : Fin 12 => qHFace g e (E i).1 (E i).2.1 (E i).2.2
  refine ⟨U, B, F, ?_, ?_, ?_, qHRealize hsmall hm hw hw' hsign⟩
  · intro σ
    exact (qHVelocityBounds g (e.symm σ) hm
      (le_refl (0 : ℝ)) (by norm_num)).2
  · intro i
    let s := (E i).1
    let p := (E i).2.1
    let j := (E i).2.2
    refine ⟨qHFaceExact g e s p j, qHStationary g e s p j r z c,
      (F i).b, ?_, qHFast g e s p j hm⟩
    exact (qSolveEval (F i) R_const R_const R_const).2.1
  · intro y _
    obtain ⟨s, p, j, α, β, γ, hα, hβ, hγ, he⟩ := qHCone g e y
    obtain ⟨i, hi⟩ := E.surjective (s, p, j)
    refine ⟨i, α, β, γ, hα, hβ, hγ, ?_⟩
    dsimp only [F, U]
    rw [hi]
    change y = α • qHList g e (e (qKeyA s j)) +
      β • qHList g e (e (qKeyB s j)) + γ • qHList g e (e (p, 3))
    rwa [qHListEval, qHListEval, qHListEval]

private lemma qMotionData (f : QForms) (hf : LinearIndependent ℝ f)
    (T : ℝ) (hT : 0 < T) (hsmall : T ≤ 1 / 10000000000) :
    ∃ (U B : QList) (N W : Fin 12 → Euc 3),
      (∀ σ, ‖B σ‖ ≤ 3) ∧
      (∀ i, ‖N i‖ = 1 ∧ 1 / 4 ≤ ‖W i‖ ∧ ‖W i‖ ≤ 9 ∧
        inner ℝ (W i) (N i) = 0 ∧
        (∀ σ, inner ℝ (N i) (U σ) = R_const →
          inner ℝ (W i) (U σ) = -inner ℝ (N i) (B σ)) ∧
        ∀ (z : Euc 3) (b : ℝ), 0 ≤ b →
          (∀ σ, inner ℝ (N i) (U σ) = R_const → inner ℝ z (U σ) ≤ b) →
          ‖z‖ ≤ 8 * b + 11 * |inner ℝ z (N i)|) ∧
      (∀ y : Euc 3, ‖y‖ = 1 →
        ∃ i σ, 0 ≤ inner ℝ y (N i) ∧
          R_const ≤ inner ℝ y (N i) * inner ℝ y (U σ)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ L : QList,
        IsClosedOrthantTransversal f L ∧
        ∀ σ, ‖U σ + t • B σ - L σ‖ ≤ 10 * T ^ 2 := by
  obtain ⟨U, B, F, hB, hF, hrad, hmove⟩ :=
    qMotionFrame f hf T hT hsmall
  let N := fun i => qNormal (F i)
  let v := fun i => qFaceSpeed (F i) B
  let W := fun i => qSolve (F i) (v i (F i).a) (v i (F i).b) (v i (F i).c)
  have hN (i : Fin 12) : ‖N i‖ = 1 := qNormalUnit (F i)
  have heval (i : Fin 12) :
      inner ℝ (W i) (U (F i).a) = v i (F i).a ∧
      inner ℝ (W i) (U (F i).b) = v i (F i).b ∧
      inner ℝ (W i) (U (F i).c) = v i (F i).c :=
    qSolveEval (F i) _ _ _
  have hderiv (i : Fin 12) (σ : Fin 3 → Bool)
      (hσ : inner ℝ (N i) (U σ) = R_const) :
      inner ℝ (W i) (U σ) = v i σ := by
    rcases (hF i).1 σ hσ with rfl | rfl | rfl
    · exact (heval i).1
    · exact (heval i).2.1
    · exact (heval i).2.2
  have hspeed (i : Fin 12) (σ : Fin 3 → Bool) : |v i σ| ≤ 3 := by
    change |-inner ℝ (N i) (B σ)| ≤ 3
    rw [abs_neg]
    apply (abs_real_inner_le_norm _ _).trans
    rw [hN, one_mul]
    exact hB σ
  refine ⟨U, B, N, W, hB, ?_, ?_, hmove⟩
  · intro i
    obtain ⟨ha, hb, hc⟩ := heval i
    refine ⟨hN i, ?_, ?_, ?_, hderiv i, ?_⟩
    · obtain ⟨σ, hσ, hfast⟩ := (hF i).2.2
      have hu : ‖U σ‖ = 1 := by
        rcases (hF i).1 σ hσ with rfl | rfl | rfl
        · exact (F i).ha
        · exact (F i).hb
        · exact (F i).hc
      have hi := abs_real_inner_le_norm (W i) (U σ)
      rw [hderiv i σ hσ, hu, mul_one] at hi
      exact hfast.trans hi
    · have hsize := qFaceSize (F i) (W i) (M := 3) (by norm_num)
        (by rw [ha]; exact hspeed i _)
        (by rw [hb]; exact hspeed i _)
        (by rw [hc]; exact hspeed i _)
      linarith
    · have he := qNormalSum (F i) (W i)
      rw [ha, hb, hc] at he
      have hstat : 2 * v i (F i).a + 2 * v i (F i).b + 3 * v i (F i).c = 0 :=
        (hF i).2.1
      rw [hstat, mul_zero] at he
      change inner ℝ (W i) (qNormal (F i)) = 0
      linarith
    · intro z b hb₀ hbound
      obtain ⟨hn₁, hn₂, hn₃⟩ := qSolveEval (F i) R_const R_const R_const
      exact qFaceOneSided (F i) z b hb₀
        (hbound _ hn₁) (hbound _ hn₂) (hbound _ hn₃)
  · intro y hy
    obtain ⟨i, a, b, c, ha, hb, hc, he⟩ := hrad y hy
    exact ⟨i, qRadialFace (F i) y hy a b c ha hb hc he⟩

private lemma qMotion (f : QForms) (hf : LinearIndependent ℝ f)
    (T : ℝ) (hT : 0 < T) (hsmall : T ≤ 1 / 10000000000) :
    ∃ N W : Fin 12 → Euc 3,
      (∀ i, 1 / 4 ≤ ‖W i‖) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∃ L : QList,
        IsClosedOrthantTransversal f L ∧
        ∀ y : Euc 3, ‖y‖ = 1 →
          (∀ σ, inner ℝ y (L σ) ≤ R_const + T ^ 2) →
          ∃ i, ‖y - (N i + t • W i)‖ ≤ 5000 * T ^ 2 := by
  obtain ⟨U, B, N, W, hB, hface, hrad, hmove⟩ :=
    qMotionData f hf T hT hsmall
  refine ⟨N, W, fun i => (hface i).2.1, ?_⟩
  intro t ht
  obtain ⟨L, hL, herr⟩ := hmove t ht
  refine ⟨L, hL, ?_⟩
  intro y hy hs
  have hlin (σ : Fin 3 → Bool) :
      inner ℝ y (U σ) + t * inner ℝ y (B σ) ≤ R_const + 11 * T ^ 2 := by
    have h := qInnerLe y (U σ + t • B σ - L σ)
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, hy, one_mul] at h
    linarith [hs σ, herr σ]
  have hbase (σ : Fin 3 → Bool) : inner ℝ y (U σ) ≤ R_const + 5 * T := by
    have h := qInnerLe y (-B σ)
    rw [inner_neg_right, norm_neg, hy, one_mul] at h
    have hb : -3 ≤ inner ℝ y (B σ) := by linarith [hB σ]
    have ht' := mul_le_mul_of_nonneg_left hb ht.1
    have hsq : T ^ 2 ≤ T / 10 := by nlinarith
    linarith [hlin σ, ht.2]
  obtain ⟨i, σ, hpos, hproj⟩ := hrad y hy
  obtain ⟨hn, _, hw, horth, hderiv, hnorm⟩ := hface i
  have hi : inner ℝ y (N i) ≤ 1 := by
    simpa [hy, hn] using qInnerLe y (N i)
  have hprod : R_const ≤ inner ℝ y (N i) * (R_const + 5 * T) :=
    hproj.trans (mul_le_mul_of_nonneg_left (hbase σ) hpos)
  have hnear : 1 - 10 * T ≤ inner ℝ y (N i) := by
    have hr := qRBounds.1
    nlinarith only [hprod, mul_le_mul_of_nonneg_right hi hT.le,
      mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hi)]
  let ℓ := ‖y - N i‖
  have hl : 0 ≤ ℓ := norm_nonneg _
  have hlsq : ℓ ^ 2 = 2 - 2 * inner ℝ y (N i) := by
    dsimp [ℓ]
    rw [norm_sub_sq_real, hy, hn]
    ring
  have hls : ℓ ≤ 1 / 100 := by
    nlinarith only [hlsq, hnear, hsmall, hl]
  let z := y - (N i + t • W i)
  have hz : 0 ≤ ‖z‖ := norm_nonneg _
  have hzn : |inner ℝ z (N i)| = ℓ ^ 2 / 2 := by
    dsimp [z]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, horth,
      real_inner_self_eq_norm_sq, hn]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have hzb (a : Fin 3 → Bool) (ha : inner ℝ (N i) (U a) = R_const) :
      inner ℝ z (U a) ≤ 11 * T ^ 2 + 3 * ℓ * T := by
    have h := qInnerLe (N i - y) (B a)
    rw [inner_sub_left, norm_sub_rev] at h
    have hd : inner ℝ (N i) (B a) - inner ℝ y (B a) ≤ ℓ * 3 :=
      h.trans (mul_le_mul_of_nonneg_left (hB a) hl)
    have hd' := mul_le_mul_of_nonneg_left hd ht.1
    have hm := mul_le_mul_of_nonneg_left ht.2 hl
    dsimp [z]
    rw [inner_sub_left, inner_add_left, real_inner_smul_left, ha, hderiv a ha]
    linarith [hlin a]
  have hest := hnorm z (11 * T ^ 2 + 3 * ℓ * T) (by positivity) hzb
  rw [hzn] at hest
  have he : ℓ ≤ ‖z‖ + 9 * T := by
    have heq : y - N i = z + t • W i := by
      dsimp [z]
      abel
    dsimp [ℓ]
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mul_le_mul_of_nonneg_left hw ht.1
    linarith [ht.2]
  have hlt : ℓ * T ≤ ‖z‖ / 100 + 9 * T ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right he hT.le,
      mul_le_mul_of_nonneg_left hsmall hz, hz]
  have hl2 : ℓ ^ 2 ≤ ‖z‖ / 10 + 81 * T ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right he hl,
      mul_le_mul_of_nonneg_left hls hz, hlt]
  refine ⟨i, ?_⟩
  change ‖z‖ ≤ 5000 * T ^ 2
  have hlt' : ℓ * T ≤ ‖z‖ / 1000 + 9 * T ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_right he hT.le,
      mul_le_mul_of_nonneg_left hsmall hz, hz]
  linarith [sq_nonneg T]

private lemma qPick {I : Type} [Fintype I] {n : ℕ}
    (hn : Fintype.card I < n) (r : ℝ) (a : Fin n → I → Euc 3)
    (b : I → Euc 3)
    (hsep : ∀ k l, k ≠ l → ∀ i, 2 * r < dist (a k i) (a l i)) :
    ∃ k, ∀ i, r < dist (a k i) (b i) := by
  by_contra h
  have hbad : ∀ k, ∃ i, dist (a k i) (b i) ≤ r := by
    intro k
    by_contra! h'
    exact h ⟨k, h'⟩
  choose p hp using hbad
  have hinj : Function.Injective p := by
    intro k l hkl
    by_contra hne
    have hk := hp k
    have hl := hp l
    rw [← hkl] at hl
    have ht := dist_triangle (a k (p k)) (b (p k)) (a l (p k))
    rw [dist_comm (b (p k))] at ht
    linarith [hsep k l hne (p k)]
  have hc := Fintype.card_le_of_injective p hinj
  rw [Fintype.card_fin] at hc
  omega

private lemma qGreedy {V : Type} (G : SimpleGraph V) (d : ℕ)
    (hd : IsDegenerate G d) (r : ℝ)
    (C : V → Fin (144 * d + 1) → Fin 12 → Euc 3)
    (hsep : ∀ x k l, k ≠ l → ∀ i,
      2 * r < dist (C x k i) (C x l i)) :
    ∃ c : V → Fin (144 * d + 1), ∀ x y, G.Adj x y →
      ∀ i j, r < dist (C x (c x) i) (C y (c y) j) := by
  obtain ⟨m, e, he⟩ := hd
  let K := Fin (144 * d + 1)
  have step : ∀ k : ℕ, ∃ c : V → K, ∀ i j : Fin m, i < j → j.val < k →
      G.Adj (e i) (e j) → ∀ a b, r < dist (C (e i) (c (e i)) a)
        (C (e j) (c (e j)) b) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
      intro i j _ hj
      omega
    | succ k ih =>
      obtain ⟨c, hc⟩ := ih
      by_cases hk : k < m
      · let u : Fin m := ⟨k, hk⟩
        let s := Finset.univ.filter (fun j : Fin m => j < u ∧ G.Adj (e j) (e u))
        let I := ↥s × Fin 12 × Fin 12
        have hcard : Fintype.card I < 144 * d + 1 := by
          have hs : s.card ≤ d := he u
          dsimp [I]
          rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe,
            Fintype.card_fin]
          omega
        let A := fun (l : K) (p : I) => C (e u) l p.2.1
        let B := fun p : I => C (e p.1.val) (c (e p.1.val)) p.2.2
        obtain ⟨l, hl⟩ := qPick hcard r A B
          (fun i j hij p => hsep (e u) i j hij p.2.1)
        refine ⟨Function.update c (e u) l, ?_⟩
        intro i j hij hj hadj a b
        have hiu : i ≠ u := by
          intro h
          subst i
          have : u.val = k := rfl
          omega
        have hei : e i ≠ e u := e.injective.ne hiu
        rw [Function.update_of_ne hei]
        by_cases hju : j = u
        · subst j
          rw [Function.update_self, dist_comm]
          have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hadj⟩
          exact hl (⟨i, his⟩, b, a)
        · have hej : e j ≠ e u := e.injective.ne hju
          rw [Function.update_of_ne hej]
          have hjk : j.val < k := by
            have hu : u.val = k := rfl
            have hn : j.val ≠ u.val := fun h => hju (Fin.ext h)
            omega
          exact hc i j hij hjk hadj a b
      · refine ⟨c, ?_⟩
        intro i j hij _ hadj a b
        exact hc i j hij (by omega) hadj a b
  obtain ⟨c, hc⟩ := step m
  refine ⟨c, ?_⟩
  intro x y hxy a b
  obtain ⟨i, rfl⟩ := e.surjective x
  obtain ⟨j, rfl⟩ := e.surjective y
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hc i j hij j.isLt hxy a b
  · subst j
    exact (hxy.ne rfl).elim
  · rw [dist_comm]
    exact hc j i hij i.isLt hxy.symm b a

private noncomputable def qTime (d : ℕ) : ℝ :=
  (1 / 10000000000) / ((d : ℝ) + 1)

private noncomputable def qGrid (d : ℕ) (k : Fin (144 * d + 1)) : ℝ :=
  (k.val : ℝ) * (100000 * qTime d ^ 2)

private lemma qTimePos (d : ℕ) : 0 < qTime d := by
  unfold qTime
  positivity

private lemma qTimeSmall (d : ℕ) : qTime d ≤ 1 / 10000000000 := by
  unfold qTime
  apply (div_le_iff₀ (by positivity : 0 < (d : ℝ) + 1)).mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private lemma qGridMem (d : ℕ) (k : Fin (144 * d + 1)) :
    qGrid d k ∈ Set.Icc (0 : ℝ) (qTime d) := by
  have ht := qTimePos d
  have he : ((d : ℝ) + 1) * qTime d = 1 / 10000000000 := by
    unfold qTime
    field_simp
  have hk : k.val ≤ 144 * d := by omega
  have hk' : (k.val : ℝ) ≤ 144 * (d : ℝ) := by exact_mod_cast hk
  refine ⟨by unfold qGrid; positivity, ?_⟩
  calc
    qGrid d k ≤ (144 * ((d : ℝ) + 1)) * (100000 * qTime d ^ 2) := by
      unfold qGrid
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 14400000 * (((d : ℝ) + 1) * qTime d) * qTime d := by ring
    _ ≤ qTime d := by rw [he]; linarith

private lemma qGridSep (d : ℕ) (k l : Fin (144 * d + 1)) (hkl : k ≠ l) :
    100000 * qTime d ^ 2 ≤ |qGrid d k - qGrid d l| := by
  have h : (1 : ℝ) ≤ |(k.val : ℝ) - (l.val : ℝ)| := by
    rcases lt_or_gt_of_ne hkl with h | h
    · have h' : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have h' : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith)]
      linarith
  unfold qGrid
  rw [← sub_mul, abs_mul, abs_of_nonneg
    (show 0 ≤ 100000 * qTime d ^ 2 by positivity)]
  exact le_mul_of_one_le_left (by positivity) h

private lemma qStrictGain {V : Type} [Fintype V] (G : SimpleGraph V)
    (d : ℕ) (hG : HasEdge G) (hd : IsDegenerate G d)
    (f : V → QForms) (hf : ∀ x, LinearIndependent ℝ (f x)) :
    HasStrictEdgeInradiusGain G f
      (R_const + (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2) := by
  let T := qTime d
  have hT : 0 < T := qTimePos d
  have hsmall : T ≤ 1 / 10000000000 := qTimeSmall d
  choose N W hw hm using fun x => qMotion (f x) (hf x) T hT hsmall
  let C := fun x (k : Fin (144 * d + 1)) (i : Fin 12) =>
    N x i + qGrid d k • W x i
  have hsep : ∀ x k l, k ≠ l → ∀ i,
      2 * (10000 * T ^ 2) < dist (C x k i) (C x l i) := by
    intro x k l hkl i
    dsimp [C]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    have hgrid : 100000 * T ^ 2 ≤ |qGrid d k - qGrid d l| :=
      qGridSep d k l hkl
    have hmul := mul_le_mul hgrid (hw x i)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (abs_nonneg _)
    nlinarith [sq_pos_of_pos hT]
  obtain ⟨c, hc⟩ := qGreedy G d hd (10000 * T ^ 2) C hsep
  choose L hL hclose using fun x => hm x (qGrid d (c x)) (qGridMem d (c x))
  have heq : (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2 = T ^ 2 := by
    dsimp [T, qTime]
    rw [div_pow]
    norm_num
  rw [heq]
  apply qOpenGain G hG f hf L hL
  intro x y hxy
  by_contra! h
  have hu : ∀ u ∈ transversalSet (L x) ∪ transversalSet (L y), ‖u‖ = 1 := by
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · obtain ⟨σ, rfl⟩ := qMem.mp hu
      exact (hL x σ).1
    · obtain ⟨σ, rfl⟩ := qMem.mp hu
      exact (hL y σ).1
  obtain ⟨z, hz, hmin⟩ := qMinDirection (qUnionNonempty (L x) (L y)) hu
  obtain ⟨i, hi⟩ := hclose x z hz (fun σ =>
    (hmin (L x σ) (Finset.mem_union_left _ (qMem.mpr ⟨σ, rfl⟩))).trans h)
  obtain ⟨j, hj⟩ := hclose y z hz (fun σ =>
    (hmin (L y σ) (Finset.mem_union_right _ (qMem.mpr ⟨σ, rfl⟩))).trans h)
  have hi' : dist z (C x (c x) i) ≤ 5000 * T ^ 2 := by
    rw [dist_eq_norm]
    exact hi
  have hj' : dist z (C y (c y) j) ≤ 5000 * T ^ 2 := by
    rw [dist_eq_norm]
    exact hj
  have ht := dist_triangle (C x (c x) i) z (C y (c y) j)
  rw [dist_comm (C x (c x) i) z] at ht
  linarith [hc x y hxy i j]

private def qLimit (L : QList) : Prop :=
  ∀ σ, ‖L σ‖ = 1 ∧
    (∀ i, 0 ≤ signVal (σ i) * L σ 0) ∧
    (σ 0 = σ 2 → σ 0 ≠ σ 1 →
      L σ 1 = 0 ∧ 0 ≤ signVal (σ 0) * L σ 2) ∧
    (σ 0 ≠ σ 2 → 0 ≤ signVal (σ 2) * L σ 1)

private lemma qAlternating {ε s a b c : ℝ} (hε : 0 < ε)
    (h₀ : 0 < s * (a + -ε * b + (-ε) ^ 2 * c))
    (h₁ : 0 < -s * a)
    (h₂ : 0 < s * (a + ε * b + ε ^ 2 * c)) :
    0 ≤ s * (-b + ε * c) ∧ 0 ≤ s * (b + ε * c) ∧ 0 ≤ s * c := by
  have hleft : 0 ≤ s * (-b + ε * c) := by
    by_contra! h
    have hn := mul_neg_of_pos_of_neg hε h
    linarith
  have hright : 0 ≤ s * (b + ε * c) := by
    by_contra! h
    have hn := mul_neg_of_pos_of_neg hε h
    linarith
  refine ⟨hleft, hright, ?_⟩
  by_contra! h
  have hn := mul_neg_of_pos_of_neg hε h
  linarith

private lemma qLimitOfTendsto {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n)
    (he : Tendsto ε atTop (𝓝 0)) {M : ℕ → QList} {L : QList}
    (hm : ∀ n, IsOrthantTransversal (qVandermonde (ε n)) (M n))
    (hl : Tendsto M atTop (𝓝 L)) : qLimit L := by
  intro σ
  have hx : Tendsto (fun n => M n σ) atTop (𝓝 (L σ)) :=
    tendsto_pi_nhds.mp hl σ
  have hc (i : Fin 3) : Tendsto (fun n => M n σ i) atTop (𝓝 (L σ i)) := by
    have hcont : Continuous (fun x : Euc 3 => x i) := by fun_prop
    exact (hcont.tendsto (L σ)).comp hx
  have hn : ‖L σ‖ = 1 := by
    have ht : Tendsto (fun n => ‖M n σ‖) atTop (𝓝 1) := by
      simpa only [funext (fun n => (hm n σ).1)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    exact tendsto_nhds_unique hx.norm ht
  refine ⟨hn, ?_, ?_, ?_⟩
  · intro i
    have hnode : Tendsto (fun n => qNodes (ε n) i) atTop (𝓝 0) := by
      fin_cases i
      · simpa [qNodes] using he.neg
      · simpa [qNodes] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
      · simpa [qNodes] using he
    have ht : Tendsto
        (fun n => signVal (σ i) * qVandermonde (ε n) i (M n σ))
        atTop (𝓝 (signVal (σ i) * L σ 0)) := by
      have ht' := (tendsto_const_nhds (x := signVal (σ i))).mul
        (((hc 0).add (hnode.mul (hc 1))).add ((hnode.pow 2).mul (hc 2)))
      simpa [qVandermonde] using ht'
    exact ge_of_tendsto' ht (fun n => ((hm n σ).2 i).le)
  · intro h02 h01
    have hsign : signVal (σ 1) = -signVal (σ 0) := by
      cases ha : σ 0 <;> cases hb : σ 1 <;> simp_all [signVal]
    have halt (n : ℕ) :
        0 ≤ signVal (σ 0) * (-M n σ 1 + ε n * M n σ 2) ∧
        0 ≤ signVal (σ 0) * (M n σ 1 + ε n * M n σ 2) ∧
        0 ≤ signVal (σ 0) * M n σ 2 := by
      apply qAlternating (a := M n σ 0) (hε n)
      · exact (hm n σ).2 0
      · have h := (hm n σ).2 1
        simpa [qVandermonde, qNodes, hsign] using h
      · have h := (hm n σ).2 2
        simpa [qVandermonde, qNodes, ← h02] using h
    have hs := tendsto_const_nhds (x := signVal (σ 0)) (f := atTop (α := ℕ))
    have ha : 0 ≤ signVal (σ 0) * (-L σ 1 + 0 * L σ 2) :=
      ge_of_tendsto' (hs.mul ((hc 1).neg.add (he.mul (hc 2)))) (fun n => (halt n).1)
    have hb : 0 ≤ signVal (σ 0) * (L σ 1 + 0 * L σ 2) :=
      ge_of_tendsto' (hs.mul ((hc 1).add (he.mul (hc 2)))) (fun n => (halt n).2.1)
    have hzero : signVal (σ 0) * L σ 1 = 0 := by linarith
    have hne : signVal (σ 0) ≠ 0 := by
      cases σ 0 <;> norm_num [signVal]
    exact ⟨(mul_eq_zero.mp hzero).resolve_left hne,
      ge_of_tendsto' (hs.mul (hc 2)) (fun n => (halt n).2.2)⟩
  · intro h02
    have hsign : signVal (σ 0) = -signVal (σ 2) := by
      cases ha : σ 0 <;> cases hb : σ 2 <;> simp_all [signVal]
    have hpos (n : ℕ) : 0 ≤ signVal (σ 2) * M n σ 1 := by
      have ha := (hm n σ).2 0
      have hb := (hm n σ).2 2
      change 0 < signVal (σ 0) *
        (M n σ 0 + -ε n * M n σ 1 + (-ε n) ^ 2 * M n σ 2) at ha
      change 0 < signVal (σ 2) *
        (M n σ 0 + ε n * M n σ 1 + ε n ^ 2 * M n σ 2) at hb
      rw [hsign] at ha
      by_contra! hneg
      have h := mul_neg_of_pos_of_neg (hε n) hneg
      linarith
    exact ge_of_tendsto'
      ((tendsto_const_nhds (x := signVal (σ 2))).mul (hc 1)) hpos

private lemma qApproxLimit {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ M : QList, IsOrthantTransversal (qVandermonde ε) M →
      ∃ L : QList, qLimit L ∧ ‖M - L‖ ≤ δ := by
  by_contra! h
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he : ∀ n, 0 < ε n := by
    intro n
    dsimp [ε]
    positivity
  have he' : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose M hm hfar using fun n => h (ε n) (he n)
  have hmem (n : ℕ) : M n ∈ Metric.closedBall (0 : QList) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro σ
    exact (hm n σ).1.le
  obtain ⟨L, _, φ, hφ, hlim⟩ :=
    (isCompact_closedBall (0 : QList) 1).tendsto_subseq hmem
  have hl : qLimit L := qLimitOfTendsto (fun n => he (φ n))
    (he'.comp hφ.tendsto_atTop) (fun n => hm (φ n)) hlim
  have hev := (Metric.tendsto_nhds.mp hlim) δ hδ
  obtain ⟨n, hn⟩ := hev.exists
  rw [dist_eq_norm] at hn
  exact (hfar (φ n) L hl).not_ge hn.le

private def qTube (A : ℝ) (B W Y : QList) (d t : ℝ) : Prop :=
  t ^ 2 ≤ A ^ 2 * d ∧ ‖Y - (B + t • W)‖ ≤ A * d

private noncomputable def qA : ℝ := Real.sqrt (3 / 4)

private lemma qASq : qA ^ 2 = 3 / 4 :=
  Real.sq_sqrt (by norm_num)

private lemma qABounds : 1 / 2 ≤ qA ∧ qA ≤ 1 := by
  have hp : 0 ≤ qA := Real.sqrt_nonneg _
  constructor <;> nlinarith [qASq]

private lemma qSignAbs (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

private def qEndIndex (j : Bool) : Fin 3 :=
  if j then 0 else 2

private structure QArc where
  l : Fin 3 → ℝ
  H : Fin 3 → ℝ
  x : Fin 3 → ℝ
  y : Fin 3 → ℝ
  l0 : ∀ i, 0 ≤ l i
  l1 : ∀ i, l i ≤ 1
  H0 : ∀ i, 3 / 5 ≤ H i
  H1 : ∀ i, H i ≤ 1
  circle : ∀ i, H i ^ 2 + l i ^ 2 = 1
  yBound : ∀ i, |y i| ≤ 1
  ends : ∀ j, x (qEndIndex j) = signVal j * H (qEndIndex j)
  closeX : ∑ i, l i * x i = 0
  closeY : ∑ i, l i * y i = 1
  energy : 3 / 4 ≤ ∑ i, l i ^ 2

private def qSupports (a : QArc) (r h t s : ℝ) : Prop :=
  ∀ i, |a.x i * t + a.y i * s| ≤ 2 / 5 ∧
    ∀ w : ℝ, 0 ≤ w →
      r * Real.sqrt (1 + w ^ 2) ≤
        max (a.H i) (max (a.x i * t + a.y i * s + w * h) (2 / 5))

private def qFits (a : Bool → QArc) (r h t s : ℝ) : Prop :=
  0 ≤ h ∧ h ≤ 1 ∧ h ^ 2 + t ^ 2 + s ^ 2 = 1 ∧
    ∀ b, qSupports (a b) r h t (signVal b * s)

private noncomputable def qLoss (r h : ℝ) : ℝ :=
  (1 - h) / 10 + (r - R_const) - 6 * max (R_const - r) 0

private lemma qSupportSlope {r h p H : ℝ}
    (hh₀ : 0 ≤ h) (hh : h ≤ 1)
    (hp : |p| ≤ 2 / 5) (hH₀ : 3 / 5 ≤ H) (hH : H ≤ 1)
    (hs : ∀ w : ℝ, 0 ≤ w →
      r * Real.sqrt (1 + w ^ 2) ≤ max H (max (p + w * h) (2 / 5))) :
    qA + qLoss r h ≤ H + 3 / 4 * p := by
  let w := H - p + (1 - h) / 5
  have hw₀ : 1 / 5 ≤ w := by
    dsimp [w]
    linarith [(abs_le.mp hp).2]
  have hw : w ≤ 2 := by
    dsimp [w]
    linarith [(abs_le.mp hp).1]
  have hwp : p + w * h ≤ H := by
    have hm := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hw₀)
    dsimp [w] at hm ⊢
    linarith
  let u := Real.sqrt (1 + w ^ 2)
  have hu₀ : 0 ≤ u := Real.sqrt_nonneg _
  have hu₂ : u ^ 2 = 1 + w ^ 2 := Real.sq_sqrt (by positivity)
  have hu₁ : 1 ≤ u := by nlinarith [sq_nonneg w]
  have hu : u ≤ 3 := by nlinarith
  have hr : r * u ≤ H :=
    (hs w (by linarith)).trans (max_le le_rfl (max_le hwp (by linarith)))
  have hR : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have ht : 4 / 7 * qA + 3 / 7 * w ≤ R_const * u := by
    have he : (R_const * u) ^ 2 = 3 / 7 * (1 + w ^ 2) := by
      rw [mul_pow, hR, hu₂]
    have hs₂ : (4 / 7 * qA + 3 / 7 * w) ^ 2 ≤ (R_const * u) ^ 2 := by
      nlinarith only [he, qASq, sq_nonneg (w - qA)]
    have hpos : 0 ≤ R_const * u :=
      mul_nonneg (by linarith [qRBounds.1]) hu₀
    by_contra! hbad
    have hm := mul_pos (sub_pos.mpr hbad)
      (show 0 < 4 / 7 * qA + 3 / 7 * w + R_const * u by linarith)
    linarith
  have hdiff :
      R_const * u + (r - R_const) - 3 * max (R_const - r) 0 ≤ r * u := by
    rcases le_total R_const r with h | h
    · rw [max_eq_right (by linarith : R_const - r ≤ 0)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu₁)]
    · rw [max_eq_left (sub_nonneg.mpr h)]
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  have hmax := le_max_left (R_const - r) (0 : ℝ)
  have hmax₀ := le_max_right (R_const - r) (0 : ℝ)
  unfold qLoss
  dsimp [w] at ht
  linarith

private noncomputable def qSlack (a : QArc) (t s E : ℝ) (i : Fin 3) : ℝ :=
  a.H i + 3 / 4 * (a.x i * t + a.y i * s) - qA - E

private lemma qGapCost {l H : ℝ} (hl : 0 ≤ l) (hc : H ^ 2 + l ^ 2 = 1) :
    l * (H - qA) + (l - 1 / 2) ^ 2 / 4 ≤
      (1 / 4 - l ^ 2) / (4 * qA) := by
  have ha : 0 < qA := by linarith [qABounds.1]
  apply (le_div_iff₀ (by positivity)).mpr
  have he : l * (H ^ 2 + l ^ 2 - qA ^ 2) = l * (1 / 4) := by
    rw [hc, qASq]
    ring
  have h₁ := mul_nonneg hl (sq_nonneg (H - qA))
  have h₂ := mul_nonneg
    (show 0 ≤ l + 1 / 2 - qA / 2 by linarith [qABounds.2])
    (sq_nonneg (l - 1 / 2))
  linarith only [he, h₁, h₂]

private lemma qArcMass (a : QArc) :
    0 < ∑ i, a.l i ∧ ∑ i, a.l i ≤ 3 := by
  have h₁ : ∑ i, a.l i ^ 2 ≤ ∑ i, a.l i := by
    apply Finset.sum_le_sum
    intro i _
    nlinarith [a.l0 i, a.l1 i]
  have h₂ : ∑ i, a.l i ≤ ∑ _i : Fin 3, (1 : ℝ) :=
    Finset.sum_le_sum (fun i _ => a.l1 i)
  norm_num at h₂
  exact ⟨by linarith [a.energy], h₂⟩

private lemma qArcBudget (a : QArc) (t s E : ℝ)
    (hs : ∀ i, 0 ≤ qSlack a t s E i) (j : Fin 3) :
    a.l j * qSlack a t s E j + (a.l j - 1 / 2) ^ 2 / 4 +
      E * (∑ i, a.l i) ≤ 3 / 4 * s := by
  let cost := fun i : Fin 3 =>
    a.l i * qSlack a t s E i + (a.l i - 1 / 2) ^ 2 / 4
  have hcost (i : Fin 3) : 0 ≤ cost i :=
    add_nonneg (mul_nonneg (a.l0 i) (hs i)) (by positivity)
  have hsingle : cost j ≤ ∑ i, cost i :=
    Finset.single_le_sum (fun i _ => hcost i) (Finset.mem_univ j)
  have hsum : ∑ i, cost i ≤
      ∑ i, ((1 / 4 - a.l i ^ 2) / (4 * qA) +
        (3 / 4 * t) * (a.l i * a.x i) +
        (3 / 4 * s) * (a.l i * a.y i) - E * a.l i) := by
    apply Finset.sum_le_sum
    intro i _
    dsimp [cost, qSlack]
    linarith only [qGapCost (a.l0 i) (a.circle i)]
  have henergy : (∑ i, (1 / 4 - a.l i ^ 2)) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    have he : (∑ _i : Fin 3, (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rw [he]
    exact sub_nonpos.mpr a.energy
  have ha : 0 < qA := by linarith [qABounds.1]
  have hdiv : (∑ i, (1 / 4 - a.l i ^ 2)) / (4 * qA) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg henergy (by positivity)
  conv at hsum =>
    rhs
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      a.closeX, a.closeY]
  change cost j + E * (∑ i, a.l i) ≤ 3 / 4 * s
  linarith

private structure QEstimate (a : Bool → QArc) (d h t s : ℝ) : Prop where
  nonneg : 0 ≤ d
  height : 1 - h ≤ 70 * d
  tilt : t ^ 2 ≤ 140 * d
  side : |s| ≤ 28 * d
  gap : ∀ b i, ((a b).l i - 1 / 2) ^ 2 ≤ 168 * d
  midpoint : ∀ b i,
    |(a b).H i + 3 / 4 * (a b).x i * t - qA| ≤ 200 * d

private lemma qEstimate {a : Bool → QArc} {r h t s : ℝ}
    (hf : qFits a r h t s) (hnear : R_const - r ≤ 1 / 10000) :
    QEstimate a (R_const - r) h t s := by
  obtain ⟨hh₀, hh, hunit, hs⟩ := hf
  let E := qLoss r h
  let d := R_const - r
  have hsl (b : Bool) (i : Fin 3) :
      0 ≤ qSlack (a b) t (signVal b * s) E i := by
    have hc := qSupportSlope hh₀ hh ((hs b i).1)
      ((a b).H0 i) ((a b).H1 i) ((hs b i).2)
    dsimp [qSlack, E]
    linarith
  have hb (b : Bool) (i : Fin 3) :=
    qArcBudget (a b) t (signVal b * s) E (hsl b) i
  have hm (b : Bool) :
      E * (∑ i, (a b).l i) ≤ 3 / 4 * (signVal b * s) := by
    linarith only [hb b 0, mul_nonneg ((a b).l0 0) (hsl b 0),
      sq_nonneg ((a b).l 0 - 1 / 2)]
  have htrue := hm true
  have hfalse := hm false
  norm_num [signVal] at htrue hfalse
  have hE : E ≤ 0 := by
    by_contra! hp
    have h₁ := mul_pos hp (qArcMass (a true)).1
    have h₂ := mul_pos hp (qArcMass (a false)).1
    linarith
  have hd : 0 ≤ d := by
    by_contra! hneg
    have he : max (R_const - r) 0 = 0 := max_eq_right hneg.le
    dsimp [E, qLoss] at hE
    rw [he] at hE
    dsimp [d] at hneg
    linarith
  have heq : E = (1 - h) / 10 - 7 * d := by
    dsimp [E, qLoss]
    rw [max_eq_left hd]
    dsimp [d]
    ring
  have hheight : 1 - h ≤ 70 * d := by linarith
  have htilt : t ^ 2 ≤ 140 * d := by
    nlinarith [sq_nonneg s, sq_nonneg (1 - h)]
  have hElow : -7 * d ≤ E := by linarith
  have hmass (b : Bool) : -21 * d ≤ E * (∑ i, (a b).l i) := by
    have h₁ := mul_le_mul_of_nonneg_right hElow (qArcMass (a b)).1.le
    have h₂ := mul_le_mul_of_nonneg_left (qArcMass (a b)).2 hd
    linarith
  have hside : |s| ≤ 28 * d := by
    rw [abs_le]
    constructor <;> linarith [hmass true, hmass false]
  have hbound (b : Bool) (i : Fin 3) :
      (a b).l i * qSlack (a b) t (signVal b * s) E i +
        ((a b).l i - 1 / 2) ^ 2 / 4 ≤ 42 * d := by
    have hv : |signVal b * s| ≤ 28 * d := by
      rw [abs_mul, qSignAbs, one_mul]
      exact hside
    linarith only [hb b i, hmass b, (abs_le.mp hv).2]
  have hgap (b : Bool) (i : Fin 3) :
      ((a b).l i - 1 / 2) ^ 2 ≤ 168 * d := by
    linarith only [hbound b i, mul_nonneg ((a b).l0 i) (hsl b i)]
  refine ⟨hd, hheight, htilt, hside, hgap, ?_⟩
  intro b i
  have hd' : d ≤ 1 / 10000 := hnear
  have hl : 1 / 4 ≤ (a b).l i := by
    nlinarith only [hgap b i, hd', sq_nonneg ((a b).l i - 1 / 4)]
  have hsl' : qSlack (a b) t (signVal b * s) E i ≤ 168 * d := by
    have hmul := mul_le_mul_of_nonneg_right hl (hsl b i)
    linarith only [hbound b i, hmul, sq_nonneg ((a b).l i - 1 / 2)]
  have hy : |(a b).y i * (signVal b * s)| ≤ 28 * d := by
    rw [abs_mul, abs_mul, qSignAbs, one_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((a b).yBound i)).trans hside
  have hsl₀ := hsl b i
  unfold qSlack at hsl₀ hsl'
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hy).1, (abs_le.mp hy).2]

private lemma qEndpointLinear {d H l u : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1 / 10000)
    (hH₀ : 3 / 5 ≤ H) (hH : H ≤ 1) (hc : H ^ 2 + l ^ 2 = 1)
    (hu : u ^ 2 ≤ 140 * d) (hl : (l - 1 / 2) ^ 2 ≤ 168 * d)
    (he : |H + u * H - qA| ≤ 200 * d) :
    |2 * H ^ 2 - 1 - (1 / 2 - 3 * u)| ≤ 3000 * d ∧
    |2 * H * l - (qA + 2 * qA * u)| ≤ 3000 * d := by
  have he₂ : (H + u * H - qA) ^ 2 ≤ 8 * d := by
    have hp := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hp
    nlinarith only [hp, mul_le_mul_of_nonneg_left hd' hd]
  have huH : (u * H) ^ 2 ≤ 140 * d := by
    rw [mul_pow]
    have hH₂ : H ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_of_le_one_right (sq_nonneg _) hH₂).trans hu
  have hΔ : (H - qA) ^ 2 ≤ 296 * d := by
    nlinarith only [he₂, huH, sq_nonneg (H + 2 * u * H - qA)]
  have hc₁ : |u * (H - qA)| ≤ 218 * d := by
    rw [abs_le]
    constructor
    · nlinarith only [hu, hΔ, sq_nonneg (u + (H - qA))]
    · nlinarith only [hu, hΔ, sq_nonneg (u - (H - qA))]
  have hlin : |H - qA + u * qA| ≤ 418 * d := by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp he).1, (abs_le.mp he).2,
      (abs_le.mp hc₁).1, (abs_le.mp hc₁).2]
  have hl' : |l - 1 / 2 + 2 * qA * (H - qA)| ≤ 464 * d := by
    rw [abs_le]
    constructor <;> nlinarith only [hc, qASq, hΔ, hl,
      sq_nonneg (H - qA), sq_nonneg (l - 1 / 2), hd]
  have hcross : |(H - qA) * (l - 1 / 2)| ≤ 232 * d := by
    rw [abs_le]
    constructor
    · nlinarith only [hΔ, hl, sq_nonneg ((H - qA) + (l - 1 / 2))]
    · nlinarith only [hΔ, hl, sq_nonneg ((H - qA) - (l - 1 / 2))]
  have hmul (z C : ℝ) (hz : |z| ≤ C) : |qA * z| ≤ C := by
    rw [abs_mul, abs_of_nonneg (by linarith [qABounds.1] : 0 ≤ qA)]
    exact (mul_le_of_le_one_left (abs_nonneg _) qABounds.2).trans hz
  have hx := hmul _ _ hlin
  have hy := hmul _ _ hl'
  have huA : u * qA ^ 2 = u * (3 / 4) := by rw [qASq]
  have hHA : (H - qA) * qA ^ 2 = (H - qA) * (3 / 4) := by rw [qASq]
  constructor
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1, (abs_le.mp hx).2,
      hΔ, sq_nonneg (H - qA), qASq, huA, hd]
  · rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hy).1, (abs_le.mp hy).2,
      (abs_le.mp hlin).1, (abs_le.mp hlin).2, (abs_le.mp hcross).1,
      (abs_le.mp hcross).2, hHA, hd]

private noncomputable def qVec (x y z : ℝ) : Euc 3 :=
  WithLp.toLp 2 ![x, y, z]

private lemma qVecNorm (x y z : ℝ) :
    ‖qVec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [qVec, Fin.sum_univ_succ, Real.norm_eq_abs, add_assoc]

private lemma qVecClose {x y z a b c u v w t e : ℝ}
    (hx : |x - (a + t * u)| ≤ e)
    (hy : |y - (b + t * v)| ≤ e)
    (hz : |z - (c + t * w)| ≤ e) :
    ‖qVec x y z - (qVec a b c + t • qVec u v w)‖ ≤ 3 * e := by
  have he : 0 ≤ e := (abs_nonneg _).trans hx
  have heq : qVec x y z - (qVec a b c + t • qVec u v w) =
      qVec (x - (a + t * u)) (y - (b + t * v)) (z - (c + t * w)) := by
    ext i
    fin_cases i <;> rfl
  have hx' := pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hz' := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hx' hy' hz'
  rw [heq]
  have hn := qVecNorm (x - (a + t * u)) (y - (b + t * v)) (z - (c + t * w))
  nlinarith [norm_nonneg (qVec (x - (a + t * u))
    (y - (b + t * v)) (z - (c + t * w)))]

private noncomputable def qPack (pole anchor : Bool → Euc 3)
    (point : Bool → Bool → Euc 3) : QList :=
  fun σ =>
    if σ 0 = σ 2 then
      if σ 0 = σ 1 then pole (σ 0) else anchor (σ 0)
    else point (σ 2) (σ 1)

private noncomputable def qBase : QList :=
  qPack (fun b => qVec (signVal b) 0 0)
    (fun b => qVec 0 0 (signVal b))
    (fun b j => qVec 0 (signVal b * qA) (signVal j / 2))

private noncomputable def qVelocity : QList :=
  qPack (fun _ => qVec 0 0 1)
    (fun _ => qVec 0 0 0)
    (fun b j => qVec 0 (signVal b * signVal j * (3 / 2) * qA) (-9 / 4))

private noncomputable def qArcY (a : QArc) (b j : Bool) : ℝ :=
  signVal b * (2 * a.H (qEndIndex j) * a.l (qEndIndex j))

private noncomputable def qArcZ (a : QArc) (j : Bool) : ℝ :=
  signVal j * (2 * a.H (qEndIndex j) ^ 2 - 1)

private noncomputable def qAssembly (a : Bool → QArc) (h t s : Bool → ℝ) : QList :=
  qPack (fun b => qVec (signVal b * h b) (s b) (t b))
    (fun b => qVec 0 0 (signVal b))
    (fun b j => qVec 0 (qArcY (a b) b j) (qArcZ (a b) j))

private lemma qArcPoint {a : Bool → QArc} {d h t s : ℝ}
    (he : QEstimate a d h t s) (hd : d ≤ 1 / 10000) (b j : Bool) :
    |qArcY (a b) b j -
      (signVal b * qA + t * (signVal b * signVal j * (3 / 2) * qA))| ≤ 3000 * d ∧
    |qArcZ (a b) j - (signVal j / 2 + t * (-9 / 4))| ≤ 3000 * d := by
  let i := qEndIndex j
  let u := 3 / 4 * signVal j * t
  have hu : u ^ 2 ≤ 140 * d := by
    dsimp [u]
    cases j <;> norm_num [signVal] <;> nlinarith [he.tilt, he.nonneg]
  have hm := he.midpoint b (qEndIndex j)
  rw [(a b).ends] at hm
  have hm' : |(a b).H i + u * (a b).H i - qA| ≤ 200 * d := by
    dsimp [i, u]
    convert hm using 2 <;> ring
  obtain ⟨hx, hy⟩ := qEndpointLinear he.nonneg hd
    ((a b).H0 i) ((a b).H1 i) ((a b).circle i) hu (he.gap b i) hm'
  constructor
  · have heq : qArcY (a b) b j -
        (signVal b * qA + t * (signVal b * signVal j * (3 / 2) * qA)) =
        signVal b * (2 * (a b).H i * (a b).l i - (qA + 2 * qA * u)) := by
      dsimp [qArcY, i, u]
      ring
    rw [heq, abs_mul, qSignAbs, one_mul]
    exact hy
  · have heq : qArcZ (a b) j - (signVal j / 2 + t * (-9 / 4)) =
        signVal j * (2 * (a b).H i ^ 2 - 1 - (1 / 2 - 3 * u)) := by
      dsimp [qArcZ, i, u]
      cases j <;> norm_num [signVal] <;> ring
    rw [heq, abs_mul, qSignAbs, one_mul]
    exact hx

private lemma qAssemblyClose {a : Bool → QArc} {h t s : Bool → ℝ} {r : ℝ}
    (hf : ∀ b, qFits a r (h b) (t b) (s b))
    (hnear : R_const - r ≤ 1 / 10000) :
    0 ≤ R_const - r ∧
    t true ^ 2 ≤ 140 * (R_const - r) ∧
    ‖qAssembly a h t s - (qBase + t true • qVelocity)‖ ≤
      9000 * (R_const - r) := by
  let d := R_const - r
  have he (b : Bool) : QEstimate a d (h b) (t b) (s b) :=
    qEstimate (hf b) hnear
  have hd : 0 ≤ d := (he true).nonneg
  have ht (b : Bool) : |t b - t true| ≤ 3000 * d := by
    have h₁ := (qArcPoint (he b) hnear true true).2
    have h₂ := (qArcPoint (he true) hnear true true).2
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  refine ⟨hd, (he true).tilt, ?_⟩
  change ‖qAssembly a h t s - (qBase + t true • qVelocity)‖ ≤ 9000 * d
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 9000 * d)).mpr
  intro σ
  change ‖qAssembly a h t s σ - (qBase σ + t true • qVelocity σ)‖ ≤ 9000 * d
  rw [show 9000 * d = 3 * (3000 * d) by ring]
  unfold qAssembly qBase qVelocity qPack
  by_cases h02 : σ 0 = σ 2
  · simp only [if_pos h02]
    by_cases h01 : σ 0 = σ 1
    · simp only [if_pos h01]
      apply qVecClose
      · have hh : h (σ 0) ≤ 1 := (hf (σ 0)).2.1
        have hh' := (he (σ 0)).height
        rw [mul_zero, add_zero, ← mul_sub_one, abs_mul, qSignAbs,
          one_mul, abs_of_nonpos (by linarith : h (σ 0) - 1 ≤ 0)]
        linarith
      · simpa only [mul_zero, add_zero, sub_zero] using
          (he (σ 0)).side.trans (show 28 * d ≤ 3000 * d by linarith)
      · simpa only [mul_one, zero_add] using ht (σ 0)
    · simp only [if_neg h01]
      apply qVecClose <;> simp <;> positivity
  · simp only [if_neg h02]
    obtain ⟨hy, hz⟩ := qArcPoint (he true) hnear (σ 2) (σ 1)
    exact qVecClose (by simp; positivity) hy hz

private lemma qSignSq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

private lemma qSignOpp {b c : Bool} (h : b ≠ c) :
    signVal b * signVal c = -1 := by
  cases b <;> cases c <;> norm_num [signVal] at *

private lemma qSignZero (b : Bool) {x : ℝ}
    (h : 0 ≤ signVal b * x) (h' : 0 ≤ signVal (!b) * x) :
    x = 0 := by
  cases b <;> norm_num [signVal] at h h' <;> linarith

private lemma qVecEta (v : Euc 3) : qVec (v 0) (v 1) (v 2) = v := by
  ext i
  fin_cases i <;> rfl

private lemma qCoordSq (v : Euc 3) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  have h := qVecNorm (v 0) (v 1) (v 2)
  rw [qVecEta] at h
  exact h

private lemma qCoordInner (v u : Euc 3) :
    inner ℝ v u = v 0 * u 0 + v 1 * u 1 + v 2 * u 2 := by
  have h := norm_sub_sq_real v u
  rw [qCoordSq, qCoordSq v, qCoordSq u] at h
  simp only [PiLp.sub_apply] at h
  linarith

private lemma qLinearTest (L : QList) (x y z : ℝ)
    (h : 0 < x ^ 2 + y ^ 2 + z ^ 2) :
    ∃ u ∈ transversalSet L,
      centeredInradius (transversalSet L) * Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) ≤
        x * u 0 + y * u 1 + z * u 2 := by
  let v := qVec x y z
  have hs : ‖v‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := qVecNorm x y z
  have hn : 0 < ‖v‖ := by nlinarith [norm_nonneg v]
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨u, hm, hi⟩ := exists_mem_ge_centeredInradius (qListNonempty L) hu
  rw [real_inner_smul_left] at hi
  have ht := mul_le_mul_of_nonneg_left hi hn.le
  rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, qCoordInner] at ht
  refine ⟨u, hm, ?_⟩
  rw [← hs, Real.sqrt_sq (norm_nonneg _), mul_comm]
  exact ht

private lemma qPackMem (pole anchor : Bool → Euc 3)
    (point : Bool → Bool → Euc 3) (u : Euc 3) :
    u ∈ transversalSet (qPack pole anchor point) ↔
      (∃ b, u = pole b) ∨ (∃ b, u = anchor b) ∨
        (∃ b j, u = point b j) := by
  rw [qMem]
  constructor
  · rintro ⟨σ, rfl⟩
    unfold qPack
    split
    · split
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, _, rfl⟩)
  · rintro (⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, j, rfl⟩)
    · exact ⟨fun _ => b, by simp [qPack]⟩
    · exact ⟨![b, !b, b], by cases b <;> simp [qPack]⟩
    · exact ⟨![!b, j, b], by cases b <;> simp [qPack]⟩

private noncomputable def qFlat (b : Bool) (θ : ℝ) : Euc 3 :=
  qVec 0 (signVal b * Real.sin θ) (Real.cos θ)

private lemma qFlatAngle (b : Bool) (u : Euc 3)
    (hu : ‖u‖ = 1) (h₀ : u 0 = 0) (h₁ : 0 ≤ signVal b * u 1) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ u = qFlat b θ := by
  have hc := qCoordSq u
  rw [hu, h₀] at hc
  have hz : -1 ≤ u 2 ∧ u 2 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (u 1)]
  let θ := Real.arccos (u 2)
  have ht : 0 ≤ θ := Real.arccos_nonneg _
  have ht' : θ ≤ Real.pi := Real.arccos_le_pi _
  have hcos : Real.cos θ = u 2 := Real.cos_arccos hz.1 hz.2
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi ht ht'
  have he : (signVal b * u 1) ^ 2 = Real.sin θ ^ 2 := by
    rw [mul_pow, qSignSq]
    have he' := Real.sin_sq_add_cos_sq θ
    rw [hcos] at he'
    linarith
  have he' : signVal b * u 1 = Real.sin θ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · linarith
  have hy : signVal b * Real.sin θ = u 1 := by
    rw [← he', ← mul_assoc, ← sq, qSignSq, one_mul]
  refine ⟨θ, ht, ht', ?_⟩
  unfold qFlat
  rw [hy, hcos, ← h₀, qVecEta]

private lemma qSortFlat (b : Bool) (P : Bool → Euc 3)
    (hp : ∀ j, ‖P j‖ = 1 ∧ P j 0 = 0 ∧ 0 ≤ signVal b * P j 1) :
    ∃ α β : ℝ, (0 ≤ α ∧ α ≤ β ∧ β ≤ Real.pi) ∧
      ∀ u, (∃ j, u = P j) ↔ u = qFlat b α ∨ u = qFlat b β := by
  obtain ⟨a, ha, ha', he⟩ :=
    qFlatAngle b (P true) (hp true).1 (hp true).2.1 (hp true).2.2
  obtain ⟨c, hc, hc', hf⟩ :=
    qFlatAngle b (P false) (hp false).1 (hp false).2.1 (hp false).2.2
  rcases le_total a c with h | h
  · refine ⟨a, c, ⟨ha, h, hc'⟩, ?_⟩
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      cases j
      · exact Or.inr hf
      · exact Or.inl he
    · rintro (rfl | rfl)
      · exact ⟨true, he.symm⟩
      · exact ⟨false, hf.symm⟩
  · refine ⟨c, a, ⟨hc, h, ha'⟩, ?_⟩
    intro u
    constructor
    · rintro ⟨j, rfl⟩
      cases j
      · exact Or.inl hf
      · exact Or.inr he
    · rintro (rfl | rfl)
      · exact ⟨false, hf.symm⟩
      · exact ⟨true, he.symm⟩

private structure QLayout (L : QList) where
  h : Bool → ℝ
  t : Bool → ℝ
  s : Bool → ℝ
  α : Bool → ℝ
  β : Bool → ℝ
  nonneg : ∀ b, 0 ≤ h b
  unit : ∀ b, h b ^ 2 + t b ^ 2 + s b ^ 2 = 1
  order : ∀ b, 0 ≤ α b ∧ α b ≤ β b ∧ β b ≤ Real.pi
  mem : ∀ u, u ∈ transversalSet L ↔
    (∃ b, u = qVec (signVal b * h b) (s b) (t b)) ∨
    (∃ b, u = qVec 0 0 (signVal b)) ∨
    (∃ b, u = qFlat b (α b) ∨ u = qFlat b (β b))

private lemma qLayoutExists (L : QList) (hL : qLimit L) :
    Nonempty (QLayout L) := by
  let P := fun b : Bool => L (fun _ => b)
  let A := fun b : Bool => L ![b, !b, b]
  let D := fun b j : Bool => L ![!b, j, b]
  let h := fun b => signVal b * P b 0
  let t := fun b => P b 2
  let s := fun b => P b 1
  have hP (b : Bool) : P b = qVec (signVal b * h b) (s b) (t b) := by
    dsimp [h, s, t]
    rw [← mul_assoc, ← sq, qSignSq, one_mul, qVecEta]
  have hA (b : Bool) : A b = qVec 0 0 (signVal b) := by
    let σ : Fin 3 → Bool := ![b, !b, b]
    have h₀ : A b 0 = 0 :=
      qSignZero b ((hL σ).2.1 0) ((hL σ).2.1 1)
    have hn : σ 0 ≠ σ 1 := by cases b <;> simp [σ]
    have ha := (hL σ).2.2.1 rfl hn
    have h₁ : A b 1 = 0 := ha.1
    have h₂ : 0 ≤ signVal b * A b 2 := ha.2
    have hu : ‖A b‖ = 1 := (hL σ).1
    have hc := qCoordSq (A b)
    rw [hu, h₀, h₁] at hc
    have hz : A b 2 = signVal b := by
      cases b <;> norm_num [signVal] at h₂ ⊢ <;> nlinarith
    calc
      A b = qVec (A b 0) (A b 1) (A b 2) := (qVecEta _).symm
      _ = _ := by rw [h₀, h₁, hz]
  have hD (b j : Bool) :
      ‖D b j‖ = 1 ∧ D b j 0 = 0 ∧ 0 ≤ signVal b * D b j 1 := by
    let σ : Fin 3 → Bool := ![!b, j, b]
    have hn : σ 0 ≠ σ 2 := by cases b <;> simp [σ]
    exact ⟨(hL σ).1, qSignZero b ((hL σ).2.1 2) ((hL σ).2.1 0),
      (hL σ).2.2.2 hn⟩
  choose α β hord hsort using fun b => qSortFlat b (D b) (hD b)
  have hpack : L = qPack P A D := by
    funext σ
    unfold qPack
    by_cases h02 : σ 0 = σ 2
    · rw [if_pos h02]
      by_cases h01 : σ 0 = σ 1
      · rw [if_pos h01]
        apply congrArg L
        funext i
        fin_cases i
        · rfl
        · exact h01.symm
        · exact h02.symm
      · rw [if_neg h01]
        have hnot : σ 1 = !(σ 0) := by
          cases ha : σ 0 <;> cases hb : σ 1 <;> simp_all
        change L σ = L ![σ 0, !(σ 0), σ 0]
        apply congrArg L
        funext i
        fin_cases i
        · rfl
        · exact hnot
        · exact h02.symm
    · rw [if_neg h02]
      have hnot : σ 0 = !(σ 2) := by
        cases ha : σ 0 <;> cases hb : σ 2 <;> simp_all
      change L σ = L ![!(σ 2), σ 1, σ 2]
      apply congrArg L
      funext i
      fin_cases i
      · exact hnot
      · rfl
      · rfl
  refine ⟨⟨h, t, s, α, β, ?_, ?_, hord, ?_⟩⟩
  · intro b
    exact (hL (fun _ => b)).2.1 0
  · intro b
    have hn : ‖P b‖ = 1 := (hL (fun _ => b)).1
    have hc := qCoordSq (P b)
    rw [hn] at hc
    dsimp [h, t, s]
    rw [mul_pow, qSignSq]
    linarith
  · intro u
    rw [hpack, qPackMem]
    exact or_congr (exists_congr fun b => by rw [hP b])
      (or_congr (exists_congr fun b => by rw [hA b])
        (exists_congr fun b => hsort b u))

private lemma qPoleLower {L : QList} (hL : qLimit L) (p : QLayout L)
    (hr : 13 / 20 ≤ centeredInradius (transversalSet L))
    (b : Bool) (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    -(2 / 5 : ℝ) ≤ x * p.t b + y * p.s b := by
  have he : (signVal b * (3 / 2)) ^ 2 + y ^ 2 + x ^ 2 = 13 / 4 := by
    rw [mul_pow, qSignSq]
    linarith
  obtain ⟨u, hu, hi⟩ := qLinearTest L (signVal b * (3 / 2)) y x
    (by rw [he]; norm_num)
  rw [he] at hi
  have hroot : (17 / 10 : ℝ) < Real.sqrt (13 / 4) := by
    have hs : Real.sqrt (13 / 4) ^ 2 = 13 / 4 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (13 / 4)]
  have hbig :
      11 / 10 < (signVal b * (3 / 2)) * u 0 + y * u 1 + x * u 2 := by
    have hm := mul_le_mul hr hroot.le (by norm_num : (0 : ℝ) ≤ 17 / 10)
      (by linarith : 0 ≤ centeredInradius (transversalSet L))
    linarith
  have hn : ‖u‖ = 1 := by
    obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact (hL σ).1
  have hc := qCoordSq u
  rw [hn] at hc
  have hplane : y * u 1 + x * u 2 ≤ 1 := by
    nlinarith only [hc, hxy, sq_nonneg (u 0),
      sq_nonneg (y - u 1), sq_nonneg (x - u 2)]
  have hsign : 0 < signVal b * u 0 := by linarith
  have hne : u 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hsign
    exact lt_irrefl _ hsign
  rcases (p.mem u).mp hu with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, hc'⟩
  · change 0 < signVal b * (signVal c * p.h c) at hsign
    have hbc : b = c := by
      by_contra hn'
      rw [← mul_assoc, qSignOpp hn'] at hsign
      linarith [p.nonneg c]
    subst c
    change 11 / 10 < signVal b * (3 / 2) * (signVal b * p.h b) +
      y * p.s b + x * p.t b at hbig
    have hh : p.h b ≤ 1 := by
      nlinarith [p.unit b, sq_nonneg (p.t b), sq_nonneg (p.s b)]
    have he' : signVal b * (3 / 2) * (signVal b * p.h b) =
        3 / 2 * p.h b := by
      calc
        _ = signVal b ^ 2 * (3 / 2 * p.h b) := by ring
        _ = _ := by rw [qSignSq, one_mul]
    rw [he'] at hbig
    linarith
  · exact (hne rfl).elim
  · rcases hc' with rfl | rfl <;> exact (hne rfl).elim

private lemma qPoleBound {L : QList} (hL : qLimit L) (p : QLayout L)
    (hr : 13 / 20 ≤ centeredInradius (transversalSet L))
    (b : Bool) (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    |x * p.t b + y * p.s b| ≤ 2 / 5 := by
  rw [abs_le]
  refine ⟨qPoleLower hL p hr b x y hxy, ?_⟩
  have h := qPoleLower hL p hr b (-x) (-y) (by simpa using hxy)
  linarith

private noncomputable def qLeft (a b : ℝ) : Fin 3 → ℝ :=
  ![0, a, b]

private noncomputable def qRight (a b : ℝ) : Fin 3 → ℝ :=
  ![a, b, Real.pi]

private noncomputable def qMiddle (a b : ℝ) (i : Fin 3) : ℝ :=
  (qLeft a b i + qRight a b i) / 2

private noncomputable def qHalf (a b : ℝ) (i : Fin 3) : ℝ :=
  (qRight a b i - qLeft a b i) / 2

private lemma qIntervalOrder {a b : ℝ}
    (ho : 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi) (i : Fin 3) :
    0 ≤ qLeft a b i ∧ qLeft a b i ≤ qRight a b i ∧
    qRight a b i ≤ Real.pi ∧
    (a ≤ qLeft a b i ∨ qRight a b i ≤ a) ∧
    (b ≤ qLeft a b i ∨ qRight a b i ≤ b) := by
  obtain ⟨ha, hab, hb⟩ := ho
  fin_cases i
  · exact ⟨le_rfl, ha, hab.trans hb, Or.inr le_rfl, Or.inr hab⟩
  · exact ⟨ha, hab, hb, Or.inl le_rfl, Or.inr le_rfl⟩
  · exact ⟨ha.trans hab, hb, le_rfl, Or.inl hab, Or.inl le_rfl⟩

private lemma qIntervalFacts {a b : ℝ}
    (ho : 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi) (i : Fin 3) :
    0 ≤ Real.sin (qHalf a b i) ∧
    0 ≤ Real.sin (qMiddle a b i) ∧
    0 ≤ Real.cos (qHalf a b i) ∧
    ∀ φ : ℝ, φ = 0 ∨ φ = a ∨ φ = b ∨ φ = Real.pi →
      Real.cos (qMiddle a b i) * Real.cos φ +
        Real.sin (qMiddle a b i) * Real.sin φ ≤ Real.cos (qHalf a b i) := by
  obtain ⟨hl, hlr, hr, hna, hnb⟩ := qIntervalOrder ho i
  obtain ⟨ha, hab, hb⟩ := ho
  let g := qHalf a b i
  let m := qMiddle a b i
  have hg : 0 ≤ g := by dsimp [g, qHalf]; linarith
  have hg' : g ≤ Real.pi / 2 := by dsimp [g, qHalf]; linarith
  have hm : 0 ≤ m := by dsimp [m, qMiddle]; linarith
  have hm' : m ≤ Real.pi := by dsimp [m, qMiddle]; linarith
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hg (by linarith [Real.pi_pos]),
    Real.sin_nonneg_of_nonneg_of_le_pi hm hm',
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hg'⟩, ?_⟩
  intro φ hφ
  have hloc : (0 ≤ φ ∧ φ ≤ Real.pi) ∧
      (φ ≤ qLeft a b i ∨ qRight a b i ≤ φ) := by
    rcases hφ with rfl | rfl | rfl | rfl
    · exact ⟨⟨le_rfl, Real.pi_pos.le⟩, Or.inl hl⟩
    · exact ⟨⟨ha, hab.trans hb⟩, hna⟩
    · exact ⟨⟨ha.trans hab, hb⟩, hnb⟩
    · exact ⟨⟨Real.pi_pos.le, le_rfl⟩, Or.inr hr⟩
  have hdist : g ≤ |m - φ| := by
    rcases hloc.2 with h | h
    · apply le_trans _ (le_abs_self _)
      dsimp [g, m, qHalf, qMiddle]
      linarith
    · apply le_trans _ (neg_le_abs _)
      dsimp [g, m, qHalf, qMiddle]
      linarith
  have hdist' : |m - φ| ≤ Real.pi := by
    rw [abs_le]
    constructor <;> linarith [hloc.1.1, hloc.1.2]
  change Real.cos m * Real.cos φ + Real.sin m * Real.sin φ ≤ Real.cos g
  rw [← Real.cos_sub, ← Real.cos_abs (m - φ)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi hg hdist' hdist

private lemma qChord (a b : ℝ) (i : Fin 3) :
    2 * Real.sin (qHalf a b i) * Real.cos (qMiddle a b i) =
      Real.sin (qRight a b i) - Real.sin (qLeft a b i) ∧
    2 * Real.sin (qHalf a b i) * Real.sin (qMiddle a b i) =
      Real.cos (qLeft a b i) - Real.cos (qRight a b i) ∧
    2 * Real.sin (qHalf a b i) ^ 2 =
      1 - Real.cos (qRight a b i - qLeft a b i) := by
  let m := qMiddle a b i
  let g := qHalf a b i
  have hplus : m + g = qRight a b i := by
    dsimp [m, g, qMiddle, qHalf]
    ring
  have hminus : m - g = qLeft a b i := by
    dsimp [m, g, qMiddle, qHalf]
    ring
  have hdouble : g + g = qRight a b i - qLeft a b i := by
    dsimp [g, qHalf]
    ring
  have hs₁ := Real.sin_add m g
  have hs₂ := Real.sin_sub m g
  have hc₁ := Real.cos_add m g
  have hc₂ := Real.cos_sub m g
  have hc₃ := Real.cos_add g g
  rw [hplus] at hs₁ hc₁
  rw [hminus] at hs₂ hc₂
  rw [hdouble] at hc₃
  change 2 * Real.sin g * Real.cos m = _ ∧
    2 * Real.sin g * Real.sin m = _ ∧ 2 * Real.sin g ^ 2 = _
  exact ⟨by linarith, by linarith, by linarith [Real.sin_sq_add_cos_sq g]⟩

private lemma qChordSum (a b : ℝ) :
    (∑ i, Real.sin (qHalf a b i) * Real.cos (qMiddle a b i)) = 0 ∧
    (∑ i, Real.sin (qHalf a b i) * Real.sin (qMiddle a b i)) = 1 ∧
    3 / 4 ≤ ∑ i, Real.sin (qHalf a b i) ^ 2 := by
  obtain ⟨hx₀, hy₀, hz₀⟩ := qChord a b 0
  obtain ⟨hx₁, hy₁, hz₁⟩ := qChord a b 1
  obtain ⟨hx₂, hy₂, hz₂⟩ := qChord a b 2
  norm_num [qLeft, qRight, Real.cos_sub] at hx₀ hy₀ hz₀ hx₁ hy₁ hz₁ hx₂ hy₂ hz₂
  simp only [Fin.sum_univ_three]
  refine ⟨by linarith, by linarith, ?_⟩
  nlinarith only [hz₀, hz₁, hz₂, Real.sin_sq_add_cos_sq a,
    Real.sin_sq_add_cos_sq b,
    sq_nonneg (1 - Real.cos a + Real.cos b),
    sq_nonneg (Real.sin b - Real.sin a)]

private lemma qMiddleEnds (a b : ℝ) (j : Bool) :
    Real.cos (qMiddle a b (qEndIndex j)) =
      signVal j * Real.cos (qHalf a b (qEndIndex j)) := by
  cases j
  · have he : qMiddle a b 2 = Real.pi - qHalf a b 2 := by
      norm_num [qMiddle, qHalf, qLeft, qRight]
      <;> ring
    change Real.cos (qMiddle a b 2) = -1 * Real.cos (qHalf a b 2)
    rw [he, Real.cos_pi_sub, neg_one_mul]
  · have he : qMiddle a b 0 = qHalf a b 0 := by
      simp [qMiddle, qHalf, qLeft, qRight]
    change Real.cos (qMiddle a b 0) = 1 * Real.cos (qHalf a b 0)
    rw [he, one_mul]

private lemma qEndpointRecover (a b : ℝ) (j : Bool) :
    2 * Real.cos (qHalf a b (qEndIndex j)) *
        Real.sin (qHalf a b (qEndIndex j)) = Real.sin (if j then a else b) ∧
    signVal j * (2 * Real.cos (qHalf a b (qEndIndex j)) ^ 2 - 1) =
      Real.cos (if j then a else b) := by
  obtain ⟨hx, _, hz⟩ := qChord a b (qEndIndex j)
  rw [qMiddleEnds] at hx
  cases j
  · norm_num [qEndIndex, signVal, qLeft, qRight, Real.cos_sub] at hx hz ⊢
    constructor <;> linarith [Real.sin_sq_add_cos_sq (qHalf a b 2)]
  · norm_num [qEndIndex, signVal, qLeft, qRight, Real.cos_sub] at hx hz ⊢
    constructor <;> linarith [Real.sin_sq_add_cos_sq (qHalf a b 0)]

private lemma qArcSupportTest {L : QList} (hL : qLimit L) (p : QLayout L)
    (hr : 13 / 20 ≤ centeredInradius (transversalSet L))
    (b k : Bool) (i : Fin 3) :
    let m := qMiddle (p.α b) (p.β b) i
    let g := qHalf (p.α b) (p.β b) i
    let P := Real.cos m * p.t k + Real.sin m * (signVal b * p.s k)
    |P| ≤ 2 / 5 ∧ ∀ w : ℝ, 0 ≤ w →
      centeredInradius (transversalSet L) * Real.sqrt (1 + w ^ 2) ≤
        max (Real.cos g) (max (P + w * p.h k) (2 / 5)) := by
  let m := qMiddle (p.α b) (p.β b) i
  let g := qHalf (p.α b) (p.β b) i
  let x := Real.cos m
  let y := Real.sin m
  let P := fun c => x * p.t c + y * (signVal b * p.s c)
  have hxy : x ^ 2 + (signVal b * y) ^ 2 = 1 := by
    rw [mul_pow, qSignSq]
    dsimp [x, y]
    linarith [Real.sin_sq_add_cos_sq m]
  have hp (c : Bool) : |P c| ≤ 2 / 5 := by
    have he : P c = x * p.t c + (signVal b * y) * p.s c := by
      dsimp [P]
      ring
    rw [he]
    exact qPoleBound hL p hr c x (signVal b * y) hxy
  obtain ⟨_, hy, hg, hgeom⟩ := qIntervalFacts (p.order b) i
  change 0 ≤ y at hy
  change 0 ≤ Real.cos g at hg
  change ∀ φ : ℝ, φ = 0 ∨ φ = p.α b ∨ φ = p.β b ∨ φ = Real.pi →
    x * Real.cos φ + y * Real.sin φ ≤ Real.cos g at hgeom
  have hanchor (c : Bool) : x * signVal c ≤ Real.cos g := by
    cases c
    · simpa [signVal] using hgeom Real.pi (Or.inr (Or.inr (Or.inr rfl)))
    · simpa [signVal] using hgeom 0 (Or.inl rfl)
  have hflat (c : Bool) (φ : ℝ) (hφ : φ = p.α c ∨ φ = p.β c) :
      signVal b * y * (signVal c * Real.sin φ) + x * Real.cos φ ≤ Real.cos g := by
    have hφ' : 0 ≤ φ ∧ φ ≤ Real.pi := by
      obtain ⟨ha, hab, hb⟩ := p.order c
      rcases hφ with rfl | rfl
      · exact ⟨ha, hab.trans hb⟩
      · exact ⟨ha.trans hab, hb⟩
    have hs : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hφ'.1 hφ'.2
    have he : signVal b * y * (signVal c * Real.sin φ) =
        (signVal b * signVal c) * (y * Real.sin φ) := by ring
    rw [he]
    by_cases hbc : b = c
    · subst c
      rw [← sq, qSignSq, one_mul]
      have hh := hgeom φ (by
        rcases hφ with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h)))
      linarith
    · rw [qSignOpp hbc]
      have hx₁ : x ≤ Real.cos g := by simpa [signVal] using hanchor true
      have hx₂ : -x ≤ Real.cos g := by simpa [signVal] using hanchor false
      have hxc : x * Real.cos φ ≤ Real.cos g := by
        have hxabs : |x| ≤ Real.cos g := abs_le.mpr ⟨by linarith, hx₁⟩
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hxabs
      linarith [mul_nonneg hy hs]
  change |P k| ≤ 2 / 5 ∧ ∀ w : ℝ, 0 ≤ w →
    centeredInradius (transversalSet L) * Real.sqrt (1 + w ^ 2) ≤
      max (Real.cos g) (max (P k + w * p.h k) (2 / 5))
  refine ⟨hp k, ?_⟩
  intro w hw
  have he : (signVal k * w) ^ 2 + (signVal b * y) ^ 2 + x ^ 2 =
      1 + w ^ 2 := by
    rw [mul_pow (signVal k), qSignSq]
    linarith
  obtain ⟨u, hu, hi⟩ := qLinearTest L (signVal k * w) (signVal b * y) x
    (by rw [he]; positivity)
  rw [he] at hi
  apply hi.trans
  rcases (p.mem u).mp hu with ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨c, hc⟩
  · change signVal k * w * (signVal c * p.h c) +
      signVal b * y * p.s c + x * p.t c ≤ _
    have he' : signVal k * w * (signVal c * p.h c) +
        signVal b * y * p.s c + x * p.t c =
        P c + (signVal k * signVal c) * (w * p.h c) := by
      dsimp [P]
      ring
    rw [he']
    apply le_max_of_le_right
    by_cases hkc : k = c
    · subst c
      rw [← sq, qSignSq, one_mul]
      exact le_max_left _ _
    · rw [qSignOpp hkc]
      apply le_max_of_le_right
      linarith [(abs_le.mp (hp c)).2, mul_nonneg hw (p.nonneg c)]
  · apply le_max_of_le_left
    change signVal k * w * 0 + signVal b * y * 0 + x * signVal c ≤ _
    simpa using hanchor c
  · apply le_max_of_le_left
    rcases hc with rfl | rfl
    · change signVal k * w * 0 + signVal b * y *
        (signVal c * Real.sin (p.α c)) + x * Real.cos (p.α c) ≤ _
      simpa using hflat c (p.α c) (Or.inl rfl)
    · change signVal k * w * 0 + signVal b * y *
        (signVal c * Real.sin (p.β c)) + x * Real.cos (p.β c) ≤ _
      simpa using hflat c (p.β c) (Or.inr rfl)

private lemma qMakeArc {L : QList} (hL : qLimit L) (p : QLayout L)
    (hr : 13 / 20 ≤ centeredInradius (transversalSet L)) (b : Bool) :
    ∃ a : QArc,
      (∀ k, qSupports a (centeredInradius (transversalSet L))
        (p.h k) (p.t k) (signVal b * p.s k)) ∧
      ∀ j, qVec 0 (qArcY a b j) (qArcZ a j) =
        qFlat b (if j then p.α b else p.β b) := by
  let α := p.α b
  let β := p.β b
  let g := qHalf α β
  let m := qMiddle α β
  have hH (i : Fin 3) : 3 / 5 ≤ Real.cos (g i) := by
    obtain ⟨hp, ht⟩ := qArcSupportTest hL p hr b true i
    have h := ht 0 le_rfl
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_one, mul_one,
      zero_mul] at h
    by_contra! hbad
    have hlt : max (Real.cos (g i))
        (max (Real.cos (m i) * p.t true +
          Real.sin (m i) * (signVal b * p.s true)) (2 / 5)) < 13 / 20 := by
      apply max_lt
      · linarith
      · exact max_lt (by linarith [(abs_le.mp hp).2]) (by norm_num)
    exact (not_lt_of_ge (hr.trans h)) hlt
  obtain ⟨hx, hy, he⟩ := qChordSum α β
  let a : QArc :=
    { l := fun i => Real.sin (g i)
      H := fun i => Real.cos (g i)
      x := fun i => Real.cos (m i)
      y := fun i => Real.sin (m i)
      l0 := fun i => (qIntervalFacts (p.order b) i).1
      l1 := fun i => Real.sin_le_one _
      H0 := hH
      H1 := fun i => Real.cos_le_one _
      circle := fun i => by
        linarith [Real.sin_sq_add_cos_sq (g i)]
      yBound := fun i => Real.abs_sin_le_one _
      ends := qMiddleEnds α β
      closeX := hx
      closeY := hy
      energy := he }
  refine ⟨a, fun k i => qArcSupportTest hL p hr b k i, ?_⟩
  intro j
  obtain ⟨hy', hz'⟩ := qEndpointRecover α β j
  change qVec 0 (signVal b *
    (2 * Real.cos (qHalf α β (qEndIndex j)) * Real.sin (qHalf α β (qEndIndex j))))
    (signVal j * (2 * Real.cos (qHalf α β (qEndIndex j)) ^ 2 - 1)) =
    qFlat b (if j then α else β)
  rw [hy', hz']
  rfl

private lemma qArcExtraction (L : QList) (hL : qLimit L)
    (hnear : R_const - centeredInradius (transversalSet L) ≤ 1 / 10000) :
    ∃ (a : Bool → QArc) (h t s : Bool → ℝ),
      transversalSet L = transversalSet (qAssembly a h t s) ∧
      ∀ b, qFits a (centeredInradius (transversalSet L)) (h b) (t b) (s b) := by
  obtain ⟨p⟩ := qLayoutExists L hL
  have hr : 13 / 20 ≤ centeredInradius (transversalSet L) := by
    have hR : R_const ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
    have hR' : 651 / 1000 ≤ R_const := by nlinarith [qRBounds.1]
    linarith
  choose a hs he using qMakeArc hL p hr
  refine ⟨a, p.h, p.t, p.s, ?_, ?_⟩
  · ext u
    rw [p.mem u]
    unfold qAssembly
    rw [qPackMem]
    apply or_congr Iff.rfl
    apply or_congr Iff.rfl
    apply exists_congr
    intro b
    constructor
    · rintro (rfl | rfl)
      · exact ⟨true, (he b true).symm⟩
      · exact ⟨false, (he b false).symm⟩
    · rintro ⟨j, rfl⟩
      cases j
      · exact Or.inr (he b false)
      · exact Or.inl (he b true)
  · intro b
    refine ⟨p.nonneg b, ?_, p.unit b, fun c => hs c b⟩
    nlinarith [p.unit b, sq_nonneg (p.t b), sq_nonneg (p.s b)]

private lemma qVandermondeStability :
    ∃ (A : ℝ) (B W : QList), 1 ≤ A ∧
      ∀ L : QList, qLimit L →
        ∃ (Y : QList) (d t : ℝ),
          transversalSet L = transversalSet Y ∧
          centeredInradius (transversalSet Y) = R_const - d ∧
          0 ≤ d ∧ d ≤ 4 ∧ qTube A B W Y d t := by
  let A := 100000 * (1 + ‖qBase‖)
  have hA : 100000 ≤ A := by
    dsimp [A]
    linarith [norm_nonneg qBase]
  refine ⟨A, qBase, qVelocity, by linarith, ?_⟩
  intro L hL
  let r := centeredInradius (transversalSet L)
  let d := R_const - r
  have hr : -1 ≤ r := by
    apply (qRadiusBounds (qListNonempty L) ?_).1
    intro u hu
    obtain ⟨σ, rfl⟩ := qMem.mp hu
    exact (hL σ).1
  have hd₄ : d ≤ 4 := by
    dsimp [d]
    linarith [qRBounds.2]
  by_cases hnear : d ≤ 1 / 10000
  · obtain ⟨a, h, t, s, hset, hf⟩ := qArcExtraction L hL hnear
    obtain ⟨hd, ht, hclose⟩ := qAssemblyClose hf hnear
    refine ⟨qAssembly a h t s, d, t true, hset, ?_, hd, hd₄, ?_, ?_⟩
    · rw [← hset]
      change r = R_const - (R_const - r)
      ring
    · exact ht.trans (mul_le_mul_of_nonneg_right
        (by nlinarith : (140 : ℝ) ≤ A ^ 2) hd)
    · exact hclose.trans (mul_le_mul_of_nonneg_right
        (by linarith : (9000 : ℝ) ≤ A) hd)
  · have hd : 0 ≤ d := by linarith
    refine ⟨L, d, 0, rfl, ?_, hd, hd₄, ?_, ?_⟩
    · change r = R_const - (R_const - r)
      ring
    · simp only [zero_pow (by decide : 2 ≠ 0)]
      positivity
    · rw [zero_smul, add_zero]
      have hnorm : ‖L‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
        intro σ
        exact (hL σ).1.le
      apply (norm_sub_le L qBase).trans
      have hm := mul_le_mul_of_nonneg_left
        (show 1 / 10000 ≤ d by linarith) (show 0 ≤ A by linarith)
      dsimp [A] at hm ⊢
      linarith [norm_nonneg qBase]

private noncomputable def qScale (q : ℕ) : ℝ :=
  1 / (q : ℝ) ^ 2

private lemma qScalePos {q : ℕ} (hq : 0 < q) : 0 < qScale q := by
  unfold qScale
  positivity

private lemma qScaleDouble (q : ℕ) : qScale (2 * q) * 4 = qScale q := by
  unfold qScale
  push_cast
  ring

private lemma qFiniteNet (R : ℝ) :
    ∃ s : Finset QList, ∀ X : QList, ‖X‖ ≤ R → ∃ z ∈ s, ‖X - z‖ < 1 / 2 := by
  have hc : Metric.closedBall (0 : QList) R ⊆
      ⋃ z : QList, Metric.ball z (1 / 2) := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, by simp [Metric.mem_ball]⟩
  obtain ⟨s, hs⟩ := (isCompact_closedBall (0 : QList) R).elim_finite_subcover
    (fun z : QList => Metric.ball z (1 / 2)) (fun _ => Metric.isOpen_ball) hc
  refine ⟨s, ?_⟩
  intro X hX
  have hm := hs (show X ∈ Metric.closedBall (0 : QList) R from by
    simpa [Metric.mem_closedBall] using hX)
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hm
  obtain ⟨hzs, hball⟩ := Set.mem_iUnion.mp hz
  refine ⟨z, hzs, ?_⟩
  simpa only [Metric.mem_ball, dist_eq_norm] using hball

private lemma qScaledTube {A : ℝ} (hA : 1 ≤ A)
    {B W Y : QList} {d t : ℝ} (ht : qTube A B W Y d t)
    {q : ℕ} (hq : 0 < q) (hd : d ≤ 4 * qScale q) :
    |(q : ℝ) ^ 2 * t| ≤ 2 * A * q ∧
    ‖(q : ℝ) ^ 2 • (Y - (B + t • W))‖ ≤ 4 * A := by
  have ha : 0 ≤ A := by linarith
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hd' : d * (q : ℝ) ^ 2 ≤ 4 := by
    unfold qScale at hd
    have h : d ≤ 4 / (q : ℝ) ^ 2 := by
      rw [div_eq_mul_inv]
      simpa [one_div] using hd
    exact (le_div_iff₀ (by positivity)).mp h
  constructor
  · have hsq : ((q : ℝ) ^ 2 * t) ^ 2 ≤ (2 * A * q) ^ 2 := by
      calc
        ((q : ℝ) ^ 2 * t) ^ 2 = (q : ℝ) ^ 4 * t ^ 2 := by ring
        _ ≤ (q : ℝ) ^ 4 * (A ^ 2 * d) :=
          mul_le_mul_of_nonneg_left ht.1 (by positivity)
        _ = (A ^ 2 * (q : ℝ) ^ 2) * (d * (q : ℝ) ^ 2) := by ring
        _ ≤ (A ^ 2 * (q : ℝ) ^ 2) * 4 :=
          mul_le_mul_of_nonneg_left hd' (by positivity)
        _ = (2 * A * q) ^ 2 := by ring
    have hp : 0 ≤ 2 * A * (q : ℝ) := by positivity
    nlinarith [sq_abs ((q : ℝ) ^ 2 * t), abs_nonneg ((q : ℝ) ^ 2 * t)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc
      (q : ℝ) ^ 2 * ‖Y - (B + t • W)‖ ≤ (q : ℝ) ^ 2 * (A * d) :=
        mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)
      _ = A * (d * (q : ℝ) ^ 2) := by ring
      _ ≤ A * 4 := mul_le_mul_of_nonneg_left hd' ha
      _ = 4 * A := mul_comm _ _

private lemma qMesh (A : ℝ) (hA : 1 ≤ A) (B W : QList) :
    ∃ K : ℕ, 0 < K ∧ ∀ q : ℕ, 0 < q →
      ∃ s : Finset QList, s.card ≤ K * q ∧
        ∀ (Y : QList) (d t : ℝ), qTube A B W Y d t → d ≤ 4 * qScale q →
          ∃ z ∈ s, 2 * ‖Y - z‖ ≤ qScale q := by
  have ha : 0 ≤ A := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * A)
  obtain ⟨P, hP⟩ := qFiniteNet (4 * A + ‖W‖)
  refine ⟨m * P.card + 1, by omega, ?_⟩
  intro q hq
  let a := (q : ℝ) ^ 2
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hapos : 0 < a := by dsimp [a]; positivity
  let F := fun p : ℕ × QList =>
    B + a⁻¹ • (((p.1 : ℝ) - 2 * A * q) • W + p.2)
  let S := (Finset.range (m * q) ×ˢ P).image F
  refine ⟨S, ?_, ?_⟩
  · calc
      S.card ≤ (Finset.range (m * q) ×ˢ P).card := Finset.card_image_le
      _ = m * q * P.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (m * P.card + 1) * q := by
        rw [show m * q * P.card = m * P.card * q by ring]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · intro Y d t ht hd
    obtain ⟨hpar, hres⟩ := qScaledTube hA ht hq hd
    change |a * t| ≤ 2 * A * q at hpar
    change ‖a • (Y - (B + t • W))‖ ≤ 4 * A at hres
    let b := a * t + 2 * A * q
    have hb : 0 ≤ b := by
      dsimp [b]
      linarith [(abs_le.mp hpar).1]
    have hb' : b < (m : ℝ) * q := by
      dsimp [b]
      have := mul_lt_mul_of_pos_right hm hq'
      linarith [(abs_le.mp hpar).2]
    let i := Nat.floor b
    have hi : (i : ℝ) ≤ b := Nat.floor_le hb
    have hi' : b < (i : ℝ) + 1 := Nat.lt_floor_add_one b
    have him : i < m * q := by
      have h : (i : ℝ) < (m : ℝ) * q := hi.trans_lt hb'
      exact_mod_cast h
    let X := a • (Y - (B + t • W)) + (b - (i : ℝ)) • W
    have hX : ‖X‖ ≤ 4 * A + ‖W‖ := by
      dsimp [X]
      apply (norm_add_le _ _).trans
      apply add_le_add hres
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hi)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    obtain ⟨z, hz, hz'⟩ := hP X hX
    refine ⟨F (i, z), Finset.mem_image.mpr
      ⟨(i, z), Finset.mem_product.mpr ⟨Finset.mem_range.mpr him, hz⟩, rfl⟩, ?_⟩
    have he : a • (Y - F (i, z)) = X - z := by
      dsimp [F, X, b]
      rw [smul_sub, smul_add, smul_inv_smul₀ hapos.ne']
      module
    rw [← he, norm_smul, Real.norm_eq_abs, abs_of_pos hapos] at hz'
    change 2 * ‖Y - F (i, z)‖ ≤ 1 / a
    apply (le_div_iff₀ hapos).mpr
    linarith

private lemma qCover (A : ℝ) (hA : 1 ≤ A) (B W : QList) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ,
      ∃ s : Finset QList, s.card ≤ K * 2 ^ n ∧
        ∀ (Y : QList) (d t : ℝ), qTube A B W Y d t → d ≤ 4 →
          ∃ z ∈ s, 2 * ‖Y - z‖ ≤ max d (qScale (2 ^ n)) := by
  obtain ⟨k, hk, hmesh⟩ := qMesh A hA B W
  refine ⟨2 * k, by omega, ?_⟩
  intro n
  induction n with
  | zero =>
    obtain ⟨s, hs, h⟩ := hmesh 1 (by decide)
    refine ⟨s, by simpa using hs.trans (show k * 1 ≤ 2 * k * 1 by omega), ?_⟩
    intro Y d t ht hd
    obtain ⟨z, hz, hz'⟩ := h Y d t ht (by simpa [qScale] using hd)
    exact ⟨z, hz, hz'.trans (le_max_right _ _)⟩
  | succ n ih =>
    obtain ⟨s, hs, hold⟩ := ih
    obtain ⟨p, hp, hnew⟩ := hmesh (2 ^ (n + 1)) (by positivity)
    refine ⟨s ∪ p, ?_, ?_⟩
    · calc
        (s ∪ p).card ≤ s.card + p.card := Finset.card_union_le _ _
        _ ≤ 2 * k * 2 ^ n + k * 2 ^ (n + 1) := Nat.add_le_add hs hp
        _ = 2 * k * 2 ^ (n + 1) := by ring
    · intro Y d t ht hd
      by_cases h : d ≤ 4 * qScale (2 ^ (n + 1))
      · obtain ⟨z, hz, hz'⟩ := hnew Y d t ht h
        exact ⟨z, Finset.mem_union_right _ hz, hz'.trans (le_max_right _ _)⟩
      · obtain ⟨z, hz, hz'⟩ := hold Y d t ht hd
        have he : qScale (2 ^ n) = 4 * qScale (2 ^ (n + 1)) := by
          rw [pow_succ', mul_comm (4 : ℝ)]
          exact (qScaleDouble (2 ^ n)).symm
        have hle : qScale (2 ^ n) ≤ d := by rw [he]; exact (not_le.mp h).le
        rw [max_eq_left hle] at hz'
        exact ⟨z, Finset.mem_union_left _ hz, hz'.trans (le_max_left _ _)⟩

private lemma qColorBound {V : Type} (G : SimpleGraph V)
    {α : Type} [Fintype α] (c : V → α)
    (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    finChromaticNumber G ≤ Fintype.card α := by
  have hcol : G.Colorable (Fintype.card α) := by
    refine ⟨⟨fun x => Fintype.equivFin α (c x), ?_⟩⟩
    intro x y hxy
    exact (Fintype.equivFin α).injective.ne (hc x y hxy)
  exact Nat.sInf_le (show Fintype.card α ∈ {q : ℕ | G.Colorable q} from hcol)

private lemma qChromaticPos {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) : 0 < finChromaticNumber G := by
  have hcol : G.Colorable (Fintype.card V) := by
    refine ⟨⟨Fintype.equivFin V, ?_⟩⟩
    intro x y hxy
    exact (Fintype.equivFin V).injective.ne hxy.ne
  have hn : {q : ℕ | G.Colorable q}.Nonempty := ⟨_, hcol⟩
  have hmin : G.Colorable (finChromaticNumber G) := Nat.sInf_mem hn
  obtain ⟨c⟩ := hmin
  obtain ⟨x, _, _⟩ := hG
  exact Nat.zero_lt_of_lt (c x).isLt

private lemma qSameColor {V : Type} (G : SimpleGraph V) (s : Finset QList)
    (hχ : s.card < finChromaticNumber G) (c : V → QList)
    (hc : ∀ x, c x ∈ s) :
    ∃ x y, G.Adj x y ∧ c x = c y := by
  by_contra! h
  let c' := fun x => (⟨c x, hc x⟩ : ↥s)
  have bound := qColorBound G c' (fun x y hxy hEq =>
    h x y hxy (congrArg Subtype.val hEq))
  rw [Fintype.card_coe] at bound
  omega

private lemma qCloseRadius {X Y : QList} {d e δ : ℝ}
    (hx : centeredInradius (transversalSet X) = R_const - d)
    (hy : centeredInradius (transversalSet Y) = R_const - e)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hδ : 0 ≤ δ)
    {z : QList} (hX : 2 * ‖X - z‖ ≤ max d δ)
    (hY : 2 * ‖Y - z‖ ≤ max e δ) :
    centeredInradius (transversalSet X ∪ transversalSet Y) ≤ R_const + δ := by
  have hdist : ‖X - Y‖ ≤ ‖X - z‖ + ‖Y - z‖ := by
    have h := dist_triangle X z Y
    rw [dist_comm z Y, dist_eq_norm, dist_eq_norm, dist_eq_norm] at h
    exact h
  have h₁ := qPairRadius X Y
  have h₂ := qPairRadius Y X
  rw [Finset.union_comm, norm_sub_rev Y X, hy] at h₂
  rw [hx] at h₁
  have hxd : max d δ ≤ d + δ := max_le (by linarith) (by linarith)
  have hyd : max e δ ≤ e + δ := max_le (by linarith) (by linarith)
  linarith

private lemma qUpperDyadic :
    ∃ K : ℕ, 0 < K ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      HasEdge G → ∀ n : ℕ, K * 2 ^ n < finChromaticNumber G →
        gammaGraph G ≤ R_const + 2 * qScale (2 ^ n) ∧
        gammaGraphVandermonde G ≤ R_const + 2 * qScale (2 ^ n) := by
  obtain ⟨A, B, W, hA, hstable⟩ := qVandermondeStability
  obtain ⟨K, hK, hcover⟩ := qCover A hA B W
  refine ⟨K, hK, ?_⟩
  intro V inst G hG n hχ
  let δ := qScale (2 ^ n)
  have hδ : 0 < δ := qScalePos (by positivity)
  obtain ⟨ε, hε, happ⟩ := qApproxLimit hδ
  have hb : 0 ≤ R_const + 2 * δ := by linarith [qRBounds.1]
  apply qUpperAssignment G hG (qVandermonde ε)
    (qVandermondeIndependent hε) (qVandermondeBasis hε) hb
  intro M hM
  choose L hL hML using fun x => happ (M x) (hM x)
  choose Y d t hdata using fun x => hstable (L x) (hL x)
  obtain ⟨s, hs, hnet⟩ := hcover n
  have hpoint (x : V) :
      ∃ z ∈ s, 2 * ‖Y x - z‖ ≤ max (d x) δ :=
    hnet (Y x) (d x) (t x) (hdata x).2.2.2.2 (hdata x).2.2.2.1
  choose c hc hclose using hpoint
  obtain ⟨x, y, hxy, hEq⟩ := qSameColor G s (hs.trans_lt hχ) c hc
  have hy := hclose y
  rw [← hEq] at hy
  have hpair := qCloseRadius (hdata x).2.1 (hdata y).2.1
    (hdata x).2.2.1 (hdata y).2.2.1 hδ.le (hclose x) hy
  have htransfer :
      centeredInradius (transversalSet (M x) ∪ transversalSet (M y)) ≤
      centeredInradius (transversalSet (L x) ∪ transversalSet (L y)) + δ := by
    apply qUnionTransfer
    · intro σ
      exact (norm_le_pi_norm (M x - L x) σ).trans (hML x)
    · intro σ
      exact (norm_le_pi_norm (M y - L y) σ).trans (hML y)
  rw [(hdata x).1, (hdata y).1] at htransfer
  apply (qEdgeLe G (fun v => transversalSet (M v)) hxy).trans
  linarith

private lemma qTrivialUpper {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : HasEdge G) :
    gammaGraph G ≤ 1 ∧ gammaGraphVandermonde G ≤ 1 := by
  apply qUpperAssignment G hG (qVandermonde 1)
    (qVandermondeIndependent (by norm_num))
    (qVandermondeBasis (by norm_num)) (by norm_num)
  intro L hL
  exact (qScoreBounds G hG (fun _ => qVandermonde 1)
    (show minEdgeInradius G (fun x => transversalSet (L x)) ∈
      qScores G (fun _ => qVandermonde 1) from ⟨L, hL, rfl⟩)).2

private lemma qDyadicConversion {K χ : ℕ} (hK : 0 < K) (hχ : 0 < χ)
    {g : ℝ} (hg : g ≤ 1)
    (hb : ∀ n : ℕ, K * 2 ^ n < χ → g ≤ R_const + 2 * qScale (2 ^ n)) :
    g ≤ R_const + 8 * (K : ℝ) ^ 2 / (χ : ℝ) ^ 2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hc : 0 < (χ : ℝ) := by exact_mod_cast hχ
  have step : ∀ n : ℕ, χ ≤ K * 2 ^ n →
      g ≤ R_const + 8 * (K : ℝ) ^ 2 / (χ : ℝ) ^ 2 := by
    intro n
    induction n with
    | zero =>
      intro h
      simp only [pow_zero, mul_one] at h
      have h' : (χ : ℝ) ≤ K := by exact_mod_cast h
      have hdiv : 1 ≤ 8 * (K : ℝ) ^ 2 / (χ : ℝ) ^ 2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (K : ℝ)]
      linarith [qRBounds.1]
    | succ n ih =>
      intro h
      by_cases hle : χ ≤ K * 2 ^ n
      · exact ih hle
      · have hg' := hb n (lt_of_not_ge hle)
        apply hg'.trans
        apply add_le_add_right
        have h' : (χ : ℝ) ≤ 2 * (K : ℝ) * (↑(2 ^ n : ℕ) : ℝ) := by
          have hnat : χ ≤ 2 * K * 2 ^ n := by
            rw [show 2 * K * 2 ^ n = K * 2 ^ (n + 1) by ring]
            exact h
          exact_mod_cast hnat
        have hp : 0 < (↑(2 ^ n : ℕ) : ℝ) := by positivity
        unfold qScale
        rw [← mul_div_assoc, mul_one]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        have hs := pow_le_pow_left₀ hc.le h' 2
        nlinarith
  have hexp (k : ℕ) : k ≤ 2 ^ k := by
    induction k with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      have hp : 0 < (2 : ℕ) ^ n := by positivity
      omega
  exact step χ ((hexp χ).trans (Nat.le_mul_of_pos_left _ hK))

/-- **Theorem 10.3 (`thm:quadratic`):** Quadratic law for cliques and degenerate graphs. -/
theorem thm_quadratic_proof :
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      HasEdge G → IsDegenerate G d →
      (∀ f : V → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), (∀ x, LinearIndependent ℝ (f x)) →
        HasStrictEdgeInradiusGain G f (R_const + (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2)) ∧
      R_const + (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2 ≤ gammaGraph G) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
      gammaGraph G ≤ R_const + C / (finChromaticNumber G : ℝ) ^ 2 ∧
      gammaGraphVandermonde G ≤ R_const + C / (finChromaticNumber G : ℝ) ^ 2) := by
  constructor
  · intro V inst G d hG hd
    have h := qStrictGain G d hG hd
    exact ⟨h, qGammaLower G hG h⟩
  · obtain ⟨K, hK, hb⟩ := qUpperDyadic
    refine ⟨8 * (K : ℝ) ^ 2, by positivity, ?_⟩
    intro V inst G hG
    have hχ := qChromaticPos G hG
    obtain ⟨h₁, h₂⟩ := qTrivialUpper G hG
    exact ⟨qDyadicConversion hK hχ h₁ (fun n hn => (hb G hG n hn).1),
      qDyadicConversion hK hχ h₂ (fun n hn => (hb G hG n hn).2)⟩

end HadwigerChromatic.ThreeDim
