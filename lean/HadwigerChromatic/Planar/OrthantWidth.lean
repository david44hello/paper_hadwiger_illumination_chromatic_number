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
# Theorem 3.2 (`thm:orthant-width`): Positive-width orthant transversals and exact clique law

Proves Section 6 (`sec:orthant`) of the paper (version 1).
-/

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.Planar

private abbrev OWForms := Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)
private abbrev OWRays := (Fin 2 → Bool) → Euc 2

private def OWPaired (f : OWForms) (T : OWRays) : Prop :=
  IsOrthantTransversal f T ∧ IsAntipodalList T

private noncomputable def owCost {V : Type} (G : SimpleGraph V)
    (P : OWForms → OWRays → Prop) (f : V → OWForms) : ℝ :=
  sInf {m : ℝ | ∃ L : V → OWRays, (∀ u, P (f u) (L u)) ∧
    m = maxEdgeGap G (fun u => transversalSet (L u))}

private noncomputable def owWorst {V : Type} (φ : ℝ) (G : SimpleGraph V)
    (P : OWForms → OWRays → Prop) : ℝ :=
  sSup {t : ℝ | ∃ f : V → OWForms, (∀ u, HasOrthantWidth (f u) φ) ∧
    t = owCost G P f}

private lemma ow_gap_nonneg (L : Finset (Euc 2)) :
    0 ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply le_csSup
  · exact ⟨360, fun _ h => h.2.1⟩
  · refine ⟨le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨t, ⟨ht, ht'⟩, _⟩
    linarith

private lemma ow_gap_le (L : Finset (Euc 2)) :
    circularGapDeg L ≤ 360 := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨t, ⟨ht, ht'⟩, _⟩
    linarith
  · exact fun _ h => h.2.1

private lemma ow_edge_nonneg {V : Type} (G : SimpleGraph V)
    (L : V → Finset (Euc 2)) : 0 ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  by_cases h : HasEdge G
  · obtain ⟨u, v, huv⟩ := h
    apply le_trans (ow_gap_nonneg (L u ∪ L v))
    apply le_csSup
    · refine ⟨360, ?_⟩
      rintro _ ⟨a, b, _, rfl⟩
      exact ow_gap_le _
    · exact ⟨u, v, huv, rfl⟩
  · have he : {g : ℝ | ∃ u v : V, G.Adj u v ∧ g = circularGapDeg (L u ∪ L v)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨u, v, huv, _⟩
      exact h ⟨u, v, huv⟩
    rw [he, Real.sSup_empty]

private lemma ow_edge_le {V : Type} (G : SimpleGraph V)
    (L : V → Finset (Euc 2)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ b) :
    maxEdgeGap G L ≤ b := by
  unfold maxEdgeGap
  by_cases he : HasEdge G
  · obtain ⟨u, v, huv⟩ := he
    apply csSup_le
    · exact ⟨_, u, v, huv, rfl⟩
    · rintro _ ⟨a, c, hac, rfl⟩
      exact h a c hac
  · have hem : {g : ℝ | ∃ u v : V, G.Adj u v ∧ g = circularGapDeg (L u ∪ L v)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨u, v, huv, _⟩
      exact he ⟨u, v, huv⟩
    rw [hem, Real.sSup_empty]
    exact hb

private lemma ow_le_edge {V : Type} {G : SimpleGraph V}
    (L : V → Finset (Euc 2)) {u v : V} (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro _ ⟨a, b, _, rfl⟩
    exact ow_gap_le _
  · exact ⟨u, v, huv, rfl⟩

private lemma ow_cost_le {V : Type} (G : SimpleGraph V)
    {P : OWForms → OWRays → Prop} {f : V → OWForms}
    {L : V → OWRays} (hL : ∀ u, P (f u) (L u)) :
    owCost G P f ≤ maxEdgeGap G (fun u => transversalSet (L u)) := by
  unfold owCost
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact ow_edge_nonneg _ _
  · exact ⟨L, hL, rfl⟩

private lemma ow_cost_le_worst {V : Type} {φ : ℝ} (G : SimpleGraph V)
    {P : OWForms → OWRays → Prop}
    (hex : ∀ f : OWForms, HasOrthantWidth f φ → ∃ T, P f T)
    {f : V → OWForms} (hf : ∀ u, HasOrthantWidth (f u) φ) :
    owCost G P f ≤ owWorst φ G P := by
  unfold owWorst
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    choose L hL using fun u => hex (a u) (ha u)
    exact (ow_cost_le G hL).trans
      (ow_edge_le _ _ (by norm_num) (fun _ _ _ => ow_gap_le _))
  · exact ⟨f, hf, rfl⟩

private lemma ow_exists_transversal {φ : ℝ} (hφ : 0 < φ)
    (f : OWForms) (hf : HasOrthantWidth f φ) :
    ∃ T, IsOrthantTransversal f T := by
  choose a ha using hf.2
  refine ⟨fun σ => unitVecDeg (a σ + φ / 2), ?_⟩
  intro σ
  exact ⟨unitVecDeg_norm _, ha σ ⟨_, ⟨by linarith, by linarith⟩, rfl⟩⟩

private lemma ow_unit_neg (t : ℝ) :
    unitVecDeg (t + 180) = -unitVecDeg t := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]

private lemma ow_period (t : ℝ) (z : ℤ) :
    unitVecDeg (t + 360 * (z : ℝ)) = unitVecDeg t := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul, mul_comm] using (hp.int_mul z) t

private lemma ow_orthant_neg {f : OWForms} {σ : Fin 2 → Bool} {v : Euc 2}
    (hv : v ∈ openOrthant f σ) :
    -v ∈ openOrthant f (fun i => !(σ i)) := by
  intro i
  have h := hv i
  cases hi : σ i <;> simp [signVal, hi] at h ⊢ <;> linarith

private lemma ow_orthant_unique {f : OWForms} {σ τ : Fin 2 → Bool} {v : Euc 2}
    (hσ : v ∈ openOrthant f σ) (hτ : v ∈ openOrthant f τ) : σ = τ := by
  funext i
  have h := hσ i
  have h' := hτ i
  cases hi : σ i <;> cases hj : τ i <;>
    simp [signVal, hi, hj] at h h' ⊢ <;> linarith

private lemma ow_card {f : OWForms} {T : OWRays} (hT : IsOrthantTransversal f T) :
    (transversalSet T).card = 4 ∧ ∀ v ∈ transversalSet T, ‖v‖ = 1 := by
  have hinj : Function.Injective T := by
    intro σ τ he
    exact ow_orthant_unique (hT σ).2 (he.symm ▸ (hT τ).2)
  constructor
  · unfold transversalSet
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp [Fintype.card_fun]
  · intro v hv
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hv
    exact (hT σ).1

private lemma ow_exists_paired {φ : ℝ} (hφ : 0 < φ)
    (f : OWForms) (hf : HasOrthantWidth f φ) :
    ∃ T, OWPaired f T := by
  obtain ⟨T, hT⟩ := ow_exists_transversal hφ f hf
  let U : OWRays := fun σ =>
    if σ 0 then T σ else -T (fun i => !(σ i))
  refine ⟨U, ?_, ?_⟩
  · intro σ
    by_cases h : σ 0 = true
    · simpa [U, h] using hT σ
    · have hn := ow_orthant_neg (hT (fun i => !(σ i))).2
      have he : (fun i => !(!(σ i))) = σ := by funext i; simp
      rw [he] at hn
      simp only [U, if_neg h, norm_neg]
      exact ⟨(hT _).1, hn⟩
  · intro σ
    have he : (fun i => !(!(σ i))) = σ := by funext i; simp
    cases h : σ 0 <;> simp [U, h, he]

private lemma ow_le_of_obstruction {V : Type} {φ b : ℝ} (hφ : 0 < φ)
    (G : SimpleGraph V) (f : V → OWForms)
    (hf : ∀ u, HasOrthantWidth (f u) φ)
    (h : ∀ L : V → OWRays, (∀ u, IsOrthantTransversal (f u) (L u)) →
      90 - b ≤ maxEdgeGap G (fun u => transversalSet (L u))) :
    deltaOrthWidth φ G ≤ b ∧ deltaOrthWidthAntipodal φ G ≤ b ∧
      90 - b ≤ owCost G IsOrthantTransversal f := by
  have ho : 90 - b ≤ owCost G IsOrthantTransversal f := by
    unfold owCost
    apply le_csInf
    · choose L hL using fun u => ow_exists_transversal hφ (f u) (hf u)
      exact ⟨_, L, hL, rfl⟩
    · rintro _ ⟨L, hL, rfl⟩
      exact h L hL
  have hp : 90 - b ≤ owCost G OWPaired f := by
    unfold owCost
    apply le_csInf
    · choose L hL using fun u => ow_exists_paired hφ (f u) (hf u)
      exact ⟨_, L, hL, rfl⟩
    · rintro _ ⟨L, hL, rfl⟩
      exact h L (fun u => (hL u).1)
  have ho' := ho.trans (ow_cost_le_worst G (ow_exists_transversal hφ) hf)
  have hp' := hp.trans (ow_cost_le_worst G (ow_exists_paired hφ) hf)
  change 90 - owWorst φ G IsOrthantTransversal ≤ b ∧
    90 - owWorst φ G OWPaired ≤ b ∧ _
  exact ⟨by linarith, by linarith, ho⟩

private lemma ow_gain_of_design {V : Type} {φ b : ℝ} (G : SimpleGraph V)
    (f₀ : OWForms) (hf₀ : HasOrthantWidth f₀ φ)
    (h : ∀ f : V → OWForms, (∀ u, HasOrthantWidth (f u) φ) →
      ∀ δ : ℝ, 0 < δ → δ < b →
        ∃ L : V → OWRays, (∀ u, OWPaired (f u) (L u)) ∧
          maxEdgeGap G (fun u => transversalSet (L u)) ≤ 90 - δ)
    (hb : 0 < b) :
    b ≤ deltaOrthWidth φ G ∧ b ≤ deltaOrthWidthAntipodal φ G := by
  have aux (P : OWForms → OWRays → Prop)
      (hP : ∀ f T, OWPaired f T → P f T) :
      owWorst φ G P ≤ 90 - b := by
    unfold owWorst
    apply csSup_le
    · exact ⟨_, fun _ => f₀, fun _ => hf₀, rfl⟩
    · rintro _ ⟨f, hf, rfl⟩
      by_contra! hc
      obtain ⟨δ, hδ, hδb⟩ := exists_between
        (show max 0 (90 - owCost G P f) < b from
          max_lt hb (by linarith))
      obtain ⟨L, hL, hm⟩ := h f hf δ (lt_of_le_of_lt (le_max_left _ _) hδ) hδb
      have hcost := (ow_cost_le G (P := P) (f := f)
        (L := L) (fun u => hP _ _ (hL u))).trans hm
      have := lt_of_le_of_lt (le_max_right _ _) hδ
      linarith
  have ho := aux IsOrthantTransversal (fun _ _ hT => hT.1)
  have hp := aux OWPaired (fun _ _ hT => hT)
  change b ≤ 90 - owWorst φ G IsOrthantTransversal ∧
    b ≤ 90 - owWorst φ G OWPaired
  constructor <;> linarith

private lemma ow_clique_pos {φ : ℝ} (hφ : 0 < φ) {q : ℕ} (hq : 2 ≤ q) :
    0 < orthantCliqueVal q φ := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  unfold orthantCliqueVal
  split
  · exact lt_min (by positivity) (div_pos hφ (by linarith))
  · split
    · exact lt_min (by norm_num) (by positivity)
    · rename_i hne
      have h3 : 3 ≤ q := by omega
      have h3' : (3 : ℝ) ≤ q := by exact_mod_cast h3
      exact lt_min (by positivity)
        (lt_min (div_pos hφ (by linarith)) (div_pos (by positivity) (by linarith)))

private lemma ow_clique_bounds {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 3 ≤ q) :
    φ / (q : ℝ) ≤ orthantCliqueVal q φ ∧
      orthantCliqueVal q φ ≤ φ / ((q : ℝ) - 2) := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have h3 : (0 : ℝ) < 2 * (q : ℝ) - 1 := by linarith
  have ha : φ / (q : ℝ) ≤ 90 / (q : ℝ) :=
    div_le_div_of_nonneg_right hφ90 hq0.le
  have hb : φ / (q : ℝ) ≤ φ / ((q : ℝ) - 1) :=
    div_le_div_of_nonneg_left hφ.le h1 (by linarith)
  have hc : φ / ((q : ℝ) - 1) ≤ φ / ((q : ℝ) - 2) :=
    div_le_div_of_nonneg_left hφ.le h2 (by linarith)
  have hd : φ / (q : ℝ) ≤ (90 + φ) / (2 * (q : ℝ) - 1) := by
    rw [div_le_div_iff₀ hq0 h3]
    nlinarith [mul_le_mul_of_nonneg_right hφ90 hq0.le]
  unfold orthantCliqueVal
  split
  · exact ⟨le_min ha hb, (min_le_right _ _).trans hc⟩
  · rw [if_neg (show q ≠ 2 by omega)]
    exact ⟨le_min ha (le_min (hb.trans hc) hd),
      (min_le_right _ _).trans (min_le_left _ _)⟩

private lemma ow_uniform
    (hcl : ∀ φ : ℝ, 0 < φ → φ ≤ 90 → ∀ q : ℕ, 2 ≤ q →
      deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ) :
    ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      |(q : ℝ) * deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) / φ - 1| < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε + 2)
  refine ⟨max 3 N, ?_⟩
  intro q hq φ hφ hφ90
  have h3 : 3 ≤ q := (le_max_left _ _).trans hq
  have hNq : N ≤ q := (le_max_right _ _).trans hq
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast h3
  have hq0 : (0 : ℝ) < q := by linarith
  have h2 : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hNq' : (N : ℝ) ≤ q := by exact_mod_cast hNq
  have he : 2 < ε * ((q : ℝ) - 2) := by
    have he' : 2 / ε < (q : ℝ) - 2 := by linarith
    have := (div_lt_iff₀ hε).mp he'
    linarith
  rw [hcl φ hφ hφ90 q (by omega)]
  obtain ⟨hl, hu⟩ := ow_clique_bounds hφ hφ90 h3
  have hl' : 1 ≤ (q : ℝ) * orthantCliqueVal q φ / φ := by
    rw [le_div_iff₀ hφ]
    have := (div_le_iff₀ hq0).mp hl
    linarith
  have hu' : (q : ℝ) * orthantCliqueVal q φ / φ ≤ (q : ℝ) / ((q : ℝ) - 2) := by
    calc
      _ ≤ (q : ℝ) * (φ / ((q : ℝ) - 2)) / φ :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hq0.le) hφ.le
      _ = _ := by field_simp
  have hu'' : (q : ℝ) / ((q : ℝ) - 2) < 1 + ε := by
    rw [div_lt_iff₀ h2]
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hl')]
  linarith

private lemma ow_ceil_bounds {a φ : ℝ} (ha : 0 < a) (hφ : 0 < φ) :
    0 < (Nat.ceil (a / φ) : ℝ) ∧
      a ≤ (Nat.ceil (a / φ) : ℝ) * φ ∧
      (Nat.ceil (a / φ) : ℝ) * φ < a + φ := by
  have h : 0 < a / φ := div_pos ha hφ
  have hle : a / φ ≤ (Nat.ceil (a / φ) : ℝ) := Nat.le_ceil _
  have hlt : (Nat.ceil (a / φ) : ℝ) < a / φ + 1 := Nat.ceil_lt_add_one h.le
  refine ⟨h.trans_le hle, (div_le_iff₀ hφ).mp hle, ?_⟩
  have hm := mul_lt_mul_of_pos_right hlt hφ
  rw [add_mul, div_mul_cancel₀ _ hφ.ne', one_mul] at hm
  exact hm

private lemma ow_k_bounds {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    1 ≤ kOrth φ ∧ 90 ≤ (kOrth φ : ℝ) * φ ∧ (kOrth φ : ℝ) * φ ≤ 180 := by
  obtain ⟨h, h₁, h₂⟩ := ow_ceil_bounds (a := 90) (by norm_num) hφ
  unfold kOrth
  have hn : 0 < Nat.ceil (90 / φ) := by exact_mod_cast h
  exact ⟨hn, h₁, by linarith⟩

private lemma ow_chromatic_arith {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    (q : ℕ) :
    φ / (2 * (q : ℝ)) ≤ 90 / ((q : ℝ) * (kOrth φ : ℝ)) := by
  obtain ⟨hk, _, hku⟩ := ow_k_bounds hφ hφ90
  by_cases hq : q = 0
  · simp [hq]
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hk' : (0 : ℝ) < kOrth φ := by exact_mod_cast hk
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hku hq'.le]

private lemma ow_rigidity_arith {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) :
    φ / (15 * (q : ℝ)) ≤
      (90 / (Nat.ceil (180 / φ) : ℝ) / (q : ℝ)) / 5 := by
  obtain ⟨hk, _, hu⟩ := ow_ceil_bounds (a := 180) (by norm_num) hφ
  have hq' : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < q by omega)
  have h : (Nat.ceil (180 / φ) : ℝ) * φ ≤ 270 := by linarith
  field_simp
  <;> nlinarith [mul_le_mul_of_nonneg_right h hq'.le]

private noncomputable def owSide (a : ℝ) : Euc 2 →ₗ[ℝ] ℝ where
  toFun v := inner ℝ (unitVecDeg (a + 90)) v
  map_add' x y := inner_add_right _ _ _
  map_smul' c x := by simp [inner_smul_right]

private noncomputable def owPair (a φ : ℝ) : OWForms :=
  ![owSide a, owSide (a + φ)]

private lemma ow_side_eval (a t : ℝ) :
    owSide a (unitVecDeg t) = Real.sin (degToRad (t - a)) := by
  change inner ℝ (unitVecDeg (a + 90)) (unitVecDeg t) = _
  rw [unitVecDeg_inner, show a + 90 - t = 90 - (t - a) by ring,
    degToRad_sub, degToRad_90, Real.cos_pi_div_two_sub]

private lemma ow_side_self (a : ℝ) : owSide a (unitVecDeg a) = 0 := by
  simp [ow_side_eval, degToRad]

private lemma ow_side_pos {a t : ℝ} (ha : a < t) (ht : t < a + 180) :
    0 < owSide a (unitVecDeg t) := by
  rw [ow_side_eval]
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad
    exact mul_pos (sub_pos.mpr ha) (by positivity)
  · unfold degToRad
    nlinarith [mul_lt_mul_of_pos_right (show t - a < 180 by linarith) Real.pi_pos]

private lemma ow_side_nonneg {a t : ℝ} (ha : a ≤ t) (ht : t ≤ a + 180) :
    0 ≤ owSide a (unitVecDeg t) := by
  rw [ow_side_eval]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · unfold degToRad
    exact mul_nonneg (sub_nonneg.mpr ha) (by positivity)
  · unfold degToRad
    nlinarith [mul_le_mul_of_nonneg_right (show t - a ≤ 180 by linarith) Real.pi_pos.le]

private lemma ow_side_neg {a t : ℝ} (ha : a - 180 < t) (ht : t < a) :
    owSide a (unitVecDeg t) < 0 := by
  have h := ow_side_pos (a := a) (t := t + 180) (by linarith) (by linarith)
  rw [ow_unit_neg, map_neg] at h
  linarith

private lemma ow_ray_ne {s t : ℝ} (hs : s < t) (ht : t < s + 360) :
    unitVecDeg s ≠ unitVecDeg t := by
  intro he
  have hn := ow_side_neg (a := (s + t) / 2) (t := s) (by linarith) (by linarith)
  have hp := ow_side_pos (a := (s + t) / 2) (t := t) (by linarith) (by linarith)
  rw [he] at hn
  linarith

private lemma ow_pair_independent {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) (a : ℝ) :
    LinearIndependent ℝ (owPair a φ) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have h₀ := congrArg (fun g : Euc 2 →ₗ[ℝ] ℝ => g (unitVecDeg (a + φ))) hc
  have h₁ := congrArg (fun g : Euc 2 →ₗ[ℝ] ℝ => g (unitVecDeg a)) hc
  have hp := ow_side_pos (a := a) (t := a + φ) (by linarith) (by linarith)
  have hn := ow_side_neg (a := a + φ) (t := a) (by linarith) (by linarith)
  change c 0 * owSide a (unitVecDeg (a + φ)) +
    c 1 * owSide (a + φ) (unitVecDeg (a + φ)) = 0 at h₀
  change c 0 * owSide a (unitVecDeg a) +
    c 1 * owSide (a + φ) (unitVecDeg a) = 0 at h₁
  rw [ow_side_self, mul_zero, add_zero] at h₀
  rw [ow_side_self, mul_zero, zero_add] at h₁
  fin_cases i
  · exact (mul_eq_zero.mp h₀).resolve_right hp.ne'
  · exact (mul_eq_zero.mp h₁).resolve_right hn.ne

private lemma ow_pair_narrow {φ a t : ℝ} (hφ90 : φ ≤ 90)
    (ht : a < t) (ht' : t < a + φ) :
    unitVecDeg t ∈ openOrthant (owPair a φ) ![true, false] := by
  intro i
  have hp := ow_side_pos (a := a) (t := t) ht (by linarith)
  have hn := ow_side_neg (a := a + φ) (t := t) (by linarith) ht'
  fin_cases i <;> simp [owPair, signVal] <;> linarith

private lemma ow_pair_wide {φ a t : ℝ} (hφ : 0 < φ)
    (ht : a + φ < t) (ht' : t < a + 180) :
    unitVecDeg t ∈ openOrthant (owPair a φ) ![true, true] := by
  intro i
  have hp := ow_side_pos (a := a) (t := t) (by linarith) ht'
  have hp' := ow_side_pos (a := a + φ) (t := t) ht (by linarith)
  fin_cases i <;> simp [owPair, signVal] <;> linarith

private lemma ow_pair_width {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) (a : ℝ) :
    HasOrthantWidth (owPair a φ) φ := by
  refine ⟨ow_pair_independent hφ hφ90 a, ?_⟩
  intro σ
  have he : σ = ![σ 0, σ 1] := by
    funext i
    fin_cases i <;> rfl
  rw [he]
  cases h₀ : σ 0 <;> cases h₁ : σ 1
  · refine ⟨a + φ + 180, ?_⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    have hm := ow_orthant_neg (ow_pair_wide (a := a) (t := t - 180)
      hφ (by linarith) (by linarith))
    rw [← ow_unit_neg, sub_add_cancel] at hm
    have he' : (fun i : Fin 2 => !(![true, true] i)) = ![false, false] := by
      funext i
      fin_cases i <;> rfl
    rw [he'] at hm
    exact hm
  · refine ⟨a + 180, ?_⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    have hm := ow_orthant_neg (ow_pair_narrow (a := a) (t := t - 180)
      hφ90 (by linarith) (by linarith))
    rw [← ow_unit_neg, sub_add_cancel] at hm
    have he' : (fun i : Fin 2 => !(![true, false] i)) = ![false, true] := by
      funext i
      fin_cases i <;> rfl
    rw [he'] at hm
    exact hm
  · refine ⟨a, ?_⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact ow_pair_narrow hφ90 ht ht'
  · refine ⟨a + φ, ?_⟩
    rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
    exact ow_pair_wide hφ ht (by linarith)

private lemma ow_first_half {a t : ℝ} (ht : a ≤ t) (ht' : t < a + 360)
    (hp : 0 < owSide a (unitVecDeg t)) :
    a < t ∧ t < a + 180 := by
  constructor
  · exact ht.lt_of_ne (by
      intro he
      rw [← he, ow_side_self] at hp
      linarith)
  · by_contra! h
    have hn := ow_side_nonneg (a := a) (t := t - 180) (by linarith) (by linarith)
    have he := ow_unit_neg (t - 180)
    rw [sub_add_cancel] at he
    rw [he, map_neg] at hp
    linarith

private lemma ow_narrow_angle {a φ t : ℝ} (hφ : 0 < φ)
    (ht : a ≤ t) (ht' : t < a + 360)
    (hp : 0 < owSide a (unitVecDeg t))
    (hn : owSide (a + φ) (unitVecDeg t) < 0) :
    a < t ∧ t < a + φ := by
  obtain ⟨h₁, h₂⟩ := ow_first_half ht ht' hp
  refine ⟨h₁, ?_⟩
  by_contra! h
  have := ow_side_nonneg (a := a + φ) (t := t) h (by linarith)
  linarith

private lemma ow_model {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) (a : ℝ) :
    ∃ f : OWForms, HasOrthantWidth f φ ∧
      ∀ T : OWRays, IsOrthantTransversal f T →
        ∃ σ : Fin 2 → Bool, ∀ t : ℝ, T σ = unitVecDeg t →
          ∃ z : ℤ, a + 360 * (z : ℝ) < t ∧ t < a + φ + 360 * (z : ℝ) := by
  refine ⟨owPair a φ, ow_pair_width hφ hφ90 a, ?_⟩
  intro T hT
  refine ⟨![true, false], ?_⟩
  intro t ht
  let z : ℤ := ⌊(t - a) / 360⌋
  let s := t - 360 * (z : ℝ)
  have hz : (z : ℝ) ≤ (t - a) / 360 := Int.floor_le _
  have hz' : (t - a) / 360 < (z : ℝ) + 1 := Int.lt_floor_add_one _
  have hs : a ≤ s := by dsimp [s]; linarith
  have hs' : s < a + 360 := by dsimp [s]; linarith
  have he : unitVecDeg t = unitVecDeg s := by
    have h := ow_period s z
    rw [show s + 360 * (z : ℝ) = t by dsimp [s]; ring] at h
    exact h
  have hp := (hT ![true, false]).2 0
  have hn := (hT ![true, false]).2 1
  rw [ht, he] at hp hn
  simp [owPair, signVal] at hp hn
  obtain ⟨hl, hu⟩ := ow_narrow_angle hφ hs hs' hp hn
  dsimp [s] at hl hu
  exact ⟨z, by linarith, by linarith⟩

private lemma ow_vec_expand (t : ℝ) :
    unitVecDeg t =
      Real.cos (degToRad t) • unitVecDeg 0 +
      Real.sin (degToRad t) • unitVecDeg 90 := by
  have h0 : degToRad 0 = 0 := by simp [degToRad]
  ext i
  fin_cases i <;> simp [unitVecDeg, h0, degToRad_90]

private lemma ow_cross_dot (f g : Euc 2 →ₗ[ℝ] ℝ) (t : ℝ) :
    f (unitVecDeg t) * g (unitVecDeg t) +
      f (unitVecDeg (t + 90)) * g (unitVecDeg (t + 90)) =
    f (unitVecDeg 0) * g (unitVecDeg 0) +
      f (unitVecDeg 90) * g (unitVecDeg 90) := by
  rw [ow_vec_expand t, ow_vec_expand (t + 90)]
  simp only [map_add, map_smul, smul_eq_mul, degToRad_add, degToRad_90,
    Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
  linear_combination
    (f (unitVecDeg 0) * g (unitVecDeg 0) + f (unitVecDeg 90) * g (unitVecDeg 90)) *
      Real.sin_sq_add_cos_sq (degToRad t)

private lemma ow_two_pairs {f : OWForms} {b : Bool} {v w : Euc 2}
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hv' : v ∈ openOrthant f ![true, b])
    (hw' : w ∈ openOrthant f ![true, !b]) :
    ∃ T : OWRays, OWPaired f T ∧
      v ∈ transversalSet T ∧ -v ∈ transversalSet T ∧
      w ∈ transversalSet T ∧ -w ∈ transversalSet T := by
  let U : Bool → Euc 2 := fun c => if c = b then v else w
  have hU : ∀ c, ‖U c‖ = 1 ∧ U c ∈ openOrthant f ![true, c] := by
    intro c
    by_cases hc : c = b
    · subst c
      simpa [U] using And.intro hv hv'
    · have he : c = !b := by cases c <;> cases b <;> simp_all
      rw [show U c = w by simp [U, hc], he]
      exact ⟨hw, hw'⟩
  let T : OWRays := fun σ => if σ 0 then U (σ 1) else -U (!(σ 1))
  have hT : IsOrthantTransversal f T := by
    intro σ
    cases h : σ 0
    · have hn := ow_orthant_neg (hU (!(σ 1))).2
      have he : (fun i : Fin 2 => !(![true, !(σ 1)] i)) = σ := by
        funext i
        fin_cases i <;> simp [h]
      rw [he] at hn
      simp only [T, h, Bool.false_eq_true, if_false, norm_neg]
      exact ⟨(hU _).1, hn⟩
    · have he : ![true, σ 1] = σ := by
        funext i
        fin_cases i <;> simp [h]
      have hm := (hU (σ 1)).2
      rw [he] at hm
      simp only [T, h, if_true]
      exact ⟨(hU _).1, hm⟩
  have ha : IsAntipodalList T := by
    intro σ
    cases h : σ 0 <;> simp [T, h]
  have hm : ∀ σ, T σ ∈ transversalSet T := fun σ =>
    Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  have hn : ∀ σ, -T σ ∈ transversalSet T := by
    intro σ
    rw [← ha σ]
    exact hm (fun i => !(σ i))
  have he₁ : T ![true, b] = v := by simp [T, U]
  have he₂ : T ![true, !b] = w := by cases b <;> simp [T, U]
  refine ⟨T, ⟨hT, ha⟩, ?_, ?_, ?_, ?_⟩
  · rw [← he₁]
    exact hm _
  · rw [← he₁]
    exact hn _
  · rw [← he₂]
    exact hm _
  · rw [← he₂]
    exact hn _

private lemma ow_cross_mem {L : Finset (Euc 2)} {t : ℝ}
    (h₀ : unitVecDeg t ∈ L) (h₁ : unitVecDeg (t + 90) ∈ L)
    (h₂ : -unitVecDeg t ∈ L) (h₃ : -unitVecDeg (t + 90) ∈ L) (z : ℤ) :
    unitVecDeg (t + 90 * (z : ℝ)) ∈ L := by
  have he : z = z % 4 + 4 * (z / 4) := by omega
  have he' : (z : ℝ) = ((z % 4 : ℤ) : ℝ) + 4 * ((z / 4 : ℤ) : ℝ) := by
    exact_mod_cast he
  rw [show t + 90 * (z : ℝ) =
      (t + 90 * ((z % 4 : ℤ) : ℝ)) + 360 * ((z / 4 : ℤ) : ℝ) by linarith,
    ow_period]
  have hmod : z % 4 = 0 ∨ z % 4 = 1 ∨ z % 4 = 2 ∨ z % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · simpa [h] using h₀
  · simpa [h] using h₁
  · rw [h, show t + 90 * ((2 : ℤ) : ℝ) = t + 180 by norm_num, ow_unit_neg]
    exact h₂
  · rw [h, show t + 90 * ((3 : ℤ) : ℝ) = t + 90 + 180 by push_cast; ring,
      ow_unit_neg]
    exact h₃

private lemma ow_mixed_window {φ : ℝ}
    {f : OWForms} (hf : HasOrthantWidth f φ) :
    ∃ a : ℝ, ∀ t ∈ Set.Ioo a (a + φ), ∀ t' ∈ Set.Ioo a (a + φ),
      ∃ T : OWRays, OWPaired f T ∧
        unitVecDeg t ∈ transversalSet T ∧
        -unitVecDeg t ∈ transversalSet T ∧
        unitVecDeg (t' + 90) ∈ transversalSet T ∧
        -unitVecDeg (t' + 90) ∈ transversalSet T := by
  let D := f 0 (unitVecDeg 0) * f 1 (unitVecDeg 0) +
    f 0 (unitVecDeg 90) * f 1 (unitVecDeg 90)
  let b : Bool := decide (D ≤ 0)
  obtain ⟨a, ha⟩ := hf.2 ![true, b]
  refine ⟨a, ?_⟩
  intro t ht t' ht'
  let v := unitVecDeg t'
  let w := unitVecDeg (t' + 90)
  have hv : v ∈ openOrthant f ![true, b] := ha ⟨t', ht', rfl⟩
  have ht₀ : unitVecDeg t ∈ openOrthant f ![true, b] := ha ⟨t, ht, rfl⟩
  have hv₀ : 0 < f 0 v := by simpa [signVal] using hv 0
  have hv₁ : 0 < signVal b * f 1 v := hv 1
  have he : f 0 v * f 1 v + f 0 w * f 1 w = D := ow_cross_dot _ _ _
  have hp : 0 < signVal (!b) * (f 0 w * f 1 w) := by
    by_cases hd : D ≤ 0
    · simp [b, hd, signVal] at hv₁ ⊢
      nlinarith [mul_pos hv₀ hv₁]
    · simp [b, hd, signVal] at hv₁ ⊢
      nlinarith [mul_neg_of_pos_of_neg hv₀ hv₁]
  have hzero : f 0 w ≠ 0 := by
    intro h
    rw [h, zero_mul, mul_zero] at hp
    exact lt_irrefl _ hp
  have hx : ∃ u : Euc 2, (u = w ∨ u = -w) ∧
      ‖u‖ = 1 ∧ u ∈ openOrthant f ![true, !b] := by
    rcases lt_or_gt_of_ne hzero with h | h
    · refine ⟨-w, Or.inr rfl, by rw [norm_neg]; exact unitVecDeg_norm _, ?_⟩
      intro i
      fin_cases i
      · simp [signVal, h]
      · change 0 < signVal (!b) * f 1 (-w)
        rw [map_neg, mul_neg]
        have hneg : signVal (!b) * f 1 w < 0 := by
          by_contra! hh
          have := mul_nonpos_of_nonpos_of_nonneg h.le hh
          nlinarith
        linarith
    · refine ⟨w, Or.inl rfl, unitVecDeg_norm _, ?_⟩
      intro i
      fin_cases i
      · simpa [signVal] using h
      · change 0 < signVal (!b) * f 1 w
        by_contra! hh
        have := mul_nonpos_of_nonneg_of_nonpos h.le hh
        nlinarith
  obtain ⟨u, hu, hun, huo⟩ := hx
  obtain ⟨T, hT, h₀, h₂, hu₁, hu₂⟩ :=
    ow_two_pairs (unitVecDeg_norm t) hun ht₀ huo
  refine ⟨T, hT, h₀, h₂, ?_⟩
  rcases hu with rfl | rfl
  · exact ⟨hu₁, hu₂⟩
  · rw [neg_neg] at hu₂
    exact ⟨hu₂, hu₁⟩

private lemma ow_cross_window {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {f : OWForms} (hf : HasOrthantWidth f φ) :
    ∃ a : ℝ, ∀ t ∈ Set.Ioo a (a + φ),
      ∃ T : OWRays, OWPaired f T ∧
        ∀ z : ℤ, unitVecDeg (t + 90 * (z : ℝ)) ∈ transversalSet T := by
  obtain ⟨a, ha⟩ := ow_mixed_window hf
  refine ⟨a, ?_⟩
  intro t ht
  obtain ⟨T, hT, h₀, h₂, h₁, h₃⟩ := ha t ht t ht
  exact ⟨T, hT, ow_cross_mem h₀ h₁ h₂ h₃⟩

private lemma ow_clique_spacing {φ δ : ℝ} {q : ℕ} (hq : 2 ≤ q)
    (hδ : 0 < δ) (hδb : δ < orthantCliqueVal q φ) :
    (q : ℝ) * δ < 90 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h : δ < 90 / (q : ℝ) := by
    unfold orthantCliqueVal at hδb
    split at hδb
    · exact (lt_min_iff.mp hδb).1
    · split at hδb
      · rename_i he
        subst q
        norm_num
        have := (lt_min_iff.mp hδb).1
        linarith
      · exact (lt_min_iff.mp hδb).1
  have := (lt_div_iff₀ hq0).mp h
  linarith

private lemma ow_lift_separation {s t δ : ℝ}
    (hl : δ ≤ t - s) (hu : t - s ≤ 90 - δ) (z w : ℤ) :
    δ ≤ |(s + 90 * (z : ℝ)) - (t + 90 * (w : ℝ))| := by
  rw [le_abs]
  rcases le_or_gt z w with h | h
  · right
    have h' : (z : ℝ) ≤ w := by exact_mod_cast h
    linarith
  · left
    have h' : (w : ℝ) + 1 ≤ z := by
      exact_mod_cast (show w + 1 ≤ z by omega)
    linarith

private lemma ow_sorted_spacing {q : ℕ} (hq : 2 ≤ q)
    {φ δ : ℝ} (hδ : 0 < δ) (hqδ : (q : ℝ) * δ < 90)
    (hwidth : ((q : ℝ) - 1) * δ < φ)
    (s : Fin q → ℝ) (hs : Monotone s)
    (hs₀ : ∀ i, 0 ≤ s i) (hs₉₀ : ∀ i, s i < 90) :
    ∃ t : Fin q → ℝ, (∀ i, t i ∈ Set.Ioo (s i) (s i + φ)) ∧
      ∀ i j, i < j → δ ≤ t j - t i ∧ t j - t i ≤ 90 - δ := by
  let c := (q : ℝ) * δ / 90
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc' : c < 1 := by dsimp [c]; linarith
  have hce : 90 * c = (q : ℝ) * δ := by dsimp [c]; ring
  let u : Fin q → ℝ := fun i => (i.val : ℝ) * δ - c * s i
  have hdiff : ∀ i j, u i - u j ≤ ((q : ℝ) - 1) * δ := by
    intro i j
    have hi : (i.val : ℝ) + 1 ≤ q := by
      exact_mod_cast (show i.val + 1 ≤ q from i.isLt)
    have hj : (0 : ℝ) ≤ j.val := by positivity
    dsimp [u]
    rcases le_or_gt j i with h | h
    · have hmul := mul_le_mul_of_nonneg_left (hs h) hc.le
      have hmul' := mul_le_mul_of_nonneg_right
        (show (i.val : ℝ) - j.val ≤ (q : ℝ) - 1 by linarith) hδ.le
      linarith
    · have hij : (i.val : ℝ) + 1 ≤ j.val := by
        exact_mod_cast (show i.val + 1 ≤ j.val from h)
      have hmul := mul_le_mul_of_nonneg_left
        (show s j - s i ≤ 90 by linarith [hs₀ i, hs₉₀ j]) hc.le
      have hmul' := mul_le_mul_of_nonneg_right hij hδ.le
      linarith
  have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ u hne
  let e := (φ - ((q : ℝ) - 1) * δ) / 2
  have he : 0 < e := by dsimp [e]; linarith
  let t : Fin q → ℝ := fun i => s i + (u i - u j) + e
  refine ⟨t, ?_, ?_⟩
  · intro i
    have hmin := hj i (Finset.mem_univ _)
    have hd := hdiff i j
    dsimp [t, e]
    constructor <;> linarith
  · intro i k hik
    have hik' : (i.val : ℝ) + 1 ≤ k.val := by
      exact_mod_cast (show i.val + 1 ≤ k.val from hik)
    have hk : (k.val : ℝ) + 1 ≤ q := by
      exact_mod_cast (show k.val + 1 ≤ q from k.isLt)
    have hi : (0 : ℝ) ≤ i.val := by positivity
    have hsik := hs hik.le
    have h₁ := mul_nonneg (sub_nonneg.mpr hc'.le) (sub_nonneg.mpr hsik)
    have h₂ := mul_le_mul_of_nonneg_left
      (show s k - s i ≤ 90 by linarith [hs₀ i, hs₉₀ k])
      (sub_nonneg.mpr hc'.le)
    have h₃ := mul_le_mul_of_nonneg_right hik' hδ.le
    have h₄ := mul_le_mul_of_nonneg_right
      (show (k.val : ℝ) - i.val ≤ (q : ℝ) - 1 by linarith) hδ.le
    dsimp [t, u]
    constructor <;> linarith

private lemma ow_grid_separation {q k : ℕ} {g : ℝ} (hg : 0 < g)
    (hperiod : g * (q : ℝ) * (k : ℝ) = 90)
    {i j : Fin q} (hij : i ≠ j) (m n z w : ℤ) :
    g ≤ |(g * (i.val : ℝ) + g * (q : ℝ) * (m : ℝ) + 90 * (z : ℝ)) -
      (g * (j.val : ℝ) + g * (q : ℝ) * (n : ℝ) + 90 * (w : ℝ))| := by
  let d : ℤ := m - n + (k : ℤ) * (z - w)
  have hd : (i.val : ℤ) - j.val + (q : ℤ) * d ≠ 0 := by
    intro he
    have hi : (i.val : ℤ) < q := by exact_mod_cast i.isLt
    have hj : (j.val : ℤ) < q := by exact_mod_cast j.isLt
    have hi0 : (0 : ℤ) ≤ i.val := by positivity
    have hj0 : (0 : ℤ) ≤ j.val := by positivity
    rcases lt_trichotomy d 0 with h | h | h
    · have hm := mul_le_mul_of_nonneg_left
        (show d ≤ -1 by omega) (show (0 : ℤ) ≤ q by positivity)
      nlinarith
    · rw [h, mul_zero] at he
      apply hij
      apply Fin.ext
      omega
    · have hm := mul_le_mul_of_nonneg_left
        (show 1 ≤ d by omega) (show (0 : ℤ) ≤ q by positivity)
      nlinarith
  have hd' : (1 : ℝ) ≤ |(i.val : ℝ) - j.val + (q : ℝ) * (d : ℝ)| := by
    rcases lt_or_gt_of_ne hd with h | h
    · have h' : (i.val : ℤ) - j.val + (q : ℤ) * d ≤ -1 := by omega
      have h'' : (i.val : ℝ) - j.val + (q : ℝ) * (d : ℝ) ≤ -1 := by
        exact_mod_cast h'
      exact le_trans (by linarith) (neg_le_abs _)
    · have h' : (1 : ℤ) ≤ (i.val : ℤ) - j.val + (q : ℤ) * d := by omega
      have h'' : (1 : ℝ) ≤ (i.val : ℝ) - j.val + (q : ℝ) * (d : ℝ) := by
        exact_mod_cast h'
      exact h''.trans (le_abs_self _)
  have heq :
      g * (i.val : ℝ) + g * (q : ℝ) * (m : ℝ) + 90 * (z : ℝ) -
        (g * (j.val : ℝ) + g * (q : ℝ) * (n : ℝ) + 90 * (w : ℝ)) =
      g * ((i.val : ℝ) - j.val + (q : ℝ) * (d : ℝ)) := by
    dsimp [d]
    push_cast
    rw [← hperiod]
    ring
  rw [heq, abs_mul, abs_of_pos hg]
  simpa using mul_le_mul_of_nonneg_left hd' hg.le

private lemma ow_cross_gap {L M : Finset (Euc 2)} {s t δ : ℝ}
    (hL : ∀ z : ℤ, unitVecDeg (s + 90 * (z : ℝ)) ∈ L)
    (hM : ∀ z : ℤ, unitVecDeg (t + 90 * (z : ℝ)) ∈ M)
    (hsep : ∀ z w : ℤ, δ ≤ |(s + 90 * (z : ℝ)) - (t + 90 * (w : ℝ))|) :
    circularGapDeg (L ∪ M) ≤ 90 - δ := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨x, ⟨hx, hx'⟩, _⟩
    linarith
  · rintro b ⟨_, _, a, ha⟩
    let z : ℤ := ⌊(a - s) / 90⌋
    let w : ℤ := ⌊(a - t) / 90⌋
    have hz : (z : ℝ) ≤ (a - s) / 90 := Int.floor_le _
    have hz' : (a - s) / 90 < (z : ℝ) + 1 := Int.lt_floor_add_one _
    have hw : (w : ℝ) ≤ (a - t) / 90 := Int.floor_le _
    have hw' : (a - t) / 90 < (w : ℝ) + 1 := Int.lt_floor_add_one _
    have hs : a + b ≤ s + 90 * (z : ℝ) + 90 := by
      by_contra! h
      have hm : unitVecDeg (s + 90 * ((z + 1 : ℤ) : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inl (hL _))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> push_cast <;> linarith
    have ht : a + b ≤ t + 90 * (w : ℝ) + 90 := by
      by_contra! h
      have hm : unitVecDeg (t + 90 * ((w + 1 : ℤ) : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inr (hM _))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> push_cast <;> linarith
    have hd := hsep z w
    rw [le_abs] at hd
    rcases hd with hd | hd <;> linarith

private lemma ow_exists_sort {q : ℕ} (s : Fin q → ℝ) :
    ∃ e : Fin q ≃ Fin q, Monotone (s ∘ e) := by
  induction q with
  | zero => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | succ q ih =>
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ s ⟨0, Finset.mem_univ _⟩
    let sw : Fin (q + 1) ≃ Fin (q + 1) := Equiv.swap 0 m
    obtain ⟨e', he'⟩ := ih (fun i : Fin q => s (sw i.succ))
    let lift : Fin (q + 1) ≃ Fin (q + 1) :=
      { toFun := fun i => if h : i = 0 then 0 else (e' (i.pred h)).succ
        invFun := fun i => if h : i = 0 then 0 else (e'.symm (i.pred h)).succ
        left_inv := fun i => by
          by_cases h : i = 0
          · simp [h]
          · simp [h, Fin.succ_ne_zero]
        right_inv := fun i => by
          by_cases h : i = 0
          · simp [h]
          · simp [h, Fin.succ_ne_zero] }
    refine ⟨lift.trans sw, ?_⟩
    intro i j hij
    simp only [Function.comp_apply, Equiv.trans_apply]
    by_cases hi : i = 0
    · subst hi
      simp only [lift, Equiv.coe_fn_mk, dite_true, sw, Equiv.swap_apply_left]
      exact hm _ (Finset.mem_univ _)
    · have hj : j ≠ 0 := by
        intro hj0
        subst hj0
        exact hi (le_antisymm hij (Fin.zero_le i))
      simp only [lift, Equiv.coe_fn_mk, hi, hj, dite_false]
      have hpred : i.pred hi ≤ j.pred hj := by
        rw [Fin.le_def] at hij ⊢
        simp only [Fin.val_pred]
        omega
      exact he' hpred

private lemma ow_form_as_side (g : Euc 2 →ₗ[ℝ] ℝ) (hg : g ≠ 0) :
    ∃ (r β : ℝ), 0 < r ∧ ∀ t : ℝ, g (unitVecDeg t) = r * owSide β (unitVecDeg t) := by
  let a := g (unitVecDeg 0)
  let b := g (unitVecDeg 90)
  let v : Euc 2 := a • unitVecDeg 0 + b • unitVecDeg 90
  have hinner : ∀ t : ℝ, inner ℝ v (unitVecDeg t) = g (unitVecDeg t) := by
    intro t
    dsimp [v]
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      unitVecDeg_inner, unitVecDeg_inner]
    rw [ow_vec_expand t, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h0 : degToRad (0 - t) = -degToRad t := by unfold degToRad; ring
    have h90 : degToRad (90 - t) = Real.pi / 2 - degToRad t := by
      rw [degToRad_sub, degToRad_90]
    simp only [RCLike.conj_to_real, h0, h90, Real.cos_neg, Real.cos_pi_div_two_sub]
    dsimp [a, b]
    ring
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hg
    ext x
    have hdeg0 : degToRad 0 = 0 := by simp [degToRad]
    have hx : x = x 0 • unitVecDeg 0 + x 1 • unitVecDeg 90 := by
      ext i
      fin_cases i <;> simp [unitVecDeg, hdeg0, degToRad_90]
    have h0 : g (unitVecDeg 0) = 0 := by
      rw [← hinner 0, hv0, inner_zero_left]
    have h90 : g (unitVecDeg 90) = 0 := by
      rw [← hinner 90, hv0, inner_zero_left]
    rw [hx, map_add, map_smul, map_smul, h0, h90]
    simp
  have hr : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u : Euc 2 := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  obtain ⟨γ, _, hγ⟩ := exists_angle_unitVecDeg hu
  refine ⟨‖v‖, γ - 90, hr, ?_⟩
  intro t
  rw [← hinner t]
  have hv : v = ‖v‖ • unitVecDeg (γ - 90 + 90) := by
    rw [sub_add_cancel, ← hγ]
    dsimp [u]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  conv_lhs => rw [hv]
  rw [inner_smul_left]
  simp only [RCLike.conj_to_real]
  rfl

private lemma ow_sector_decomp {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {f : OWForms} (hf : HasOrthantWidth f φ) :
    ∃ (α w : ℝ), φ ≤ w ∧ w ≤ 90 ∧
      ∀ t ∈ Set.Ioo α (α + w), ∀ t' ∈ Set.Ioo (α + w) (α + 180),
        ∃ T : OWRays, OWPaired f T ∧
          unitVecDeg t ∈ transversalSet T ∧
          -unitVecDeg t ∈ transversalSet T ∧
          unitVecDeg t' ∈ transversalSet T ∧
          -unitVecDeg t' ∈ transversalSet T := by
  obtain ⟨r₀, β₀, hr₀, hβ₀⟩ := ow_form_as_side (f 0) (hf.1.ne_zero 0)
  obtain ⟨r₁, β₁, hr₁, hβ₁⟩ := ow_form_as_side (f 1) (hf.1.ne_zero 1)
  let m : ℤ := ⌊(β₁ - β₀) / 180⌋
  let β₁' : ℝ := β₁ - 180 * (m : ℝ)
  have hm₁ : (m : ℝ) ≤ (β₁ - β₀) / 180 := Int.floor_le _
  have hm₂ : (β₁ - β₀) / 180 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have hβ₁_ge : β₀ ≤ β₁' := by dsimp [β₁']; linarith
  have hβ₁_lt : β₁' < β₀ + 180 := by dsimp [β₁']; linarith
  let b₁ : Bool := decide (m % 2 = 0)
  have hside₁ : ∀ t : ℝ, owSide β₁ (unitVecDeg t) = signVal b₁ * owSide β₁' (unitVecDeg t) := by
    intro t
    have hmeq : m = 2 * (m / 2) + m % 2 := by omega
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    have hshift : β₁ + 90 = (β₁' + 90 + 180 * ((m % 2 : ℤ) : ℝ)) + 360 * ((m / 2 : ℤ) : ℝ) := by
      have hm' : (m : ℝ) = 2 * ((m / 2 : ℤ) : ℝ) + ((m % 2 : ℤ) : ℝ) := by exact_mod_cast hmeq
      dsimp [β₁']
      linarith
    change inner ℝ (unitVecDeg (β₁ + 90)) (unitVecDeg t) =
      signVal b₁ * inner ℝ (unitVecDeg (β₁' + 90)) (unitVecDeg t)
    rw [hshift, ow_period]
    rcases hmod with h | h
    · simp [b₁, h, signVal]
    · simp only [b₁, h, one_ne_zero, decide_false, signVal, Bool.false_eq_true, ite_false,
        Int.cast_one, mul_one, ow_unit_neg, inner_neg_left, neg_one_mul]
  have hβ_ne : β₁' ≠ β₀ := by
    intro heq
    have hlin : f 1 = (r₁ * signVal b₁ / r₀) • f 0 := by
      ext x
      have hdeg0 : degToRad 0 = 0 := by simp [degToRad]
      have hx : x = x 0 • unitVecDeg 0 + x 1 • unitVecDeg 90 := by
        ext i
        fin_cases i <;> simp [unitVecDeg, hdeg0, degToRad_90]
      have hval : ∀ t : ℝ, f 1 (unitVecDeg t) = (r₁ * signVal b₁ / r₀) * f 0 (unitVecDeg t) := by
        intro t
        rw [hβ₁, hside₁, heq, hβ₀]
        field_simp [hr₀.ne']
      rw [hx, map_add, map_smul, map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul,
        hval 0, hval 90]
      simp only [smul_eq_mul]
      ring
    have hind := Fintype.linearIndependent_iff.mp hf.1
      ![-(r₁ * signVal b₁ / r₀), 1] (by
        rw [Fin.sum_univ_two]
        simp [hlin]) 1
    norm_num at hind
  have hβ₁_gt : β₀ < β₁' := lt_of_le_of_ne hβ₁_ge hβ_ne.symm
  have hs1_sq : signVal b₁ * signVal b₁ = 1 := by cases b₁ <;> simp [signVal]
  have hs1_neg : signVal (!b₁) * signVal b₁ = -1 := by cases b₁ <;> simp [signVal]
  have harc1 : ∀ t ∈ Set.Ioo β₀ β₁', unitVecDeg t ∈ openOrthant f ![true, !b₁] := by
    intro t ⟨ht1, ht2⟩ i
    fin_cases i
    · change 0 < signVal true * f 0 (unitVecDeg t)
      rw [hβ₀]
      have hp := ow_side_pos (a := β₀) (t := t) ht1 (by linarith)
      simp [signVal]
      positivity
    · change 0 < signVal (!b₁) * f 1 (unitVecDeg t)
      rw [hβ₁, hside₁]
      have hn := ow_side_neg (a := β₁') (t := t) (by linarith) ht2
      have : signVal (!b₁) * (r₁ * (signVal b₁ * owSide β₁' (unitVecDeg t))) =
          r₁ * (-(owSide β₁' (unitVecDeg t))) := by
        calc _ = r₁ * ((signVal (!b₁) * signVal b₁) * owSide β₁' (unitVecDeg t)) := by ring
          _ = r₁ * (-(owSide β₁' (unitVecDeg t))) := by rw [hs1_neg]; ring
      rw [this]
      exact mul_pos hr₁ (by linarith)
  have harc2 : ∀ t ∈ Set.Ioo β₁' (β₀ + 180), unitVecDeg t ∈ openOrthant f ![true, b₁] := by
    intro t ⟨ht1, ht2⟩ i
    fin_cases i
    · change 0 < signVal true * f 0 (unitVecDeg t)
      rw [hβ₀]
      have hp := ow_side_pos (a := β₀) (t := t) (by linarith) ht2
      simp [signVal]
      positivity
    · change 0 < signVal b₁ * f 1 (unitVecDeg t)
      rw [hβ₁, hside₁]
      have hp := ow_side_pos (a := β₁') (t := t) ht1 (by linarith)
      have : signVal b₁ * (r₁ * (signVal b₁ * owSide β₁' (unitVecDeg t))) =
          r₁ * owSide β₁' (unitVecDeg t) := by
        calc _ = r₁ * ((signVal b₁ * signVal b₁) * owSide β₁' (unitVecDeg t)) := by ring
          _ = r₁ * owSide β₁' (unitVecDeg t) := by rw [hs1_sq]; ring
      rw [this]
      exact mul_pos hr₁ hp
  have hw1 : φ ≤ β₁' - β₀ := by
    obtain ⟨a, ha⟩ := hf.2 ![true, !b₁]
    let k : ℤ := ⌊(a - β₀) / 360⌋
    let a' : ℝ := a - 360 * (k : ℝ)
    have hk₁ : (k : ℝ) ≤ (a - β₀) / 360 := Int.floor_le _
    have hk₂ : (a - β₀) / 360 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have ha'₁ : β₀ ≤ a' := by dsimp [a']; linarith
    have ha'₂ : a' < β₀ + 360 := by dsimp [a']; linarith
    have hmem : ∀ t ∈ Set.Ioo a' (a' + φ),
        0 < owSide β₀ (unitVecDeg t) ∧ owSide β₁' (unitVecDeg t) < 0 := by
      intro t ⟨ht1, ht2⟩
      have hv : unitVecDeg t ∈ openOrthant f ![true, !b₁] := by
        have ht' : unitVecDeg (t + 360 * (k : ℝ)) ∈ openOrthant f ![true, !b₁] :=
          ha ⟨t + 360 * (k : ℝ), ⟨by dsimp [a'] at ht1; linarith, by dsimp [a'] at ht2; linarith⟩, rfl⟩
        rwa [ow_period] at ht'
      have h0 : 0 < f 0 (unitVecDeg t) := by simpa [signVal] using hv 0
      have h1 : 0 < signVal (!b₁) * f 1 (unitVecDeg t) := hv 1
      rw [hβ₀] at h0
      rw [hβ₁, hside₁] at h1
      have h1' : 0 < r₁ * (-(owSide β₁' (unitVecDeg t))) := by
        calc _ < signVal (!b₁) * (r₁ * (signVal b₁ * owSide β₁' (unitVecDeg t))) := h1
          _ = r₁ * ((signVal (!b₁) * signVal b₁) * owSide β₁' (unitVecDeg t)) := by ring
          _ = r₁ * (-(owSide β₁' (unitVecDeg t))) := by rw [hs1_neg]; ring
      exact ⟨pos_of_mul_pos_right h0 hr₀.le, by linarith [pos_of_mul_pos_right h1' hr₁.le]⟩
    have ha'_lt : a' < β₁' := by
      by_contra! hge
      let t := a' + min (φ / 2) ((β₀ + 360 - a') / 2)
      have hmin_pos : 0 < min (φ / 2) ((β₀ + 360 - a') / 2) := lt_min (by linarith) (by linarith)
      have ht_in : t ∈ Set.Ioo a' (a' + φ) :=
        ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [min_le_left (φ / 2) ((β₀ + 360 - a') / 2)]⟩
      have ht_lt : t < β₀ + 360 := by
        dsimp [t]; linarith [min_le_right (φ / 2) ((β₀ + 360 - a') / 2)]
      obtain ⟨h0, h1⟩ := hmem t ht_in
      rcases lt_trichotomy t (β₀ + 180) with hlt | heq | hgt
      · have := ow_side_pos (a := β₁') (t := t) (by dsimp [t]; linarith) (by linarith)
        linarith
      · have : owSide β₀ (unitVecDeg t) = 0 := by
          rw [heq, ow_unit_neg, map_neg, ow_side_self, neg_zero]
        linarith
      · have := ow_side_neg (a := β₀) (t := t - 360) (by linarith) (by linarith)
        have hper : unitVecDeg (t - 360) = unitVecDeg t := by
          simpa using (ow_period (t - 360) 1).symm
        rw [hper] at this
        linarith
    have ha'_le : a' + φ ≤ β₁' := by
      by_contra! hgt
      have ⟨_, h1⟩ := hmem β₁' ⟨ha'_lt, hgt⟩
      rw [ow_side_self] at h1
      linarith
    linarith
  have hw2 : φ ≤ (β₀ + 180) - β₁' := by
    obtain ⟨a, ha⟩ := hf.2 ![true, b₁]
    let k : ℤ := ⌊(a - β₁') / 360⌋
    let a' : ℝ := a - 360 * (k : ℝ)
    have hk₁ : (k : ℝ) ≤ (a - β₁') / 360 := Int.floor_le _
    have hk₂ : (a - β₁') / 360 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have ha'₁ : β₁' ≤ a' := by dsimp [a']; linarith
    have ha'₂ : a' < β₁' + 360 := by dsimp [a']; linarith
    have hmem : ∀ t ∈ Set.Ioo a' (a' + φ),
        0 < owSide β₀ (unitVecDeg t) ∧ 0 < owSide β₁' (unitVecDeg t) := by
      intro t ⟨ht1, ht2⟩
      have hv : unitVecDeg t ∈ openOrthant f ![true, b₁] := by
        have ht' : unitVecDeg (t + 360 * (k : ℝ)) ∈ openOrthant f ![true, b₁] :=
          ha ⟨t + 360 * (k : ℝ), ⟨by dsimp [a'] at ht1; linarith, by dsimp [a'] at ht2; linarith⟩, rfl⟩
        rwa [ow_period] at ht'
      have h0 : 0 < f 0 (unitVecDeg t) := by simpa [signVal] using hv 0
      have h1 : 0 < signVal b₁ * f 1 (unitVecDeg t) := hv 1
      rw [hβ₀] at h0
      rw [hβ₁, hside₁] at h1
      have h1' : 0 < r₁ * owSide β₁' (unitVecDeg t) := by
        calc _ < signVal b₁ * (r₁ * (signVal b₁ * owSide β₁' (unitVecDeg t))) := h1
          _ = r₁ * ((signVal b₁ * signVal b₁) * owSide β₁' (unitVecDeg t)) := by ring
          _ = r₁ * owSide β₁' (unitVecDeg t) := by rw [hs1_sq]; ring
      exact ⟨pos_of_mul_pos_right h0 hr₀.le, pos_of_mul_pos_right h1' hr₁.le⟩
    have ha'_lt : a' < β₀ + 180 := by
      by_contra! hge
      let t := a' + min (φ / 2) ((β₁' + 360 - a') / 2)
      have hmin_pos : 0 < min (φ / 2) ((β₁' + 360 - a') / 2) := lt_min (by linarith) (by linarith)
      have ht_in : t ∈ Set.Ioo a' (a' + φ) :=
        ⟨by dsimp [t]; linarith, by dsimp [t]; linarith [min_le_left (φ / 2) ((β₁' + 360 - a') / 2)]⟩
      have ht_lt : t < β₁' + 360 := by
        dsimp [t]; linarith [min_le_right (φ / 2) ((β₁' + 360 - a') / 2)]
      obtain ⟨h0, h1⟩ := hmem t ht_in
      rcases lt_trichotomy t (β₀ + 360) with hlt | heq | hgt
      · have := ow_side_neg (a := β₀) (t := t - 360) (by dsimp [t]; linarith) (by linarith)
        have hper : unitVecDeg (t - 360) = unitVecDeg t := by
          simpa using (ow_period (t - 360) 1).symm
        rw [hper] at this
        linarith
      · have : owSide β₀ (unitVecDeg t) = 0 := by
          rw [heq, show β₀ + 360 = β₀ + 360 * ((1 : ℤ) : ℝ) by norm_num, ow_period, ow_side_self]
        linarith
      · have := ow_side_neg (a := β₁') (t := t - 360) (by linarith) (by linarith)
        have hper : unitVecDeg (t - 360) = unitVecDeg t := by
          simpa using (ow_period (t - 360) 1).symm
        rw [hper] at this
        linarith
    have ha'_le : a' + φ ≤ β₀ + 180 := by
      by_contra! hgt
      have ⟨h0, _⟩ := hmem (β₀ + 180) ⟨ha'_lt, hgt⟩
      rw [ow_unit_neg, map_neg, ow_side_self, neg_zero] at h0
      linarith
    linarith
  by_cases hle : β₁' - β₀ ≤ 90
  · refine ⟨β₀, β₁' - β₀, hw1, hle, ?_⟩
    intro t ht t' ht'
    rw [add_sub_cancel] at ht ht'
    have hnot : (!(!b₁)) = b₁ := Bool.not_not b₁
    exact ow_two_pairs (b := !b₁) (unitVecDeg_norm t) (unitVecDeg_norm t')
      (harc1 t ht) (by simpa [hnot] using harc2 t' ht')
  · refine ⟨β₁', (β₀ + 180) - β₁', hw2, by linarith, ?_⟩
    intro t ht t' ht'
    rw [add_sub_cancel] at ht ht'
    have ht'_neg : -unitVecDeg t' ∈ openOrthant f ![true, !b₁] := by
      have hsub : unitVecDeg (t' - 180) ∈ openOrthant f ![true, !b₁] :=
        harc1 (t' - 180) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have he : -unitVecDeg t' = unitVecDeg (t' - 180) := by
        have := ow_unit_neg (t' - 180)
        rw [sub_add_cancel] at this
        rw [this, neg_neg]
      rwa [he]
    obtain ⟨T, hT, h1, h2, h3, h4⟩ :=
      ow_two_pairs (b := b₁) (unitVecDeg_norm t) (by rw [norm_neg]; exact unitVecDeg_norm t')
        (harc2 t ht) ht'_neg
    rw [neg_neg] at h4
    exact ⟨T, hT, h1, h2, h4, h3⟩

private lemma ow_half_period_mem {L : Finset (Euc 2)} {x : ℝ}
    (hpos : unitVecDeg x ∈ L) (hneg : -unitVecDeg x ∈ L) (z : ℤ) :
    unitVecDeg (x + 180 * (z : ℝ)) ∈ L := by
  have he : z = 2 * (z / 2) + z % 2 := by omega
  have he' : (z : ℝ) = 2 * ((z / 2 : ℤ) : ℝ) + ((z % 2 : ℤ) : ℝ) := by exact_mod_cast he
  rw [show x + 180 * (z : ℝ) = (x + 180 * ((z % 2 : ℤ) : ℝ)) + 360 * ((z / 2 : ℤ) : ℝ) by linarith,
    ow_period]
  have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases hmod with h | h
  · simpa [h] using hpos
  · rw [h, Int.cast_one, mul_one, ow_unit_neg]
    exact hneg

private lemma ow_tilted_gap {L M : Finset (Euc 2)} {θ₀ p₁ p₂ δ : ℝ}
    (hδ : 0 < δ) (hδ90 : δ < 90)
    (hL₁ : ∀ z : ℤ, unitVecDeg (θ₀ + p₁ + 180 * (z : ℝ)) ∈ L)
    (hL₂ : ∀ z : ℤ, unitVecDeg (θ₀ + p₁ + 90 + δ + 180 * (z : ℝ)) ∈ L)
    (hM₁ : ∀ z : ℤ, unitVecDeg (θ₀ + p₂ + 180 * (z : ℝ)) ∈ M)
    (hM₂ : ∀ z : ℤ, unitVecDeg (θ₀ + p₂ + 90 + δ + 180 * (z : ℝ)) ∈ M)
    (hsep : ∀ z : ℤ, 2 * δ ≤ |p₁ - p₂ - 180 * (z : ℝ)|) :
    circularGapDeg (L ∪ M) ≤ 90 - δ := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨x, ⟨hx, hx'⟩, _⟩
    linarith
  · rintro b ⟨_, _, a, ha⟩
    let a' := a - θ₀
    let z : ℤ := ⌊(a' - p₁) / 180⌋
    let w : ℤ := ⌊(a' - p₂) / 180⌋
    have hz : (z : ℝ) ≤ (a' - p₁) / 180 := Int.floor_le _
    have hz' : (a' - p₁) / 180 < (z : ℝ) + 1 := Int.lt_floor_add_one _
    have hw : (w : ℝ) ≤ (a' - p₂) / 180 := Int.floor_le _
    have hw' : (a' - p₂) / 180 < (w : ℝ) + 1 := Int.lt_floor_add_one _
    have haL1 : a' + b ≤ p₁ + 180 * ((z + 1 : ℤ) : ℝ) := by
      by_contra! h
      have hm : unitVecDeg (θ₀ + p₁ + 180 * ((z + 1 : ℤ) : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inl (hL₁ (z + 1)))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> dsimp [a'] at hz' h ⊢ <;> push_cast at h ⊢ <;> linarith
    have haM1 : a' + b ≤ p₂ + 180 * ((w + 1 : ℤ) : ℝ) := by
      by_contra! h
      have hm : unitVecDeg (θ₀ + p₂ + 180 * ((w + 1 : ℤ) : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inr (hM₁ (w + 1)))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> dsimp [a'] at hw' h ⊢ <;> push_cast at h ⊢ <;> linarith
    by_cases h1 : p₁ + 90 + δ + 180 * (z : ℝ) ≤ a'
    · push_cast at haL1
      linarith
    by_cases h2 : p₂ + 90 + δ + 180 * (w : ℝ) ≤ a'
    · push_cast at haM1
      linarith
    push_neg at h1 h2
    have haL2 : a' + b ≤ p₁ + 90 + δ + 180 * (z : ℝ) := by
      by_contra! h
      have hm : unitVecDeg (θ₀ + p₁ + 90 + δ + 180 * (z : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inl (hL₂ z))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> dsimp [a'] at h1 h ⊢ <;> linarith
    have haM2 : a' + b ≤ p₂ + 90 + δ + 180 * (w : ℝ) := by
      by_contra! h
      have hm : unitVecDeg (θ₀ + p₂ + 90 + δ + 180 * (w : ℝ)) ∈ L ∪ M :=
        Finset.mem_union.mpr (Or.inr (hM₂ w))
      apply Set.disjoint_left.mp ha hm
      refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> dsimp [a'] at h2 h ⊢ <;> linarith
    have hd := hsep (w - z)
    rw [show p₁ - p₂ - 180 * ((w - z : ℤ) : ℝ) =
      (p₁ + 180 * (z : ℝ)) - (p₂ + 180 * (w : ℝ)) by push_cast; ring] at hd
    rw [le_abs] at hd
    rcases hd with hd | hd <;> linarith

private lemma ow_tilted_rays {f : OWForms} {α w s θ₀ s' ψ δ y : ℝ} {k : ℤ} {j : Bool}
    (hsec : ∀ t ∈ Set.Ioo α (α + w), ∀ t' ∈ Set.Ioo (α + w) (α + 180),
      ∃ T : OWRays, OWPaired f T ∧
        unitVecDeg t ∈ transversalSet T ∧ -unitVecDeg t ∈ transversalSet T ∧
        unitVecDeg t' ∈ transversalSet T ∧ -unitVecDeg t' ∈ transversalSet T)
    (hδ : 0 < δ) (hw : w < 90 - δ)
    (hs1 : α < s) (hs2 : s + ψ < α + w) (hseq : s = θ₀ + 90 * (k : ℝ) + s')
    (hy : if j = decide (k % 2 ≠ 0) then s' ≤ y ∧ y ≤ s' + ψ
          else s' - δ ≤ y ∧ y ≤ s' + ψ - δ) :
    ∃ T : OWRays, OWPaired f T ∧
      (∀ z : ℤ, unitVecDeg (θ₀ + ((if j then (90 : ℝ) else 0) + y) + 180 * (z : ℝ)) ∈ transversalSet T) ∧
      (∀ z : ℤ, unitVecDeg (θ₀ + ((if j then (90 : ℝ) else 0) + y) + 90 + δ + 180 * (z : ℝ)) ∈ transversalSet T) := by
  let b : Bool := decide (k % 2 ≠ 0)
  have hk_eq : k = 2 * (k / 2) + k % 2 := by omega
  have hk_mod : k % 2 = 0 ∨ k % 2 = 1 := by omega
  let m : ℤ := k / 2
  have hk_real : (90 : ℝ) * (k : ℝ) = (if b then (90 : ℝ) else 0) + 180 * (m : ℝ) := by
    have hkr : (k : ℝ) = 2 * (m : ℝ) + ((k % 2 : ℤ) : ℝ) := by exact_mod_cast hk_eq
    rcases hk_mod with h | h <;> simp [b, h, hkr] <;> ring
  by_cases hjb : j = b
  · rw [if_pos hjb] at hy
    let t := θ₀ + 90 * (k : ℝ) + y
    let t' := t + 90 + δ
    have ht : t ∈ Set.Ioo α (α + w) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ht' : t' ∈ Set.Ioo (α + w) (α + 180) :=
      ⟨by dsimp [t']; linarith [ht.1], by dsimp [t']; linarith [ht.2]⟩
    obtain ⟨T, hT, h1, h2, h3, h4⟩ := hsec t ht t' ht'
    refine ⟨T, hT, ?_, ?_⟩
    · intro z
      have he : θ₀ + ((if j then (90 : ℝ) else 0) + y) + 180 * (z : ℝ) =
          t + 180 * ((z - m : ℤ) : ℝ) := by
        rw [hjb]; dsimp [t]; push_cast; linarith
      rw [he]
      exact ow_half_period_mem h1 h2 (z - m)
    · intro z
      have he : θ₀ + ((if j then (90 : ℝ) else 0) + y) + 90 + δ + 180 * (z : ℝ) =
          t' + 180 * ((z - m : ℤ) : ℝ) := by
        rw [hjb]; dsimp [t', t]; push_cast; linarith
      rw [he]
      exact ow_half_period_mem h3 h4 (z - m)
  · rw [if_neg hjb] at hy
    let t := θ₀ + 90 * (k : ℝ) + y + δ
    let t' := θ₀ + 90 * (k : ℝ) + y + 90
    have ht : t ∈ Set.Ioo α (α + w) := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
    have ht' : t' ∈ Set.Ioo (α + w) (α + 180) :=
      ⟨by dsimp [t']; linarith [ht.1], by dsimp [t']; linarith [ht.2]⟩
    obtain ⟨T, hT, h1, h2, h3, h4⟩ := hsec t ht t' ht'
    refine ⟨T, hT, ?_, ?_⟩
    · intro z
      cases hb : b <;> cases hj : j
      · exact (hjb (by rw [hb, hj])).elim
      · have he : θ₀ + ((if true then (90 : ℝ) else 0) + y) + 180 * (z : ℝ) =
            t' + 180 * ((z - m : ℤ) : ℝ) := by
          simp only [hb, Bool.false_eq_true, ite_false, zero_add] at hk_real
          dsimp [t']; push_cast; linarith
        rw [he]; exact ow_half_period_mem h3 h4 (z - m)
      · have he : θ₀ + ((if false then (90 : ℝ) else 0) + y) + 180 * (z : ℝ) =
            t' + 180 * ((z - m - 1 : ℤ) : ℝ) := by
          simp only [hb, ite_true] at hk_real
          dsimp [t']; push_cast; linarith
        rw [he]; exact ow_half_period_mem h3 h4 (z - m - 1)
      · exact (hjb (by rw [hb, hj])).elim
    · intro z
      cases hb : b <;> cases hj : j
      · exact (hjb (by rw [hb, hj])).elim
      · have he : θ₀ + ((if true then (90 : ℝ) else 0) + y) + 90 + δ + 180 * (z : ℝ) =
            t + 180 * ((z - m + 1 : ℤ) : ℝ) := by
          simp only [hb, Bool.false_eq_true, ite_false, zero_add] at hk_real
          dsimp [t]; push_cast; linarith
        rw [he]; exact ow_half_period_mem h1 h2 (z - m + 1)
      · have he : θ₀ + ((if false then (90 : ℝ) else 0) + y) + 90 + δ + 180 * (z : ℝ) =
            t + 180 * ((z - m : ℤ) : ℝ) := by
          simp only [hb, ite_true] at hk_real
          dsimp [t]; push_cast; linarith
        rw [he]; exact ow_half_period_mem h1 h2 (z - m)
      · exact (hjb (by rw [hb, hj])).elim

private lemma ow_two_row_grid_sep {m : ℕ} (hm : 1 ≤ m) {τ₀ τ₁ ρ δ : ℝ}
    (hδ : 0 < δ) (hτ : |τ₁ - τ₀| ≤ ρ) (hfit : 2 * (m : ℝ) * δ + ρ < 90)
    (a b : Bool × Fin m) (hab : a ≠ b) (z : ℤ) :
    2 * δ ≤ |((if a.1 then 90 + τ₁ else τ₀) + 2 * (a.2.val : ℝ) * δ) -
      ((if b.1 then 90 + τ₁ else τ₀) + 2 * (b.2.val : ℝ) * δ) - 180 * (z : ℝ)| := by
  have ha_le : (a.2.val : ℝ) ≤ (m : ℝ) - 1 := by
    have : a.2.val + 1 ≤ m := a.2.isLt
    exact_mod_cast (show (a.2.val : ℤ) ≤ (m : ℤ) - 1 by omega)
  have hb_le : (b.2.val : ℝ) ≤ (m : ℝ) - 1 := by
    have : b.2.val + 1 ≤ m := b.2.isLt
    exact_mod_cast (show (b.2.val : ℤ) ≤ (m : ℤ) - 1 by omega)
  have ha0 : (0 : ℝ) ≤ a.2.val := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ b.2.val := Nat.cast_nonneg _
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans hτ
  have hτ' := abs_le.mp hτ
  by_cases hrow : a.1 = b.1
  · have hne : a.2 ≠ b.2 := fun h => hab (Prod.ext hrow h)
    have hdiff : ((if a.1 then 90 + τ₁ else τ₀) + 2 * (a.2.val : ℝ) * δ) -
        ((if b.1 then 90 + τ₁ else τ₀) + 2 * (b.2.val : ℝ) * δ) =
        2 * ((a.2.val : ℝ) - (b.2.val : ℝ)) * δ := by
      rw [hrow]; ring
    rw [hdiff]
    have hstep : 1 ≤ |(a.2.val : ℝ) - (b.2.val : ℝ)| := by
      have : a.2.val ≠ b.2.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne this with h | h
      · have h' : (a.2.val : ℝ) + 1 ≤ b.2.val := by exact_mod_cast (show a.2.val + 1 ≤ b.2.val by omega)
        rw [abs_of_neg (by linarith)]; linarith
      · have h' : (b.2.val : ℝ) + 1 ≤ a.2.val := by exact_mod_cast (show b.2.val + 1 ≤ a.2.val by omega)
        rw [abs_of_pos (by linarith)]; linarith
    have hub : |(a.2.val : ℝ) - (b.2.val : ℝ)| ≤ (m : ℝ) - 1 := by
      rw [abs_le]; constructor <;> linarith
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      have h1 : -((m : ℝ) - 1) ≤ (a.2.val : ℝ) - (b.2.val : ℝ) := (abs_le.mp hub).1
      have : 2 * ((a.2.val : ℝ) - (b.2.val : ℝ)) * δ - 180 * (z : ℝ) ≥ 2 * δ := by nlinarith
      exact this.trans (le_abs_self _)
    · simp only [Int.cast_zero, mul_zero, sub_zero]
      rw [show 2 * ((a.2.val : ℝ) - (b.2.val : ℝ)) * δ = (2 * δ) * ((a.2.val : ℝ) - (b.2.val : ℝ)) by ring,
        abs_mul, abs_of_pos (by positivity)]
      nlinarith
    · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      have h2 : (a.2.val : ℝ) - (b.2.val : ℝ) ≤ (m : ℝ) - 1 := (abs_le.mp hub).2
      have : 2 * δ ≤ -(2 * ((a.2.val : ℝ) - (b.2.val : ℝ)) * δ - 180 * (z : ℝ)) := by nlinarith
      exact this.trans (neg_le_abs _)
  · cases ha1 : a.1 <;> cases hb1 : b.1
    · exact (hrow (by rw [ha1, hb1])).elim
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      let D := 90 + (τ₁ - τ₀) + 2 * ((b.2.val : ℝ) - (a.2.val : ℝ)) * δ
      have hD_lo : 2 * δ < D := by dsimp [D]; nlinarith
      have hD_hi : D < 180 - 2 * δ := by dsimp [D]; nlinarith
      have hrew : τ₀ + 2 * (a.2.val : ℝ) * δ - (90 + τ₁ + 2 * (b.2.val : ℝ) * δ) - 180 * (z : ℝ) =
          -(D + 180 * (z : ℝ)) := by dsimp [D]; ring
      rw [hrew, abs_neg]
      rcases le_or_gt 0 z with hz | hz
      · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
        exact (by linarith : 2 * δ ≤ D + 180 * (z : ℝ)).trans (le_abs_self _)
      · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
        exact (by linarith : 2 * δ ≤ -(D + 180 * (z : ℝ))).trans (neg_le_abs _)
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      let D := 90 + (τ₁ - τ₀) + 2 * ((a.2.val : ℝ) - (b.2.val : ℝ)) * δ
      have hD_lo : 2 * δ < D := by dsimp [D]; nlinarith
      have hD_hi : D < 180 - 2 * δ := by dsimp [D]; nlinarith
      have hrew : 90 + τ₁ + 2 * (a.2.val : ℝ) * δ - (τ₀ + 2 * (b.2.val : ℝ) * δ) - 180 * (z : ℝ) =
          D - 180 * (z : ℝ) := by dsimp [D]; ring
      rw [hrew]
      rcases le_or_gt z 0 with hz | hz
      · have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast hz
        exact (by linarith : 2 * δ ≤ D - 180 * (z : ℝ)).trans (le_abs_self _)
      · have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
        exact (by linarith : 2 * δ ≤ -(D - 180 * (z : ℝ))).trans (neg_le_abs _)
    · exact (hrow (by rw [ha1, hb1])).elim

private lemma ow_two_row_placement_le {q m : ℕ} (hqm : q = 2 * m) (hm : 1 ≤ m)
    {δ ψ ρ : ℝ} (hδ : 0 < δ) (hψ : 0 < ψ) (hρ : 0 < ρ)
    (hρ_eq : ρ = (2 * (m : ℝ) - 1) * δ - ψ) (hρδ : ρ < δ)
    (b : Fin q → Bool) (s' : Fin q → ℝ)
    (hs0 : ∀ u, 0 ≤ s' u) (hsρ : ∀ u, s' u < ρ) (hmin : ∃ u_min, s' u_min = 0)
    (hcnt : (Finset.univ.filter (fun u => b u = true)).card ≤
            (Finset.univ.filter (fun u => b u = false)).card) :
    ∃ (τ₀ τ₁ : ℝ) (assign : Fin q ≃ Bool × Fin m),
      |τ₁ - τ₀| ≤ ρ ∧
      ∀ u : Fin q,
        let y := (if (assign u).1 then τ₁ else τ₀) + 2 * ((assign u).2.val : ℝ) * δ
        if (assign u).1 = b u then s' u ≤ y ∧ y ≤ s' u + ψ
        else s' u - δ ≤ y ∧ y ≤ s' u + ψ - δ := by
  let S0 := Finset.univ.filter (fun u : Fin q => b u = false)
  let S1 := Finset.univ.filter (fun u : Fin q => b u = true)
  have hcnt_S : S1.card ≤ S0.card := hcnt
  have hsum : S0.card + S1.card = 2 * m := by
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_filter]
      intro u _ h0 h1; rw [h0] at h1; cases h1
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext u; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases b u <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin, hqm]
  have hcard_eq : Fintype.card (Fin q) = Fintype.card (Bool × Fin m) := by
    simp [Fintype.card_prod]; omega
  let e₀ : Fin q ≃ Bool × Fin m := Fintype.equivOfCardEq hcard_eq
  have hm_pos : 0 < m := by omega
  let k0 : Fin m := ⟨0, hm_pos⟩
  let kl : Fin m := ⟨m - 1, by omega⟩
  have hkl_val : (kl.val : ℝ) = (m : ℝ) - 1 := by
    dsimp [kl]; rw [Nat.cast_sub hm, Nat.cast_one]
  by_cases h1_zero : S1.card = 0
  · -- Subcase 2: all labels are false
    have hbf : ∀ u : Fin q, b u = false := by
      intro u
      cases hu : b u
      · rfl
      · have : u ∈ S1 := by simp [S1, hu]
        have := Finset.card_pos.mpr ⟨u, this⟩
        omega
    obtain ⟨u_min, humin⟩ := hmin
    let e₁ : Fin q ≃ Bool × Fin m := e₀.trans (Equiv.swap (e₀ u_min) (false, k0))
    have he1_min : e₁ u_min = (false, k0) := by simp [e₁]
    let R1 := Finset.univ.filter (fun u : Fin q => (e₁ u).1 = true)
    have hR1ne : R1.Nonempty := ⟨e₁.symm (true, k0), by simp [R1]⟩
    obtain ⟨u_max, hu_max_mem, hu_max⟩ := Finset.exists_max_image R1 s' hR1ne
    have he1_max_fst : (e₁ u_max).1 = true := (Finset.mem_filter.mp hu_max_mem).2
    let assign : Fin q ≃ Bool × Fin m := e₁.trans (Equiv.swap (e₁ u_max) (true, kl))
    have hassign_fst : ∀ u, (assign u).1 = (e₁ u).1 := by
      intro u
      dsimp [assign]
      by_cases h1 : e₁ u = e₁ u_max
      · rw [h1, Equiv.swap_apply_left]; exact he1_max_fst.symm
      · by_cases h2 : e₁ u = (true, kl)
        · rw [h2, Equiv.swap_apply_right]; exact he1_max_fst
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hassign_min : assign u_min = (false, k0) := by
      dsimp [assign]
      rw [he1_min, Equiv.swap_apply_of_ne_of_ne]
      · intro h; have := congrArg Prod.fst h; simp [he1_max_fst] at this
      · intro h; have := congrArg Prod.fst h; simp at this
    have hassign_max : assign u_max = (true, kl) := by simp [assign]
    refine ⟨0, s' u_max - ρ, assign, ?_, ?_⟩
    · rw [sub_zero, abs_of_neg (by linarith [hsρ u_max])]
      linarith [hs0 u_max]
    · intro u
      rw [hbf u]
      cases hj : (assign u).1
      · simp only [Bool.false_eq_true, ite_false, ite_true, zero_add]
        by_cases hk : (assign u).2 = k0
        · have hu_eq : u = u_min := assign.injective (by rw [hassign_min]; exact Prod.ext hj hk)
          subst hu_eq
          simp only [hk, k0, Nat.cast_zero, mul_zero, zero_mul, humin]
          exact ⟨le_rfl, by linarith⟩
        · have hk1 : (1 : ℝ) ≤ (assign u).2.val := by
            have : (assign u).2.val ≠ 0 := fun h => hk (Fin.ext h)
            exact_mod_cast (show 1 ≤ (assign u).2.val by omega)
          have hkle : ((assign u).2.val : ℝ) ≤ (m : ℝ) - 1 := by
            have := (assign u).2.isLt
            exact_mod_cast (show ((assign u).2.val : ℤ) ≤ (m : ℤ) - 1 by omega)
          exact ⟨by nlinarith [hsρ u], by nlinarith [hs0 u]⟩
      · simp only [Bool.true_eq_false, ite_true, ite_false]
        have hu_R1 : u ∈ R1 := by
          simp only [R1, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hassign_fst, hj]
        have hle_max : s' u ≤ s' u_max := hu_max u hu_R1
        by_cases hk : (assign u).2 = kl
        · have hu_eq : u = u_max := assign.injective (by rw [hassign_max]; exact Prod.ext hj hk)
          subst hu_eq
          rw [hk, hkl_val]
          constructor <;> linarith
        · have hkle : ((assign u).2.val : ℝ) ≤ (m : ℝ) - 2 := by
            have hlt := (assign u).2.isLt
            have hne : (assign u).2.val ≠ m - 1 := fun h => hk (Fin.ext h)
            exact_mod_cast (show ((assign u).2.val : ℤ) ≤ (m : ℤ) - 2 by omega)
          have hk0 : (0 : ℝ) ≤ (assign u).2.val := Nat.cast_nonneg _
          exact ⟨by nlinarith, by nlinarith [hs0 u, hsρ u_max]⟩
  · by_cases h1_one : S1.card = 1
    · obtain ⟨u₁, hu₁_eq⟩ := Finset.card_eq_one.mp h1_one
      have hu₁_mem : u₁ ∈ S1 := by rw [hu₁_eq]; exact Finset.mem_singleton_self u₁
      have hbu1 : b u₁ = true := (Finset.mem_filter.mp hu₁_mem).2
      have hbo : ∀ u, u ≠ u₁ → b u = false := by
        intro u hne
        cases hu : b u
        · rfl
        · have : u ∈ S1 := by simp [S1, hu]
          rw [hu₁_eq, Finset.mem_singleton] at this
          exact (hne this).elim
      by_cases hm1 : m = 1
      · -- Subcase 1: q = 2, one of each label
        have hS0_one : S0.card = 1 := by omega
        obtain ⟨u₀, hu₀_eq⟩ := Finset.card_eq_one.mp hS0_one
        have hu₀_mem : u₀ ∈ S0 := by rw [hu₀_eq]; exact Finset.mem_singleton_self u₀
        have hbu0 : b u₀ = false := (Finset.mem_filter.mp hu₀_mem).2
        have hu01 : u₀ ≠ u₁ := by intro h; rw [h, hbu1] at hbu0; cases hbu0
        let e₁ : Fin q ≃ Bool × Fin m := e₀.trans (Equiv.swap (e₀ u₀) (false, k0))
        have he1_0 : e₁ u₀ = (false, k0) := by simp [e₁]
        have he1_1 : e₁ u₁ = (true, k0) := by
          have hne : e₁ u₁ ≠ (false, k0) := by rw [← he1_0]; exact e₁.injective.ne hu01.symm
          have hk_eq : (e₁ u₁).2 = k0 := by apply Fin.ext; have := (e₁ u₁).2.isLt; dsimp [k0]; omega
          cases hf1 : (e₁ u₁).1
          · exact (hne (Prod.ext hf1 hk_eq)).elim
          · exact Prod.ext hf1 hk_eq
        refine ⟨s' u₀, s' u₁, e₁, ?_, ?_⟩
        · rw [abs_le]; constructor <;> linarith [hs0 u₀, hs0 u₁, hsρ u₀, hsρ u₁]
        · intro u
          have hu_cases : u = u₀ ∨ u = u₁ := by
            cases hu : b u
            · left; have : u ∈ S0 := by simp [S0, hu]
              rwa [hu₀_eq, Finset.mem_singleton] at this
            · right; have : u ∈ S1 := by simp [S1, hu]
              rwa [hu₁_eq, Finset.mem_singleton] at this
          rcases hu_cases with rfl | rfl
          · simp [he1_0, hbu0, k0]; exact hψ.le
          · simp [he1_1, hbu1, k0]; exact hψ.le
      · -- Subcase 3: m ≥ 2, S1.card = 1
        have hm2 : 2 ≤ m := by omega
        have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        let e₁ : Fin q ≃ Bool × Fin m := e₀.trans (Equiv.swap (e₀ u₁) (true, kl))
        have he1_1 : e₁ u₁ = (true, kl) := by simp [e₁]
        let R0 := Finset.univ.filter (fun u : Fin q => (e₁ u).1 = false)
        have hR0ne : R0.Nonempty := ⟨e₁.symm (false, k0), by simp [R0]⟩
        obtain ⟨u₀, hu₀_mem, hu₀⟩ := Finset.exists_min_image R0 s' hR0ne
        have he1_0_fst : (e₁ u₀).1 = false := (Finset.mem_filter.mp hu₀_mem).2
        let assign : Fin q ≃ Bool × Fin m := e₁.trans (Equiv.swap (e₁ u₀) (false, k0))
        have hassign_fst : ∀ u, (assign u).1 = (e₁ u).1 := by
          intro u
          dsimp [assign]
          by_cases h1 : e₁ u = e₁ u₀
          · rw [h1, Equiv.swap_apply_left]; exact he1_0_fst.symm
          · by_cases h2 : e₁ u = (false, k0)
            · rw [h2, Equiv.swap_apply_right]; exact he1_0_fst
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hassign_0 : assign u₀ = (false, k0) := by simp [assign]
        have hassign_1 : assign u₁ = (true, kl) := by
          dsimp [assign]
          rw [he1_1, Equiv.swap_apply_of_ne_of_ne]
          · intro h; have := congrArg Prod.fst h; simp [he1_0_fst] at this
          · intro h; have := congrArg Prod.fst h; simp at this
        refine ⟨s' u₀, 0, assign, ?_, ?_⟩
        · rw [zero_sub, abs_neg, abs_of_nonneg (hs0 u₀)]
          exact (hsρ u₀).le
        · intro u
          cases hj : (assign u).1
          · have hu_R0 : u ∈ R0 := by
              simp only [R0, Finset.mem_filter, Finset.mem_univ, true_and]
              rw [← hassign_fst, hj]
            have hne1 : u ≠ u₁ := by intro h; rw [h, hassign_1] at hj; cases hj
            rw [hbo u hne1]
            simp only [Bool.false_eq_true, ite_false, ite_true]
            by_cases hk : (assign u).2 = k0
            · have hu_eq : u = u₀ := assign.injective (by rw [hassign_0]; exact Prod.ext hj hk)
              subst hu_eq
              simp only [hk, k0, Nat.cast_zero, mul_zero, zero_mul, add_zero]
              exact ⟨le_rfl, by linarith⟩
            · have hk1 : (1 : ℝ) ≤ (assign u).2.val := by
                have : (assign u).2.val ≠ 0 := fun h => hk (Fin.ext h)
                exact_mod_cast (show 1 ≤ (assign u).2.val by omega)
              have hkle : ((assign u).2.val : ℝ) ≤ (m : ℝ) - 1 := by
                have := (assign u).2.isLt
                exact_mod_cast (show ((assign u).2.val : ℤ) ≤ (m : ℤ) - 1 by omega)
              have hmin_u : s' u₀ ≤ s' u := hu₀ u hu_R0
              exact ⟨by nlinarith [hs0 u₀, hsρ u], by nlinarith⟩
          · by_cases hu1 : u = u₁
            · subst u
              rw [hbu1, hassign_1]
              simp only [ite_true, zero_add, hkl_val]
              exact ⟨by nlinarith [hsρ u₁], by nlinarith [hs0 u₁]⟩
            · rw [hbo u hu1]
              simp only [Bool.true_eq_false, ite_true, ite_false, zero_add]
              have hk_ne : (assign u).2 ≠ kl := fun hk =>
                hu1 (assign.injective (by rw [hassign_1]; exact Prod.ext hj hk))
              have hkle : ((assign u).2.val : ℝ) ≤ (m : ℝ) - 2 := by
                have hlt := (assign u).2.isLt
                have hne : (assign u).2.val ≠ m - 1 := fun h => hk_ne (Fin.ext h)
                exact_mod_cast (show ((assign u).2.val : ℤ) ≤ (m : ℤ) - 2 by omega)
              have hk0 : (0 : ℝ) ≤ (assign u).2.val := Nat.cast_nonneg _
              exact ⟨by nlinarith [hsρ u], by nlinarith [hs0 u]⟩
    · -- Subcase 4: S1.card ≥ 2, S0.card ≥ 2, m ≥ 2
      have hS1_ge : 2 ≤ S1.card := by omega
      have hS0_ge : 2 ≤ S0.card := by omega
      have hm2 : 2 ≤ m := by omega
      have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hk0l : k0 ≠ kl := by intro h; have := congrArg Fin.val h; dsimp [k0, kl] at this; omega
      obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < S0.card)
      obtain ⟨c₀, hc₀, c₁, hc₁, hc01⟩ := Finset.one_lt_card.mp (by omega : 1 < S1.card)
      have hba₀ : b a₀ = false := (Finset.mem_filter.mp ha₀).2
      have hba₁ : b a₁ = false := (Finset.mem_filter.mp ha₁).2
      have hbc₀ : b c₀ = true := (Finset.mem_filter.mp hc₀).2
      have hbc₁ : b c₁ = true := (Finset.mem_filter.mp hc₁).2
      have hne_ac : ∀ x y, b x = false → b y = true → x ≠ y := by
        intro x y hx hy h; rw [h, hy] at hx; cases hx
      let e₁ : Fin q ≃ Bool × Fin m := e₀.trans (Equiv.swap (e₀ c₀) (false, k0))
      have he1_c0 : e₁ c₀ = (false, k0) := by simp [e₁]
      let e₂ : Fin q ≃ Bool × Fin m := e₁.trans (Equiv.swap (e₁ a₀) (false, kl))
      have he2_a0 : e₂ a₀ = (false, kl) := by simp [e₂]
      have he2_c0 : e₂ c₀ = (false, k0) := by
        dsimp [e₂]
        rw [he1_c0, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he1_c0]; exact e₁.injective.ne (hne_ac a₀ c₀ hba₀ hbc₀).symm
        · intro h; exact hk0l (congrArg Prod.snd h)
      let e₃ : Fin q ≃ Bool × Fin m := e₂.trans (Equiv.swap (e₂ a₁) (true, k0))
      have he3_a1 : e₃ a₁ = (true, k0) := by simp [e₃]
      have he3_c0 : e₃ c₀ = (false, k0) := by
        dsimp [e₃]
        rw [he2_c0, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he2_c0]; exact e₂.injective.ne (hne_ac a₁ c₀ hba₁ hbc₀).symm
        · intro h; have := congrArg Prod.fst h; simp at this
      have he3_a0 : e₃ a₀ = (false, kl) := by
        dsimp [e₃]
        rw [he2_a0, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he2_a0]; exact e₂.injective.ne ha01
        · intro h; have := congrArg Prod.fst h; simp at this
      let assign : Fin q ≃ Bool × Fin m := e₃.trans (Equiv.swap (e₃ c₁) (true, kl))
      have ha_c1 : assign c₁ = (true, kl) := by simp [assign]
      have ha_c0 : assign c₀ = (false, k0) := by
        dsimp [assign]
        rw [he3_c0, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he3_c0]; exact e₃.injective.ne hc01
        · intro h; have := congrArg Prod.fst h; simp at this
      have ha_a0 : assign a₀ = (false, kl) := by
        dsimp [assign]
        rw [he3_a0, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he3_a0]; exact e₃.injective.ne (hne_ac a₀ c₁ hba₀ hbc₁)
        · intro h; have := congrArg Prod.fst h; simp at this
      have ha_a1 : assign a₁ = (true, k0) := by
        dsimp [assign]
        rw [he3_a1, Equiv.swap_apply_of_ne_of_ne]
        · rw [← he3_a1]; exact e₃.injective.ne (hne_ac a₁ c₁ hba₁ hbc₁)
        · intro h; exact hk0l (congrArg Prod.snd h)
      refine ⟨0, 0, assign, by simp [hρ.le], ?_⟩
      intro u
      simp only [ite_self, zero_add]
      by_cases hk0 : (assign u).2 = k0
      · cases hj : (assign u).1
        · have hu : u = c₀ := assign.injective (by rw [ha_c0]; exact Prod.ext hj hk0)
          subst u
          simp only [hbc₀, Bool.false_eq_true, ite_false, hk0, k0,
            Nat.cast_zero, mul_zero, zero_mul]
          exact ⟨by nlinarith [hsρ c₀], by nlinarith [hs0 c₀]⟩
        · have hu : u = a₁ := assign.injective (by rw [ha_a1]; exact Prod.ext hj hk0)
          subst u
          simp only [hba₁, Bool.true_eq_false, ite_false, hk0, k0,
            Nat.cast_zero, mul_zero, zero_mul]
          exact ⟨by nlinarith [hsρ a₁], by nlinarith [hs0 a₁]⟩
      · by_cases hkl : (assign u).2 = kl
        · cases hj : (assign u).1
          · have hu : u = a₀ := assign.injective (by rw [ha_a0]; exact Prod.ext hj hkl)
            subst u
            simp only [hba₀, ite_true, hkl, hkl_val]
            exact ⟨by nlinarith [hsρ a₀], by nlinarith [hs0 a₀]⟩
          · have hu : u = c₁ := assign.injective (by rw [ha_c1]; exact Prod.ext hj hkl)
            subst u
            simp only [hbc₁, ite_true, hkl, hkl_val]
            exact ⟨by nlinarith [hsρ c₁], by nlinarith [hs0 c₁]⟩
        · have hk1 : (1 : ℝ) ≤ (assign u).2.val := by
            have : (assign u).2.val ≠ 0 := fun h => hk0 (Fin.ext h)
            exact_mod_cast (show 1 ≤ (assign u).2.val by omega)
          have hkle : ((assign u).2.val : ℝ) ≤ (m : ℝ) - 2 := by
            have hlt := (assign u).2.isLt
            have hne : (assign u).2.val ≠ m - 1 := fun h => hkl (Fin.ext h)
            exact_mod_cast (show ((assign u).2.val : ℤ) ≤ (m : ℤ) - 2 by omega)
          split_ifs
          · exact ⟨by nlinarith [hsρ u], by nlinarith [hs0 u]⟩
          · exact ⟨by nlinarith [hsρ u], by nlinarith [hs0 u]⟩

private lemma ow_two_row_placement {q m : ℕ} (hqm : q = 2 * m) (hm : 1 ≤ m)
    {δ ψ ρ : ℝ} (hδ : 0 < δ) (hψ : 0 < ψ) (hρ : 0 < ρ)
    (hρ_eq : ρ = (2 * (m : ℝ) - 1) * δ - ψ) (hρδ : ρ < δ)
    (b : Fin q → Bool) (s' : Fin q → ℝ)
    (hs0 : ∀ u, 0 ≤ s' u) (hsρ : ∀ u, s' u < ρ) (hmin : ∃ u_min, s' u_min = 0) :
    ∃ (τ₀ τ₁ : ℝ) (assign : Fin q ≃ Bool × Fin m),
      |τ₁ - τ₀| ≤ ρ ∧
      ∀ u : Fin q,
        let y := (if (assign u).1 then τ₁ else τ₀) + 2 * ((assign u).2.val : ℝ) * δ
        if (assign u).1 = b u then s' u ≤ y ∧ y ≤ s' u + ψ
        else s' u - δ ≤ y ∧ y ≤ s' u + ψ - δ := by
  by_cases hcnt : (Finset.univ.filter (fun u => b u = true)).card ≤
      (Finset.univ.filter (fun u => b u = false)).card
  · exact ow_two_row_placement_le hqm hm hδ hψ hρ hρ_eq hρδ b s' hs0 hsρ hmin hcnt
  · have hcnt' : (Finset.univ.filter (fun u => !b u = true)).card ≤
        (Finset.univ.filter (fun u => !b u = false)).card := by
      have h1 : Finset.univ.filter (fun u => !b u = true) =
          Finset.univ.filter (fun u => b u = false) := by
        ext u; simp [Bool.not_eq_true']
      have h2 : Finset.univ.filter (fun u => !b u = false) =
          Finset.univ.filter (fun u => b u = true) := by
        ext u; simp
      rw [h1, h2]; omega
    obtain ⟨τ₀, τ₁, assign', hτ, hok⟩ :=
      ow_two_row_placement_le hqm hm hδ hψ hρ hρ_eq hρδ (fun u => !b u) s' hs0 hsρ hmin hcnt'
    let bnot : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    let flip : Bool × Fin m ≃ Bool × Fin m :=
      Equiv.prodCongr bnot (Equiv.refl (Fin m))
    refine ⟨τ₁, τ₀, assign'.trans flip, by rwa [abs_sub_comm], ?_⟩
    intro u
    have hu := hok u
    have heq : (if ((assign'.trans flip) u).1 then τ₀ else τ₁) =
        (if (assign' u).1 then τ₁ else τ₀) := by
      cases h : (assign' u).1 <;> simp [flip, bnot, h]
    have hcond : (((assign'.trans flip) u).1 = b u) ↔ ((assign' u).1 = !b u) := by
      cases h1 : (assign' u).1 <;> cases b u <;> simp [flip, bnot, h1]
    have hsnd : ((assign'.trans flip) u).2 = (assign' u).2 := rfl
    simpa only [heq, hcond, hsnd] using hu

private lemma ow_cross_clique_design {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (f : Fin q → OWForms)
    (hf : ∀ u, HasOrthantWidth (f u) φ) (δ : ℝ)
    (hδ : 0 < δ) (hqδ : (q : ℝ) * δ < 90)
    (hwidth : ((q : ℝ) - 1) * δ < φ) :
    ∃ L : Fin q → OWRays, (∀ u, OWPaired (f u) (L u)) ∧
      maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u)) ≤ 90 - δ := by
  choose a ha using fun u => ow_cross_window hφ hφ90 (hf u)
  let k : Fin q → ℤ := fun u => ⌊a u / 90⌋
  let s : Fin q → ℝ := fun u => a u - 90 * (k u : ℝ)
  have hs₀ : ∀ u, 0 ≤ s u := by
    intro u
    have h : (k u : ℝ) ≤ a u / 90 := Int.floor_le _
    dsimp [s]
    linarith
  have hs₉₀ : ∀ u, s u < 90 := by
    intro u
    have h : a u / 90 < (k u : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp [s]
    linarith
  obtain ⟨e, hmono⟩ := ow_exists_sort s
  obtain ⟨t, ht, hsep⟩ := ow_sorted_spacing hq hδ hqδ hwidth (s ∘ e)
    hmono (fun i => hs₀ _) (fun i => hs₉₀ _)
  let p : Fin q → ℝ := fun u => t (e.symm u) + 90 * (k u : ℝ)
  have hp : ∀ u, p u ∈ Set.Ioo (a u) (a u + φ) := by
    intro u
    have h := ht (e.symm u)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    obtain ⟨hl, hu⟩ := h
    dsimp [s] at hl hu
    dsimp [p]
    constructor <;> linarith
  choose L hL hmem using fun u => ha u (p u) (hp u)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hδ90 : δ ≤ 90 := by nlinarith
  refine ⟨L, hL, ow_edge_le _ _ (by linarith) ?_⟩
  intro u v huv
  apply ow_cross_gap (hmem u) (hmem v)
  intro z w
  have hne : e.symm u ≠ e.symm v := e.symm.injective.ne huv.ne
  have he₁ : p u + 90 * (z : ℝ) =
      t (e.symm u) + 90 * ((k u + z : ℤ) : ℝ) := by
    dsimp [p]
    push_cast
    ring
  have he₂ : p v + 90 * (w : ℝ) =
      t (e.symm v) + 90 * ((k v + w : ℤ) : ℝ) := by
    dsimp [p]
    push_cast
    ring
  rw [he₁, he₂]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ow_lift_separation (hsep _ _ h).1 (hsep _ _ h).2 _ _
  · rw [abs_sub_comm]
    exact ow_lift_separation (hsep _ _ h).1 (hsep _ _ h).2 _ _

set_option maxHeartbeats 800000 in
private lemma ow_even_clique_design {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (heven : ¬ Odd q)
    (f : Fin q → OWForms) (hf : ∀ u, HasOrthantWidth (f u) φ)
    (δ : ℝ) (hδ : 0 < δ) (hqδ : (q : ℝ) * δ < 90)
    (hl : ((q : ℝ) - 2) * δ < φ)
    (hu : φ ≤ ((q : ℝ) - 1) * δ)
    (hslack : (2 * (q : ℝ) - 1) * δ < 90 + φ) :
    ∃ L : Fin q → OWRays, (∀ u, OWPaired (f u) (L u)) ∧
      maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u)) ≤ 90 - δ := by
  have hq_even : q % 2 = 0 := by
    by_contra h
    exact heven ⟨q / 2, by omega⟩
  let m : ℕ := q / 2
  have hqm : q = 2 * m := by omega
  have hm : 1 ≤ m := by omega
  have hq_pos : 0 < q := by omega
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqm' : (q : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hqm
  have hδ90 : δ < 90 := by nlinarith
  choose α w hwφ hw90 hsec using fun u => ow_sector_decomp hφ hφ90 (hf u)
  let lb := max 0 (max (((q : ℝ) - 2) * δ) ((2 * (q : ℝ) - 1) * δ - 90))
  have hlb_lt : lb < φ := max_lt hφ (max_lt hl (by linarith))
  obtain ⟨ψ, hlbψ, hψφ⟩ := exists_between hlb_lt
  have hψ : 0 < ψ := lt_of_le_of_lt (le_max_left _ _) hlbψ
  have hψ_hl : ((q : ℝ) - 2) * δ < ψ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hlbψ
  have hψ_sl : (2 * (q : ℝ) - 1) * δ < 90 + ψ := by
    have := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hlbψ
    linarith
  let ρ : ℝ := ((q : ℝ) - 1) * δ - ψ
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hρδ : ρ < δ := by dsimp [ρ]; linarith
  have hfit : 2 * (m : ℝ) * δ + ρ < 90 := by rw [← hqm']; dsimp [ρ]; linarith
  have h2ρ90 : 2 * ρ < 90 := by nlinarith
  let Clustered : (Fin q → ℝ) → Prop := fun s =>
    ∃ θ : ℝ, ∀ u : Fin q, ∃ k : ℤ,
      0 ≤ s u - θ - 90 * (k : ℝ) ∧ s u - θ - 90 * (k : ℝ) < ρ
  by_cases hclus : ∀ s : Fin q → ℝ, (∀ u, s u ∈ Set.Ioo (α u) (α u + w u - ψ)) → Clustered s
  · -- Case 2: Every subinterval choice clusters within < ρ mod 90
    let s₀ : Fin q → ℝ := fun u => α u + (w u - ψ) / 2
    have hs₀_in : ∀ u, s₀ u ∈ Set.Ioo (α u) (α u + w u - ψ) := fun u =>
      ⟨by dsimp [s₀]; linarith [hwφ u], by dsimp [s₀]; linarith [hwφ u]⟩
    have hw_bound : ∀ u : Fin q, w u ≤ ψ + 2 * ρ := by
      intro u₀
      by_contra! hbig
      have hu₁_ex : ∃ u₁ : Fin q, u₁ ≠ u₀ := by
        by_cases h0 : u₀ = ⟨0, hq_pos⟩
        · exact ⟨⟨1, by omega⟩, by rw [h0]; intro h; have := congrArg Fin.val h; simp at this⟩
        · exact ⟨⟨0, hq_pos⟩, Ne.symm h0⟩
      obtain ⟨u₁, hu10⟩ := hu₁_ex
      have hx_ex : ∃ x ∈ Set.Ioo (α u₀) (α u₀ + w u₀ - ψ),
          ∀ j : ℤ, ρ ≤ |x - (s₀ u₁ + 90 * (j : ℝ))| := by
        by_cases hnear : ∃ k : ℤ, |s₀ u₀ - (s₀ u₁ + 90 * (k : ℝ))| < ρ
        · obtain ⟨k, hk⟩ := hnear
          let c := s₀ u₁ + 90 * (k : ℝ)
          have hck : |s₀ u₀ - c| < ρ := hk
          have hck' := abs_lt.mp hck
          by_cases hcp : c ≤ s₀ u₀
          · refine ⟨c + ρ, ⟨by dsimp [s₀] at hck' hcp ⊢; linarith,
              by dsimp [s₀] at hck' hcp ⊢; linarith⟩, ?_⟩
            intro j
            rw [show c + ρ - (s₀ u₁ + 90 * (j : ℝ)) = 90 * ((k - j : ℤ) : ℝ) + ρ by
              dsimp [c]; push_cast; ring]
            rcases lt_trichotomy k j with h | rfl | h
            · have : ((k - j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - j ≤ -1 by omega)
              exact (by linarith : ρ ≤ -(90 * ((k - j : ℤ) : ℝ) + ρ)).trans (neg_le_abs _)
            · simp [abs_of_pos hρ]
            · have : (1 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k - j by omega)
              exact (by linarith : ρ ≤ 90 * ((k - j : ℤ) : ℝ) + ρ).trans (le_abs_self _)
          · refine ⟨c - ρ, ⟨by dsimp [s₀] at hck' hcp ⊢; linarith,
              by dsimp [s₀] at hck' hcp ⊢; linarith⟩, ?_⟩
            intro j
            rw [show c - ρ - (s₀ u₁ + 90 * (j : ℝ)) = 90 * ((k - j : ℤ) : ℝ) - ρ by
              dsimp [c]; push_cast; ring]
            rcases lt_trichotomy k j with h | rfl | h
            · have : ((k - j : ℤ) : ℝ) ≤ -1 := by exact_mod_cast (show k - j ≤ -1 by omega)
              exact (by linarith : ρ ≤ -(90 * ((k - j : ℤ) : ℝ) - ρ)).trans (neg_le_abs _)
            · simp [abs_of_pos hρ]
            · have : (1 : ℝ) ≤ ((k - j : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ k - j by omega)
              exact (by linarith : ρ ≤ 90 * ((k - j : ℤ) : ℝ) - ρ).trans (le_abs_self _)
        · push_neg at hnear
          exact ⟨s₀ u₀, hs₀_in u₀, hnear⟩
      obtain ⟨x, hx_in, hx_far⟩ := hx_ex
      let s₁ : Fin q → ℝ := fun v => if v = u₀ then x else s₀ v
      have hs₁_in : ∀ v, s₁ v ∈ Set.Ioo (α v) (α v + w v - ψ) := by
        intro v; dsimp [s₁]; split_ifs with hv
        · subst hv; exact hx_in
        · exact hs₀_in v
      obtain ⟨θ, hθ⟩ := hclus s₁ hs₁_in
      obtain ⟨k₀, hk₀_lo, hk₀_hi⟩ := hθ u₀
      obtain ⟨k₁, hk₁_lo, hk₁_hi⟩ := hθ u₁
      simp only [s₁, ite_true, if_neg hu10] at hk₀_lo hk₀_hi hk₁_lo hk₁_hi
      have hclose : |x - (s₀ u₁ + 90 * ((k₀ - k₁ : ℤ) : ℝ))| < ρ := by
        rw [abs_lt]; push_cast; constructor <;> linarith
      linarith [hx_far (k₀ - k₁)]
    have hw_lt : ∀ u : Fin q, w u < 90 - δ := by
      intro u
      have := hw_bound u
      dsimp [ρ] at this hfit
      linarith
    obtain ⟨θ, hθ⟩ := hclus s₀ hs₀_in
    choose k hk_lo hk_hi using hθ
    let d : Fin q → ℝ := fun u => s₀ u - θ - 90 * (k u : ℝ)
    have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
    obtain ⟨u_min, _, humin⟩ := Finset.exists_min_image Finset.univ d hne_univ
    let θ₀ : ℝ := θ + d u_min
    let s' : Fin q → ℝ := fun u => d u - d u_min
    have hs'_0 : ∀ u, 0 ≤ s' u := fun u => sub_nonneg.mpr (humin u (Finset.mem_univ _))
    have hs'_ρ : ∀ u, s' u < ρ := fun u => by
      dsimp [s']
      linarith [hk_lo u_min, hk_hi u]
    have hs'_min : ∃ u, s' u = 0 := ⟨u_min, sub_self _⟩
    have hs'_eq : ∀ u, s₀ u = θ₀ + 90 * (k u : ℝ) + s' u := fun u => by
      dsimp [θ₀, s', d]; ring
    let b : Fin q → Bool := fun u => decide (k u % 2 ≠ 0)
    have hρ_eq : ρ = (2 * (m : ℝ) - 1) * δ - ψ := by dsimp [ρ]; rw [hqm']
    obtain ⟨τ₀, τ₁, assign, hτ, hok⟩ :=
      ow_two_row_placement hqm hm hδ hψ hρ hρ_eq hρδ b s' hs'_0 hs'_ρ hs'_min
    let p : Fin q → ℝ := fun u =>
      (if (assign u).1 then (90 : ℝ) else 0) +
      ((if (assign u).1 then τ₁ else τ₀) + 2 * ((assign u).2.val : ℝ) * δ)
    have hray : ∀ u : Fin q, ∃ T : OWRays, OWPaired (f u) T ∧
        (∀ z : ℤ, unitVecDeg (θ₀ + p u + 180 * (z : ℝ)) ∈ transversalSet T) ∧
        (∀ z : ℤ, unitVecDeg (θ₀ + p u + 90 + δ + 180 * (z : ℝ)) ∈ transversalSet T) := by
      intro u
      exact ow_tilted_rays (hsec u) hδ (hw_lt u) (hs₀_in u).1
        (by linarith [(hs₀_in u).2]) (hs'_eq u) (hok u)
    choose L hL hL1 hL2 using hray
    refine ⟨L, hL, ow_edge_le _ _ (by linarith) ?_⟩
    intro u v huv
    apply ow_tilted_gap hδ hδ90 (hL1 u) (hL2 u) (hL1 v) (hL2 v)
    intro z
    have hpeq : ∀ x : Fin q, p x =
        (if (assign x).1 then 90 + τ₁ else τ₀) + 2 * ((assign x).2.val : ℝ) * δ := by
      intro x; dsimp [p]; cases (assign x).1 <;> simp <;> ring
    rw [hpeq u, hpeq v]
    exact ow_two_row_grid_sep hm hδ hτ hfit (assign u) (assign v)
      (assign.injective.ne huv.ne) z
  · -- Case 1: There exists a non-clustered subinterval choice s
    push_neg at hclus
    obtain ⟨s, hs_in, hnot_clus⟩ := hclus
    let k : Fin q → ℤ := fun u => ⌊s u / 90⌋
    let r : Fin q → ℝ := fun u => s u - 90 * (k u : ℝ)
    have hr0 : ∀ u, 0 ≤ r u := fun u => by
      dsimp [r]; linarith [Int.floor_le (s u / 90)]
    have hr90 : ∀ u, r u < 90 := fun u => by
      dsimp [r]; linarith [Int.lt_floor_add_one (s u / 90)]
    obtain ⟨e, hmono⟩ := ow_exists_sort r
    let rs : Fin q → ℝ := r ∘ e
    have hgap_adj : ∀ i : Fin q, (hi : i.val + 1 < q) → rs ⟨i.val + 1, hi⟩ - rs i ≤ 90 - ρ := by
      intro i hi
      by_contra! hbig
      apply hnot_clus
      refine ⟨rs ⟨i.val + 1, hi⟩ - 90, ?_⟩
      intro u
      let j := e.symm u
      have hj_eq : rs j = r u := by simp [rs, j]
      by_cases hji : j.val ≤ i.val
      · refine ⟨k u, ?_, ?_⟩
        · have h1 : rs ⟨0, hq_pos⟩ ≤ rs j := hmono (show (⟨0, hq_pos⟩ : Fin q) ≤ j from Nat.zero_le _)
          have h2 : rs ⟨i.val + 1, hi⟩ < 90 := hr90 _
          have h3 : 0 ≤ rs ⟨0, hq_pos⟩ := hr0 _
          dsimp [r] at hj_eq; linarith
        · have h1 : rs j ≤ rs i := hmono hji
          dsimp [r] at hj_eq; linarith
      · refine ⟨k u + 1, ?_, ?_⟩
        · have h1 : rs ⟨i.val + 1, hi⟩ ≤ rs j := hmono (show i.val + 1 ≤ j.val by omega)
          dsimp [r] at hj_eq; push_cast; linarith
        · have h1 : rs j < 90 := hr90 _
          have h2 : 0 ≤ rs i := hr0 _
          dsimp [r] at hj_eq; push_cast; linarith
    have hgap_wrap : rs ⟨0, hq_pos⟩ + 90 - rs ⟨q - 1, by omega⟩ ≤ 90 - ρ := by
      by_contra! hbig
      apply hnot_clus
      refine ⟨rs ⟨0, hq_pos⟩, ?_⟩
      intro u
      let j := e.symm u
      have hj_eq : rs j = r u := by simp [rs, j]
      refine ⟨k u, ?_, ?_⟩
      · have h1 : rs ⟨0, hq_pos⟩ ≤ rs j := hmono (show (⟨0, hq_pos⟩ : Fin q) ≤ j from Nat.zero_le _)
        dsimp [r] at hj_eq; linarith
      · have h1 : rs j ≤ rs ⟨q - 1, by omega⟩ := hmono (show j.val ≤ q - 1 by omega)
        dsimp [r] at hj_eq; linarith
    have hq_int_pos : (0 : ℤ) < q := by exact_mod_cast hq_pos
    let R : ℤ → ℝ := fun z =>
      rs ⟨(z % (q : ℤ)).toNat, by
        have h1 := Int.emod_nonneg z hq_int_pos.ne'
        have h2 := Int.emod_lt_of_pos z hq_int_pos
        omega⟩ + 90 * (((z / (q : ℤ)) : ℤ) : ℝ)
    have hR_per : ∀ z : ℤ, R (z + q) = R z + 90 := by
      intro z
      have hmod : (z + (q : ℤ)) % (q : ℤ) = z % (q : ℤ) := Int.add_emod_right z q
      have hdiv : (z + (q : ℤ)) / (q : ℤ) = z / (q : ℤ) + 1 := by
        rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hq_int_pos.ne']
      dsimp [R]
      simp only [hmod, hdiv]
      push_cast
      ring
    have hR_step : ∀ z : ℤ, R z ≤ R (z + 1) ∧ R (z + 1) - R z ≤ 90 - ρ := by
      intro z
      have h1 := Int.emod_nonneg z hq_int_pos.ne'
      have h2 := Int.emod_lt_of_pos z hq_int_pos
      let rem := (z % (q : ℤ)).toNat
      have hrem_eq : (rem : ℤ) = z % (q : ℤ) := Int.toNat_of_nonneg h1
      have hrem_lt : rem < q := by omega
      by_cases hlast : rem + 1 < q
      · have hmod1 : (z + 1) % (q : ℤ) = (rem + 1 : ℕ) := by
          have hz := Int.mul_ediv_add_emod z (q : ℤ)
          have hsub : z + 1 = (q : ℤ) * (z / (q : ℤ)) + ((rem + 1 : ℕ) : ℤ) := by
            push_cast; linarith
          rw [hsub, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hdiv1 : (z + 1) / (q : ℤ) = z / (q : ℤ) := by
          have hz := Int.mul_ediv_add_emod z (q : ℤ)
          have hsub : z + 1 = (q : ℤ) * (z / (q : ℤ)) + ((rem + 1 : ℕ) : ℤ) := by
            push_cast; linarith
          have hrem_div : ((rem + 1 : ℕ) : ℤ) / (q : ℤ) = 0 :=
            Int.ediv_eq_zero_of_lt (by omega) (by omega)
          rw [hsub, Int.mul_add_ediv_left _ _ hq_int_pos.ne', hrem_div, add_zero]
        have hR1 : R (z + 1) = rs ⟨rem + 1, hlast⟩ + 90 * (((z / (q : ℤ)) : ℤ) : ℝ) := by
          dsimp [R]; simp only [hmod1, Int.toNat_natCast, hdiv1]
        have hR0 : R z = rs ⟨rem, hrem_lt⟩ + 90 * (((z / (q : ℤ)) : ℤ) : ℝ) := by
          dsimp [R]
        rw [hR1, hR0]
        exact ⟨by linarith [hmono (show (⟨rem, hrem_lt⟩ : Fin q) ≤ ⟨rem + 1, hlast⟩ by simp)],
          by linarith [hgap_adj ⟨rem, hrem_lt⟩ hlast]⟩
      · have hrem_end : rem = q - 1 := by omega
        have hmod1 : (z + 1) % (q : ℤ) = 0 := by
          have hz := Int.mul_ediv_add_emod z (q : ℤ)
          have hsub : z + 1 = (q : ℤ) * (z / (q : ℤ) + 1) := by linarith
          rw [hsub, Int.mul_emod_right]
        have hdiv1 : (z + 1) / (q : ℤ) = z / (q : ℤ) + 1 := by
          have hz := Int.mul_ediv_add_emod z (q : ℤ)
          have hsub : z + 1 = (q : ℤ) * (z / (q : ℤ) + 1) := by linarith
          rw [hsub, Int.mul_ediv_cancel_left _ hq_int_pos.ne']
        have hR1 : R (z + 1) = rs ⟨0, hq_pos⟩ + 90 * (((z / (q : ℤ) + 1 : ℤ)) : ℝ) := by
          dsimp [R]; simp only [hmod1, Int.toNat_zero, hdiv1]
        have hR0 : R z = rs ⟨q - 1, by omega⟩ + 90 * (((z / (q : ℤ)) : ℤ) : ℝ) := by
          dsimp [R]; congr 2; exact Fin.ext hrem_end
        rw [hR1, hR0]
        push_cast
        exact ⟨by dsimp [rs]; linarith [hr0 (e ⟨0, hq_pos⟩), hr90 (e ⟨q - 1, by omega⟩)],
          by linarith [hgap_wrap]⟩
    have hR_mono : Monotone R := by
      intro a b hab
      have hk : ∃ n : ℕ, b = a + n := ⟨(b - a).toNat, by omega⟩
      obtain ⟨n, rfl⟩ := hk
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := ih (by omega)
        have h2 := (hR_step (a + n)).1
        rw [show a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 by push_cast; ring]
        exact h1.trans h2
    have hne_univ : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, hq_pos⟩, Finset.mem_univ _⟩
    let T : ℤ → ℝ := fun z =>
      Finset.univ.sup' hne_univ (fun d : Fin q => R (z - (d.val : ℤ)) + (d.val : ℝ) * δ)
    have hT_per : ∀ z : ℤ, T (z + q) = T z + 90 := by
      intro z
      apply le_antisymm
      · apply Finset.sup'_le
        intro d _
        have hle := Finset.le_sup' (f := fun d : Fin q => R (z - (d.val : ℤ)) + (d.val : ℝ) * δ)
          (Finset.mem_univ d)
        have he : z + (q : ℤ) - (d.val : ℤ) = (z - (d.val : ℤ)) + (q : ℤ) := by ring
        rw [he, hR_per]
        linarith
      · have : T z ≤ T (z + q) - 90 := by
          apply Finset.sup'_le
          intro d _
          have hle := Finset.le_sup' (f := fun d : Fin q => R (z + (q : ℤ) - (d.val : ℤ)) + (d.val : ℝ) * δ)
            (Finset.mem_univ d)
          have he : z + (q : ℤ) - (d.val : ℤ) = (z - (d.val : ℤ)) + (q : ℤ) := by ring
          rw [he, hR_per] at hle
          linarith
        linarith
    have hT_ge : ∀ z : ℤ, R z ≤ T z := by
      intro z
      have hle := Finset.le_sup' (f := fun d : Fin q => R (z - (d.val : ℤ)) + (d.val : ℝ) * δ)
        (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q))
      simpa using hle
    have hT_step : ∀ z : ℤ, T z + δ ≤ T (z + 1) := by
      intro z
      have : T z ≤ T (z + 1) - δ := by
        apply Finset.sup'_le
        intro d _
        by_cases hd : d.val + 1 < q
        · have hle := Finset.le_sup'
            (f := fun d' : Fin q => R (z + 1 - (d'.val : ℤ)) + (d'.val : ℝ) * δ)
            (Finset.mem_univ (⟨d.val + 1, hd⟩ : Fin q))
          have he1 : z + 1 - ((d.val + 1 : ℕ) : ℤ) = z - (d.val : ℤ) := by push_cast; ring
          have he2 : ((d.val + 1 : ℕ) : ℝ) * δ = (d.val : ℝ) * δ + δ := by push_cast; ring
          rw [he1, he2] at hle
          linarith
        · have hd_eq : d.val = q - 1 := by omega
          have he : z - (d.val : ℤ) + (q : ℤ) = z + 1 := by omega
          have hper := hR_per (z - (d.val : ℤ))
          rw [he] at hper
          have hd_real : (d.val : ℝ) = (q : ℝ) - 1 := by
            rw [hd_eq, Nat.cast_sub (by omega), Nat.cast_one]
          have hge := hT_ge (z + 1)
          nlinarith
      linarith
    have hT_le : ∀ z : ℤ, T z ≤ R z + ψ := by
      intro z
      apply Finset.sup'_le
      intro d _
      by_cases hd : d.val + 1 < q
      · have h1 : R (z - (d.val : ℤ)) ≤ R z := hR_mono (by omega)
        have h2 : (d.val : ℝ) ≤ (q : ℝ) - 2 := by
          exact_mod_cast (show (d.val : ℤ) ≤ (q : ℤ) - 2 by omega)
        nlinarith
      · have hd_eq : d.val = q - 1 := by omega
        have he : z - (d.val : ℤ) + (q : ℤ) = z + 1 := by omega
        have hper := hR_per (z - (d.val : ℤ))
        rw [he] at hper
        have hd_real : (d.val : ℝ) = (q : ℝ) - 1 := by
          rw [hd_eq, Nat.cast_sub (by omega), Nat.cast_one]
        have hst := (hR_step z).2
        dsimp [ρ] at hst
        rw [hd_real]
        linarith
    have hT_add : ∀ (z : ℤ) (n : ℕ), T z + (n : ℝ) * δ ≤ T (z + n) := by
      intro z n
      induction n with
      | zero => simp
      | succ n ih =>
        have h1 := hT_step (z + n)
        rw [show z + ((n + 1 : ℕ) : ℤ) = (z + n) + 1 by push_cast; ring]
        push_cast
        linarith
    have hR_fin : ∀ i : Fin q, R (i.val : ℤ) = rs i := by
      intro i
      have hmod : (i.val : ℤ) % (q : ℤ) = (i.val : ℤ) :=
        Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.isLt)
      have hdiv : (i.val : ℤ) / (q : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.isLt)
      dsimp [R]
      simp only [hmod, hdiv, Int.toNat_natCast, Int.cast_zero, mul_zero, add_zero]
    let p : Fin q → ℝ := fun u => T ((e.symm u).val : ℤ) + 90 * (k u : ℝ)
    have hp_cross : ∀ u : Fin q, ∃ L' : OWRays, OWPaired (f u) L' ∧
        ∀ z : ℤ, unitVecDeg (p u + 90 * (z : ℝ)) ∈ transversalSet L' := by
      intro u
      have hge := hT_ge ((e.symm u).val : ℤ)
      have hle := hT_le ((e.symm u).val : ℤ)
      rw [hR_fin] at hge hle
      have hrs : rs (e.symm u) = r u := by simp [rs]
      rw [hrs] at hge hle
      have hpu_lo : α u < p u := by
        dsimp [p, r] at hge ⊢; linarith [(hs_in u).1]
      have hpu_hi : p u < α u + w u := by
        dsimp [p, r] at hle ⊢; linarith [(hs_in u).2]
      have ht' : p u + 90 ∈ Set.Ioo (α u + w u) (α u + 180) :=
        ⟨by linarith [hw90 u], by linarith [hw90 u]⟩
      obtain ⟨L', hL', h0, h2, h1, h3⟩ := hsec u (p u) ⟨hpu_lo, hpu_hi⟩ (p u + 90) ht'
      exact ⟨L', hL', ow_cross_mem h0 h1 h2 h3⟩
    choose L hL hmem using hp_cross
    refine ⟨L, hL, ow_edge_le _ _ (by linarith) ?_⟩
    intro u v huv
    apply ow_cross_gap (hmem u) (hmem v)
    intro z w'
    have hne : e.symm u ≠ e.symm v := e.symm.injective.ne huv.ne
    have hsep_T : ∀ i j : Fin q, i < j →
        δ ≤ T (j.val : ℤ) - T (i.val : ℤ) ∧ T (j.val : ℤ) - T (i.val : ℤ) ≤ 90 - δ := by
      intro i j hij
      have h1 := hT_add (i.val : ℤ) (j.val - i.val)
      have he1 : (i.val : ℤ) + ((j.val - i.val : ℕ) : ℤ) = (j.val : ℤ) := by omega
      rw [he1] at h1
      have h2 := hT_add (j.val : ℤ) (i.val + q - j.val)
      have he2 : (j.val : ℤ) + ((i.val + q - j.val : ℕ) : ℤ) = (i.val : ℤ) + (q : ℤ) := by omega
      rw [he2, hT_per] at h2
      have hpos1 : (1 : ℝ) ≤ (j.val - i.val : ℕ) := by exact_mod_cast (show 1 ≤ j.val - i.val by omega)
      have hpos2 : (1 : ℝ) ≤ (i.val + q - j.val : ℕ) := by exact_mod_cast (show 1 ≤ i.val + q - j.val by omega)
      exact ⟨by nlinarith, by nlinarith⟩
    have he₁ : p u + 90 * (z : ℝ) = T ((e.symm u).val : ℤ) + 90 * ((k u + z : ℤ) : ℝ) := by
      dsimp [p]; push_cast; ring
    have he₂ : p v + 90 * (w' : ℝ) = T ((e.symm v).val : ℤ) + 90 * ((k v + w' : ℤ) : ℝ) := by
      dsimp [p]; push_cast; ring
    rw [he₁, he₂]
    rcases lt_or_gt_of_ne hne with h | h
    · exact ow_lift_separation (hsep_T _ _ h).1 (hsep_T _ _ h).2 _ _
    · rw [abs_sub_comm]
      exact ow_lift_separation (hsep_T _ _ h).1 (hsep_T _ _ h).2 _ _

private lemma ow_clique_design {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (f : Fin q → OWForms)
    (hf : ∀ u, HasOrthantWidth (f u) φ) (δ : ℝ)
    (hδ : 0 < δ) (hδb : δ < orthantCliqueVal q φ) :
    ∃ L : Fin q → OWRays, (∀ u, OWPaired (f u) (L u)) ∧
      maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u)) ≤ 90 - δ := by
  have hqδ := ow_clique_spacing hq hδ hδb
  by_cases hw : ((q : ℝ) - 1) * δ < φ
  · exact ow_cross_clique_design hφ hφ90 hq f hf δ hδ hqδ hw
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  unfold orthantCliqueVal at hδb
  split at hδb
  · have h := (lt_div_iff₀ (show 0 < (q : ℝ) - 1 by linarith)).mp
      (lt_min_iff.mp hδb).2
    exact (hw (by linarith)).elim
  · rename_i heven
    have hhl : ((q : ℝ) - 2) * δ < φ := by
      by_cases he : q = 2
      · subst q
        norm_num
        exact hφ
      · rw [if_neg he] at hδb
        have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
        have h := (lt_div_iff₀ (show 0 < (q : ℝ) - 2 by linarith)).mp
          (lt_min_iff.mp (lt_min_iff.mp hδb).2).1
        linarith
    have hsl : (2 * (q : ℝ) - 1) * δ < 90 + φ := by
      split at hδb
      · rename_i he
        subst q
        have h := (lt_min_iff.mp hδb).2
        norm_num
        linarith
      · have h := (lt_div_iff₀ (show 0 < 2 * (q : ℝ) - 1 by linarith)).mp
          (lt_min_iff.mp (lt_min_iff.mp hδb).2).2
        linarith
    exact ow_even_clique_design hφ hφ90 hq heven f hf δ hδ hqδ hhl (le_of_not_gt hw) hsl

private lemma ow_grid_point {a φ P r x : ℝ} (hP : 0 < P) (hPφ : P ≤ φ)
    (hr : 0 < r) :
    ∃ (m : ℤ) (t : ℝ), t ∈ Set.Ioo a (a + φ) ∧
      |t - (x + P * (m : ℝ))| < r := by
  let m : ℤ := ⌊(a - x) / P⌋ + 1
  have hm₁ : (a - x) / P < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Int.lt_floor_add_one _
  have hm₂ : (m : ℝ) ≤ (a - x) / P + 1 := by
    dsimp [m]
    push_cast
    exact add_le_add_left (Int.floor_le _) _
  have h₁ : a < x + P * (m : ℝ) := by
    have := (div_lt_iff₀ hP).mp hm₁
    linarith
  have h₂ : x + P * (m : ℝ) ≤ a + φ := by
    have hm : (m : ℝ) - 1 ≤ (a - x) / P := by linarith
    have := (le_div_iff₀ hP).mp hm
    nlinarith
  obtain ⟨e, he, he'⟩ := exists_between
    (show (0 : ℝ) < min r (x + P * (m : ℝ) - a) from lt_min hr (by linarith))
  obtain ⟨her, hea⟩ := lt_min_iff.mp he'
  refine ⟨m, x + P * (m : ℝ) - e, ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

private lemma ow_grid_design {V : Type} {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph V) (hcol : G.Colorable q)
    (f : V → OWForms) (hf : ∀ u, HasOrthantWidth (f u) φ)
    (δ : ℝ) (hδ : 0 < δ) (hδg : δ < 90 / ((q : ℝ) * (kOrth φ : ℝ))) :
    ∃ L : V → OWRays, (∀ u, OWPaired (f u) (L u)) ∧
      maxEdgeGap G (fun u => transversalSet (L u)) ≤ 90 - δ := by
  obtain ⟨c⟩ := hcol
  obtain ⟨hk, hkφ, _⟩ := ow_k_bounds hφ hφ90
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hk' : (1 : ℝ) ≤ kOrth φ := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < kOrth φ := by linarith
  let g : ℝ := 90 / ((q : ℝ) * (kOrth φ : ℝ))
  have hg : 0 < g := by dsimp [g]; positivity
  have hper : g * (q : ℝ) * (kOrth φ : ℝ) = 90 := by
    dsimp [g]
    field_simp
  have hPφ : g * (q : ℝ) ≤ φ := by
    apply le_of_mul_le_mul_right _ hk0
    rw [hper]
    linarith
  have hg90 : g ≤ 90 := by
    have hqk : (1 : ℝ) ≤ (q : ℝ) * (kOrth φ : ℝ) := by nlinarith
    dsimp [g]
    rw [div_le_iff₀ (by positivity : 0 < (q : ℝ) * (kOrth φ : ℝ))]
    linarith
  have hδg' : δ < g := hδg
  let r : ℝ := (g - δ) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  choose a ha using fun u => ow_cross_window hφ hφ90 (hf u)
  choose m t ht hclose using fun u =>
    ow_grid_point (a := a u) (x := g * ((c u).val : ℝ))
      (mul_pos hg hq0) hPφ hr
  choose L hL hmem using fun u => ha u (t u) (ht u)
  refine ⟨L, hL, ow_edge_le _ _ (by linarith) ?_⟩
  intro u v huv
  apply ow_cross_gap (hmem u) (hmem v)
  intro z w
  have hne : c u ≠ c v := c.valid huv
  have hdist := ow_grid_separation hg hper hne (m u) (m v) z w
  have hu := abs_lt.mp (hclose u)
  have hv := abs_lt.mp (hclose v)
  dsimp [r] at hu hv
  rw [le_abs] at hdist ⊢
  rcases hdist with h | h
  · left
    linarith [hu.1, hv.2]
  · right
    linarith [hu.2, hv.1]

private lemma ow_grid_gain {V : Type} {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph V) (hcol : G.Colorable q) :
    90 / ((q : ℝ) * (kOrth φ : ℝ)) ≤ deltaOrthWidth φ G ∧
    90 / ((q : ℝ) * (kOrth φ : ℝ)) ≤ deltaOrthWidthAntipodal φ G := by
  obtain ⟨f₀, hf₀, _⟩ := ow_model hφ hφ90 0
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hk : (0 : ℝ) < kOrth φ := by exact_mod_cast (ow_k_bounds hφ hφ90).1
  exact ow_gain_of_design G f₀ hf₀ (ow_grid_design hφ hφ90 hq G hcol) (by positivity)

private lemma ow_finite_coloring {V : Type} [Fintype V] (G : SimpleGraph V)
    (he : HasEdge G) :
    2 ≤ finChromaticNumber G ∧ G.Colorable (finChromaticNumber G) := by
  have hne : {q : ℕ | G.Colorable q}.Nonempty := by
    refine ⟨Fintype.card V, ?_⟩
    let e := Fintype.equivFin V
    exact ⟨⟨e, fun {u v} huv => e.injective.ne huv.ne⟩⟩
  have hc : G.Colorable (finChromaticNumber G) := Nat.sInf_mem hne
  refine ⟨?_, hc⟩
  obtain ⟨u, v, huv⟩ := he
  obtain ⟨c⟩ := hc
  have hne' : c u ≠ c v := c.valid huv
  have hu := (c u).isLt
  have hv := (c v).isLt
  by_contra! h
  apply hne'
  apply Fin.ext
  omega

private def OWFree (L : Finset (Euc 2)) (a b : ℝ) : Prop :=
  ∀ t : ℝ, a < t → t < b → unitVecDeg t ∉ L

private lemma ow_free_gap {L M : Finset (Euc 2)} {a b : ℝ}
    (ha : a ≤ b) (hb : b - a ≤ 360)
    (hL : OWFree L a b) (hM : OWFree M a b) :
    b - a ≤ circularGapDeg (L ∪ M) := by
  unfold circularGapDeg
  apply le_csSup
  · exact ⟨360, fun _ h => h.2.1⟩
  · refine ⟨sub_nonneg.mpr ha, hb, a, Set.disjoint_left.mpr ?_⟩
    rintro _ hv ⟨t, ⟨ht, ht'⟩, rfl⟩
    have htb : t < b := by linarith
    exact (Finset.mem_union.mp hv).elim (hL t ht htb) (hM t ht htb)

private lemma ow_free_mono {L : Finset (Euc 2)} {a b c d : ℝ}
    (h : OWFree L a b) (hac : a ≤ c) (hdb : d ≤ b) :
    OWFree L c d := by
  intro t ht ht'
  exact h t (hac.trans_lt ht) (ht'.trans_le hdb)

private lemma ow_common_sectors {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    ∃ f₀ : OWForms, HasOrthantWidth f₀ φ ∧
      ∀ T : OWRays, IsOrthantTransversal f₀ T →
        ∃ x y z w : ℝ,
          0 < x ∧ x < φ ∧ φ < y ∧ y < 180 ∧
          180 < z ∧ z < 180 + φ ∧ 180 + φ < w ∧ w < 360 ∧
          OWFree (transversalSet T) x y ∧
          OWFree (transversalSet T) y z ∧
          OWFree (transversalSet T) z w ∧
          OWFree (transversalSet T) w (x + 360) := by
  refine ⟨owPair 0 φ, ow_pair_width hφ hφ90 0, ?_⟩
  intro T hT
  have hnarrow : ∀ v : Euc 2, ‖v‖ = 1 →
      v ∈ openOrthant (owPair 0 φ) ![true, false] →
      ∃ t : ℝ, 0 < t ∧ t < φ ∧ v = unitVecDeg t := by
    intro v hv hm
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := exists_angle_unitVecDeg hv
    have hp := hm 0
    have hn := hm 1
    simp [owPair, signVal] at hp hn
    have h := ow_narrow_angle (a := 0) hφ ht (by linarith) hp (by simpa using hn)
    exact ⟨t, h.1, by linarith [h.2], rfl⟩
  have hwide : ∀ v : Euc 2, ‖v‖ = 1 →
      v ∈ openOrthant (owPair 0 φ) ![true, true] →
      ∃ t : ℝ, φ < t ∧ t < 180 ∧ v = unitVecDeg t := by
    intro v hv hm
    obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := exists_angle_unitVecDeg hv
    have hp := hm 0
    have hp' := hm 1
    simp [owPair, signVal] at hp hp'
    obtain ⟨ht₀, ht₁⟩ := ow_first_half (a := 0) ht (by linarith) hp
    refine ⟨t, ?_, by linarith, rfl⟩
    by_contra! h
    rcases h.eq_or_lt with he | hl
    · rw [he, ow_side_self] at hp'
      linarith
    · have := ow_side_neg (a := φ) (t := t) (by linarith) hl
      linarith
  obtain ⟨x, hx, hx', hex⟩ :=
    hnarrow _ (hT ![true, false]).1 (hT ![true, false]).2
  obtain ⟨y, hy, hy', hey⟩ :=
    hwide _ (hT ![true, true]).1 (hT ![true, true]).2
  have hnz := ow_orthant_neg (hT ![false, true]).2
  have hnw := ow_orthant_neg (hT ![false, false]).2
  have e₁ : (fun i : Fin 2 => !(![false, true] i)) = ![true, false] := by
    funext i
    fin_cases i <;> rfl
  have e₂ : (fun i : Fin 2 => !(![false, false] i)) = ![true, true] := by
    funext i
    fin_cases i <;> rfl
  rw [e₁] at hnz
  rw [e₂] at hnw
  obtain ⟨z, hz, hz', hez⟩ :=
    hnarrow _ (by rw [norm_neg]; exact (hT ![false, true]).1) hnz
  obtain ⟨w, hw, hw', hew⟩ :=
    hwide _ (by rw [norm_neg]; exact (hT ![false, false]).1) hnw
  have hez' : T ![false, true] = unitVecDeg (z + 180) := by
    rw [ow_unit_neg, ← hez, neg_neg]
  have hew' : T ![false, false] = unitVecDeg (w + 180) := by
    rw [ow_unit_neg, ← hew, neg_neg]
  have hangle : ∀ t : ℝ, x < t → t < x + 360 →
      unitVecDeg t ∈ transversalSet T → t = y ∨ t = z + 180 ∨ t = w + 180 := by
    intro t ht ht' hm
    have uniq : ∀ a : ℝ, x ≤ a → a < x + 360 →
        unitVecDeg a = unitVecDeg t → t = a := by
      intro a ha ha' he
      rcases lt_trichotomy a t with h | h | h
      · exact (ow_ray_ne h (by linarith) he).elim
      · exact h.symm
      · exact (ow_ray_ne h (by linarith) he.symm).elim
    obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hm
    have he : σ = ![σ 0, σ 1] := by
      funext i
      fin_cases i <;> rfl
    rw [he] at hσ
    cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> rw [h₀, h₁] at hσ
    · rw [hew'] at hσ
      exact Or.inr (Or.inr (uniq _ (by linarith) (by linarith) hσ))
    · rw [hez'] at hσ
      exact Or.inr (Or.inl (uniq _ (by linarith) (by linarith) hσ))
    · rw [hex] at hσ
      exact (ow_ray_ne ht ht' hσ).elim
    · rw [hey] at hσ
      exact Or.inl (uniq _ (by linarith) (by linarith) hσ)
  refine ⟨x, y, z + 180, w + 180, hx, hx', hy, hy',
    by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩ <;>
    intro t ht ht' hm <;>
    rcases hangle t (by linarith) (by linarith) hm with h | h | h <;> linarith

private lemma ow_chain_count {q : ℕ} {δ : ℝ}
    (d : ℕ → Fin q → ℝ)
    (hstep : ∀ i : ℕ, ∀ a : ℝ, ∀ u v : Fin q,
      d i u ≤ a → d i v ≤ a →
      a - δ < d (i + 1) u → a - δ < d (i + 1) v → u = v)
    (i : ℕ) (a : ℝ) (ha : ∀ u, d i u ≤ a) (m : ℕ) :
    q ≤ (Finset.univ.filter fun u => d (i + m) u ≤ a - (m : ℝ) * δ).card + m := by
  induction m with
  | zero =>
    simpa [ha]
  | succ m ih =>
    let S := Finset.univ.filter fun u => d (i + m) u ≤ a - (m : ℝ) * δ
    let T := Finset.univ.filter fun u =>
      d (i + (m + 1)) u ≤ a - ((m + 1 : ℕ) : ℝ) * δ
    have hbad : ∀ u ∈ S, u ∉ T →
        a - (m : ℝ) * δ - δ < d (i + m + 1) u := by
      intro u _ hu
      have h : ¬ d (i + (m + 1)) u ≤ a - ((m + 1 : ℕ) : ℝ) * δ := by
        intro h
        exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      rw [← Nat.add_assoc] at h
      push_cast at h
      linarith
    have hcard : S.card ≤ T.card + 1 := by
      by_cases h : ∃ u ∈ S, u ∉ T
      · obtain ⟨u, hu, hut⟩ := h
        have hsub : S ⊆ insert u T := by
          intro v hv
          by_cases hvt : v ∈ T
          · exact Finset.mem_insert_of_mem hvt
          · have he := hstep (i + m) (a - (m : ℝ) * δ) u v
              (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
              (hbad u hu hut) (hbad v hv hvt)
            exact Finset.mem_insert.mpr (Or.inl he.symm)
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hsub : S ⊆ T := by
          intro u hu
          by_contra hut
          exact h ⟨u, hu, hut⟩
        exact (Finset.card_le_card hsub).trans (Nat.le_succ _)
    change q ≤ S.card + m at ih
    change q ≤ T.card + (m + 1)
    omega

private lemma ow_chain_reach {q : ℕ} {δ : ℝ}
    (d : ℕ → Fin q → ℝ)
    (hstep : ∀ i : ℕ, ∀ a : ℝ, ∀ u v : Fin q,
      d i u ≤ a → d i v ≤ a →
      a - δ < d (i + 1) u → a - δ < d (i + 1) v → u = v)
    (i : ℕ) (a : ℝ) (ha : ∀ u, d i u ≤ a) (m : ℕ) (hm : m < q) :
    ∃ u, d (i + m) u ≤ a - (m : ℝ) * δ := by
  have h := ow_chain_count d hstep i a ha m
  have hp : 0 < (Finset.univ.filter fun u =>
      d (i + m) u ≤ a - (m : ℝ) * δ).card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
  exact ⟨u, (Finset.mem_filter.mp hu).2⟩

private lemma ow_chain_bounds {q : ℕ} (hq : 2 ≤ q) {δ φ : ℝ}
    (d : ℕ → Fin q → ℝ)
    (hper : ∀ i j : ℕ, i % 4 = j % 4 → d i = d j)
    (hnarrow : ∀ i : ℕ, i % 2 = 0 → ∀ u, 0 < d i u ∧ d i u < φ)
    (hspread : ∀ i : ℕ, ∀ u v, d i u - d i v ≤ 90 - δ)
    (hstep : ∀ i : ℕ, ∀ a : ℝ, ∀ u v : Fin q,
      d i u ≤ a → d i v ≤ a →
      a - δ < d (i + 1) u → a - δ < d (i + 1) v → u = v) :
    δ ≤ orthantCliqueVal q φ := by
  let m := q - 1
  have hm : m < q := by dsimp [m]; omega
  have hm' : (m : ℝ) = (q : ℝ) - 1 := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have transfer : ∀ i : ℕ, ∀ a : ℝ, (∀ u, d i u ≤ a) →
      ∀ u, d (i + m) u ≤ a + (90 - (q : ℝ) * δ) := by
    intro i a ha u
    obtain ⟨v, hv⟩ := ow_chain_reach d hstep i a ha m hm
    rw [hm'] at hv
    linarith [hspread (i + m) u v]
  have hglobal : δ ≤ 90 / (q : ℝ) := by
    have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (d 0) hne
    have h₀ : ∀ v, d 0 v ≤ d 0 u := fun v => hu v (Finset.mem_univ _)
    have h₁ := transfer 0 _ h₀
    have h₂ := transfer _ _ h₁
    have h₃ := transfer _ _ h₂
    have h₄ := transfer _ _ h₃ u
    rw [hper (0 + m + m + m + m) 0 (by omega)] at h₄
    rw [le_div_iff₀ hq0]
    linarith
  have hstart : ∀ u, d 0 u ≤ φ :=
    fun u => (hnarrow 0 rfl u).2.le
  unfold orthantCliqueVal
  split
  · rename_i ho
    obtain ⟨u, hu⟩ := ow_chain_reach d hstep 0 φ hstart m hm
    have hme : (0 + m) % 2 = 0 := by
      obtain ⟨k, hk⟩ := ho
      dsimp [m]
      omega
    have hp := (hnarrow _ hme u).1
    rw [hm'] at hu
    refine le_min hglobal ?_
    rw [le_div_iff₀ (show 0 < (q : ℝ) - 1 by linarith)]
    linarith
  · rename_i ho
    have hme : (0 + m + m) % 2 = 0 := by omega
    have h₁ := transfer 0 φ hstart
    obtain ⟨u, hu⟩ := ow_chain_reach d hstep (0 + m) _ h₁ m hm
    have hp := (hnarrow _ hme u).1
    rw [hm'] at hu
    have hcombined : δ ≤ (90 + φ) / (2 * (q : ℝ) - 1) := by
      rw [le_div_iff₀ (show 0 < 2 * (q : ℝ) - 1 by linarith)]
      linarith
    split
    · rename_i he
      subst q
      norm_num at hglobal hcombined ⊢
      exact ⟨hglobal, hcombined⟩
    · rename_i hne
      have heven : q % 2 = 0 := by
        by_contra hn
        apply ho
        exact ⟨q / 2, by omega⟩
      have h3 : (3 : ℝ) ≤ q := by exact_mod_cast (show 3 ≤ q by omega)
      obtain ⟨v, hv⟩ := ow_chain_reach d hstep 0 φ hstart (q - 2) (by omega)
      have hvp := (hnarrow (0 + (q - 2)) (by omega) v).1
      rw [Nat.cast_sub hq, Nat.cast_ofNat] at hv
      refine le_min hglobal (le_min ?_ hcombined)
      rw [le_div_iff₀ (show 0 < (q : ℝ) - 2 by linarith)]
      linarith

private lemma ow_shared_free {q : ℕ} (R : Fin q → Finset (Euc 2))
    {δ : ℝ} (hδ : 0 < δ)
    (hedge : ∀ u v, u ≠ v → circularGapDeg (R u ∪ R v) ≤ 90 - δ)
    (u v : Fin q) (huv : u ≠ v) (a b : ℝ)
    (hu : OWFree (R u) a b) (hv : OWFree (R v) a b) :
    b - a ≤ 90 - δ := by
  have hg := hedge u v huv
  have hn := ow_gap_nonneg (R u ∪ R v)
  by_cases hab : a ≤ b
  · let c := min b (a + 360)
    have hac : a ≤ c := le_min hab (by linarith)
    have hcb : c ≤ b := min_le_left _ _
    have hca : c ≤ a + 360 := min_le_right _ _
    have h := ow_free_gap hac (by linarith)
      (ow_free_mono hu le_rfl hcb) (ow_free_mono hv le_rfl hcb)
    dsimp [c] at h
    rcases le_total b (a + 360) with hb | hb
    · rw [min_eq_left hb] at h
      linarith
    · rw [min_eq_right hb] at h
      linarith
  · linarith

private lemma ow_offset_step {q : ℕ} (R : Fin q → Finset (Euc 2))
    {δ : ℝ}
    (hfree : ∀ u v, u ≠ v → ∀ a b : ℝ, OWFree (R u) a b →
      OWFree (R v) a b → b - a ≤ 90 - δ)
    (A B : Fin q → ℝ) (s : ℝ)
    (hrow : ∀ u, OWFree (R u) (s + A u) (s + 90 + B u)) :
    ∀ a : ℝ, ∀ u v : Fin q, A u ≤ a → A v ≤ a →
      a - δ < B u → a - δ < B v → u = v := by
  intro a u v hu hv hu' hv'
  by_contra hne
  let b := s + 90 + min (B u) (B v)
  have h₁ : OWFree (R u) (s + a) b :=
    ow_free_mono (hrow u) (by linarith)
      (by dsimp [b]; linarith [min_le_left (B u) (B v)])
  have h₂ : OWFree (R v) (s + a) b :=
    ow_free_mono (hrow v) (by linarith)
      (by dsimp [b]; linarith [min_le_right (B u) (B v)])
  have h := hfree u v hne _ _ h₁ h₂
  have hm := lt_min hu' hv'
  dsimp [b] at h
  linarith

set_option maxHeartbeats 800000 in
private lemma ow_clique_obstruction {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    ∃ f₀ : OWForms, HasOrthantWidth f₀ φ ∧
      ∀ {q : ℕ}, 2 ≤ q →
        ∀ L : Fin q → OWRays, (∀ u, IsOrthantTransversal f₀ (L u)) →
          90 - orthantCliqueVal q φ ≤
            maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u)) := by
  obtain ⟨f₀, hf₀, hsec⟩ := ow_common_sectors hφ hφ90
  refine ⟨f₀, hf₀, ?_⟩
  intro q hq L hL
  let R : Fin q → Finset (Euc 2) := fun u => transversalSet (L u)
  let G : SimpleGraph (Fin q) := ⊤
  let δ := 90 - maxEdgeGap G R
  change 90 - orthantCliqueVal q φ ≤ maxEdgeGap G R
  by_cases hδ : δ ≤ 0
  · have hp := ow_clique_pos hφ hq
    dsimp [δ] at hδ
    linarith
  have hδ0 : 0 < δ := lt_of_not_ge hδ
  have hedge : ∀ u v, u ≠ v → circularGapDeg (R u ∪ R v) ≤ 90 - δ := by
    intro u v huv
    have hadj : G.Adj u v := huv
    have h := ow_le_edge R hadj
    dsimp [δ]
    linarith
  have hfree := ow_shared_free R hδ0 hedge
  choose x y z w hx hx' hy hy' hz hz' hw hw' hxy hyz hzw hwx
    using fun u => hsec (L u) (hL u)
  let d : ℕ → Fin q → ℝ := fun i u =>
    if i % 4 = 0 then x u
    else if i % 4 = 1 then y u - 90
    else if i % 4 = 2 then z u - 180
    else w u - 270
  have hper : ∀ i j : ℕ, i % 4 = j % 4 → d i = d j := by
    intro i j hij
    funext u
    simp only [d, hij]
  have hnarrow : ∀ i : ℕ, i % 2 = 0 → ∀ u, 0 < d i u ∧ d i u < φ := by
    intro i hi u
    have h : i % 4 = 0 ∨ i % 4 = 2 := by omega
    rcases h with h | h
    · simpa [d, h] using And.intro (hx u) (hx' u)
    · simp [d, h]
      constructor <;> linarith [hz u, hz' u]
  have hbefore : ∀ u, OWFree (R u) 0 (x u) := by
    intro u t ht ht' htmem
    apply hwx u (t + 360) (by linarith [hw' u]) (by linarith)
    rw [unitVecDeg_periodic]
    exact htmem
  have hspread : ∀ i : ℕ, ∀ u v, d i u - d i v ≤ 90 - δ := by
    intro i u v
    by_cases huv : v = u
    · subst v
      have hn := ow_edge_nonneg G R
      dsimp [δ]
      linarith
    have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h₁ : OWFree (R v) (x v) (x u) :=
        ow_free_mono (hxy v) le_rfl (by linarith [hx' u, hy v])
      have h₂ := ow_free_mono (hbefore u) (hx v).le le_rfl
      simpa [d, h] using hfree v u huv _ _ h₁ h₂
    · have h₁ : OWFree (R v) (y v) (y u) :=
        ow_free_mono (hyz v) le_rfl (by linarith [hy' u, hz v])
      have h₂ : OWFree (R u) (y v) (y u) :=
        ow_free_mono (hxy u) (by linarith [hx' u, hy v]) le_rfl
      have hh := hfree v u huv _ _ h₁ h₂
      simp [d, h]
      linarith
    · have h₁ : OWFree (R v) (z v) (z u) :=
        ow_free_mono (hzw v) le_rfl (by linarith [hz' u, hw v])
      have h₂ : OWFree (R u) (z v) (z u) :=
        ow_free_mono (hyz u) (by linarith [hy' u, hz v]) le_rfl
      have hh := hfree v u huv _ _ h₁ h₂
      simp [d, h]
      linarith
    · have h₁ : OWFree (R v) (w v) (w u) :=
        ow_free_mono (hwx v) le_rfl (by linarith [hw' u, hx v])
      have h₂ : OWFree (R u) (w v) (w u) :=
        ow_free_mono (hzw u) (by linarith [hz' u, hw v]) le_rfl
      have hh := hfree v u huv _ _ h₁ h₂
      simp [d, h]
      linarith
  have hrow : ∀ i : ℕ, ∃ s : ℝ, ∀ u,
      OWFree (R u) (s + d i u) (s + 90 + d (i + 1) u) := by
    intro i
    have hmod : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h' : (i + 1) % 4 = 1 := by omega
      refine ⟨0, ?_⟩
      intro u
      simp only [d, h, h']
      norm_num
      exact ow_free_mono (hxy u) (by linarith) (by linarith)
    · have h' : (i + 1) % 4 = 2 := by omega
      refine ⟨90, ?_⟩
      intro u
      norm_num [d, h, h']
      exact ow_free_mono (hyz u) (by linarith) (by linarith)
    · have h' : (i + 1) % 4 = 3 := by omega
      refine ⟨180, ?_⟩
      intro u
      norm_num [d, h, h']
      exact ow_free_mono (hzw u) (by linarith) (by linarith)
    · have h' : (i + 1) % 4 = 0 := by omega
      refine ⟨270, ?_⟩
      intro u
      norm_num [d, h, h']
      exact ow_free_mono (hwx u) (by linarith) (by linarith)
  have hbound : δ ≤ orthantCliqueVal q φ := by
    apply ow_chain_bounds hq d hper hnarrow hspread
    intro i
    obtain ⟨s, hs⟩ := hrow i
    exact ow_offset_step R hfree (d i) (d (i + 1)) s hs
  dsimp [δ] at hbound
  linarith

private lemma ow_clique (φ : ℝ) (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    (∀ q : ℕ, 2 ≤ q →
      deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ ∧
      deltaOrthWidthAntipodal φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ) ∧
    ∃ f₀ : OWForms, HasOrthantWidth f₀ φ ∧
      ∀ q : ℕ, 2 ≤ q →
        sInf {m : ℝ | ∃ L : Fin q → OWRays,
          (∀ u, IsOrthantTransversal f₀ (L u)) ∧
          m = maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u))} =
          90 - orthantCliqueVal q φ := by
  obtain ⟨f₀, hf₀, hbad⟩ := ow_clique_obstruction hφ hφ90
  have hmain : ∀ q : ℕ, 2 ≤ q →
      deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ ∧
      deltaOrthWidthAntipodal φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ ∧
      sInf {m : ℝ | ∃ L : Fin q → OWRays,
        (∀ u, IsOrthantTransversal f₀ (L u)) ∧
        m = maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u))} =
        90 - orthantCliqueVal q φ := by
    intro q hq
    obtain ⟨hu, hua, hc⟩ := ow_le_of_obstruction hφ (⊤ : SimpleGraph (Fin q))
      (fun _ => f₀) (fun _ => hf₀) (hbad hq)
    obtain ⟨hl, hla⟩ := ow_gain_of_design (⊤ : SimpleGraph (Fin q)) f₀ hf₀
      (ow_clique_design hφ hφ90 hq) (ow_clique_pos hφ hq)
    refine ⟨le_antisymm hu hl, le_antisymm hua hla, le_antisymm ?_ hc⟩
    have hw := ow_cost_le_worst (⊤ : SimpleGraph (Fin q))
      (ow_exists_transversal hφ) (f := fun _ => f₀) (fun _ => hf₀)
    change orthantCliqueVal q φ ≤
      90 - owWorst φ (⊤ : SimpleGraph (Fin q)) IsOrthantTransversal at hl
    exact hw.trans (by linarith)
  exact ⟨fun q hq => ⟨(hmain q hq).1, (hmain q hq).2.1⟩,
    f₀, hf₀, fun q hq => (hmain q hq).2.2⟩

private lemma ow_free_window {φ : ℝ} {L : Finset (Euc 2)}
    {x y z w : ℝ} (hx : 0 < x) (hx' : x < φ)
    (hz : 180 < z) (hz' : z < 180 + φ)
    (hxy : OWFree L x y) (hyz : OWFree L y z)
    (hzw : OWFree L z w) (hwx : OWFree L w (x + 360)) :
    ∃ (i : Fin 4) (t : ℝ), 0 < t ∧ t < φ ∧
      OWFree L (90 * (i.val : ℝ) + t) (90 * (i.val : ℝ) + t + 90) := by
  by_cases h₀ : x + 90 ≤ y
  · refine ⟨0, x, hx, hx', ?_⟩
    norm_num
    exact ow_free_mono hxy le_rfl h₀
  by_cases h₁ : y + 90 ≤ z
  · refine ⟨1, z - 180, by linarith, by linarith, ?_⟩
    norm_num
    exact ow_free_mono hyz (by linarith) (by linarith)
  by_cases h₂ : z + 90 ≤ w
  · refine ⟨2, z - 180, by linarith, by linarith, ?_⟩
    norm_num
    exact ow_free_mono hzw (by linarith) (by linarith)
  · refine ⟨3, x, hx, hx', ?_⟩
    norm_num
    exact ow_free_mono hwx (by linarith) (by linarith)

private lemma ow_nonbip_upper {V : Type} [Fintype V] {φ : ℝ}
    (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    (G : SimpleGraph V) (he : HasEdge G) (hnb : ¬ IsBipartite G) :
    deltaOrthWidth φ G ≤ 8 * φ / (finChromaticNumber G : ℝ) := by
  obtain ⟨f₀, hf₀, hsec⟩ := ow_common_sectors hφ hφ90
  obtain ⟨hq, _⟩ := ow_finite_coloring G he
  let q := finChromaticNumber G
  have hq0 : (0 : ℝ) < q := by
    exact_mod_cast (show 0 < finChromaticNumber G by omega)
  apply (ow_le_of_obstruction hφ G (fun _ => f₀) (fun _ => hf₀)
    (b := 8 * φ / (q : ℝ)) ?_).1
  intro L hL
  let R : V → Finset (Euc 2) := fun u => transversalSet (L u)
  let δ := 90 - maxEdgeGap G R
  change 90 - 8 * φ / (q : ℝ) ≤ maxEdgeGap G R
  by_cases hδ : δ ≤ 0
  · have hp : 0 < 8 * φ / (q : ℝ) := by positivity
    dsimp [δ] at hδ
    linarith
  have hδ0 : 0 < δ := lt_of_not_ge hδ
  choose x y z w hx hx' hy hy' hz hz' hw hw' hxy hyz hzw hwx
    using fun u => hsec (L u) (hL u)
  have hedge : ∀ u v, G.Adj u v → circularGapDeg (R u ∪ R v) ≤ 90 - δ := by
    intro u v huv
    have h := ow_le_edge R huv
    dsimp [δ]
    linarith
  have hδφ : δ ≤ φ / 2 := by
    by_contra! hh
    let c : V → Fin 2 := fun u => if y u ≤ 90 + φ / 2 then 0 else 1
    have hc : ∀ u v, G.Adj u v → c u ≠ c v := by
      intro u v huv heq
      have hg := hedge u v huv
      by_cases hu : y u ≤ 90 + φ / 2
      · have hv : y v ≤ 90 + φ / 2 := by
          by_contra hn
          simp [c, hu, hn] at heq
        have hl : OWFree (R u) (90 + φ / 2) 180 :=
          ow_free_mono (hyz u) hu (hz u).le
        have hr : OWFree (R v) (90 + φ / 2) 180 :=
          ow_free_mono (hyz v) hv (hz v).le
        have := ow_free_gap (by linarith) (by linarith) hl hr
        linarith
      · have hv : ¬ y v ≤ 90 + φ / 2 := by
          intro hn
          simp [c, hu, hn] at heq
        have hl : OWFree (R u) φ (90 + φ / 2) :=
          ow_free_mono (hxy u) (hx' u).le (by linarith)
        have hr : OWFree (R v) φ (90 + φ / 2) :=
          ow_free_mono (hxy v) (hx' v).le (by linarith)
        have := ow_free_gap (by linarith) (by linarith) hl hr
        linarith
    exact hnb ⟨⟨c, fun {u v} huv => hc u v huv⟩⟩
  choose i t ht ht' hfree using fun u =>
    ow_free_window (hx u) (hx' u) (hz u) (hz' u) (hxy u) (hyz u) (hzw u) (hwx u)
  let N : ℕ := ⌊φ / δ⌋₊ + 1
  have hN : (N : ℝ) ≤ φ / δ + 1 := by
    dsimp [N]
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity : 0 ≤ φ / δ)) _
  have hb : ∀ u, ⌊t u / δ⌋₊ < N := by
    intro u
    have h := Nat.floor_mono (div_le_div_of_nonneg_right (ht' u).le hδ0.le)
    exact Nat.lt_succ_of_le h
  let c : V → Fin 4 × Fin N := fun u => (i u, ⟨⌊t u / δ⌋₊, hb u⟩)
  have hc : ∀ u v, G.Adj u v → c u ≠ c v := by
    intro u v huv heq
    have hi : i u = i v := congrArg Prod.fst heq
    have hbin : ⌊t u / δ⌋₊ = ⌊t v / δ⌋₊ :=
      congrArg (fun a : Fin 4 × Fin N => a.2.val) heq
    have htu := Nat.floor_le (div_nonneg (ht u).le hδ0.le)
    have htv := Nat.floor_le (div_nonneg (ht v).le hδ0.le)
    have htu' := Nat.lt_floor_add_one (t u / δ)
    have htv' := Nat.lt_floor_add_one (t v / δ)
    rw [hbin] at htu htu'
    have huv' : t u - t v < δ := by
      have hd : t u / δ - t v / δ < 1 := by linarith
      rw [← sub_div, div_lt_iff₀ hδ0] at hd
      linarith
    have hvu' : t v - t u < δ := by
      have hd : t v / δ - t u / δ < 1 := by linarith
      rw [← sub_div, div_lt_iff₀ hδ0] at hd
      linarith
    have hu : OWFree (R u) (90 * ((i v).val : ℝ) + t u)
        (90 * ((i v).val : ℝ) + t u + 90) := by
      simpa only [hi] using hfree u
    have hv : OWFree (R v) (90 * ((i v).val : ℝ) + t v)
        (90 * ((i v).val : ℝ) + t v + 90) := hfree v
    have hg := hedge u v huv
    rcases le_total (t u) (t v) with h | h
    · have hl := ow_free_mono hu
        (show 90 * ((i v).val : ℝ) + t u ≤ 90 * ((i v).val : ℝ) + t v by linarith)
        le_rfl
      have hr := ow_free_mono hv le_rfl
        (show 90 * ((i v).val : ℝ) + t u + 90 ≤
          90 * ((i v).val : ℝ) + t v + 90 by linarith)
      have := ow_free_gap (by linarith) (by linarith) hl hr
      linarith
    · have hl := ow_free_mono hu le_rfl
        (show 90 * ((i v).val : ℝ) + t v + 90 ≤
          90 * ((i v).val : ℝ) + t u + 90 by linarith)
      have hr := ow_free_mono hv
        (show 90 * ((i v).val : ℝ) + t v ≤ 90 * ((i v).val : ℝ) + t u by linarith)
        le_rfl
      have := ow_free_gap (by linarith) (by linarith) hl hr
      linarith
  have hcolor : G.Colorable (Fintype.card (Fin 4 × Fin N)) := by
    let e := Fintype.equivFin (Fin 4 × Fin N)
    exact ⟨⟨fun u => e (c u), fun {u v} huv => e.injective.ne (hc u v huv)⟩⟩
  have hcard : q ≤ 4 * N := by
    have hle : finChromaticNumber G ≤ Fintype.card (Fin 4 × Fin N) :=
      Nat.sInf_le (s := {k : ℕ | G.Colorable k}) hcolor
    simpa [q] using hle
  have hcard' : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hcard
  have hbound : (q : ℝ) ≤ 4 * (φ / δ + 1) := by linarith
  have hm := mul_le_mul_of_nonneg_right hbound hδ0.le
  have hmul : (q : ℝ) * δ ≤ 8 * φ := by
    have heq : 4 * (φ / δ + 1) * δ = 4 * (φ + δ) := by
      field_simp
      <;> ring
    rw [heq] at hm
    linarith
  have hh : δ ≤ 8 * φ / (q : ℝ) := by
    rw [le_div_iff₀ hq0]
    linarith
  dsimp [δ] at hh
  linarith

private lemma ow_near_narrow {φ a ε θ : ℝ} {f : OWForms}
    (hn : ∀ T : OWRays, IsOrthantTransversal f T →
      ∃ σ : Fin 2 → Bool, ∀ t : ℝ, T σ = unitVecDeg t →
        ∃ z : ℤ, a + 360 * (z : ℝ) < t ∧ t < a + φ + 360 * (z : ℝ))
    {T : OWRays} (hT : IsOrthantTransversal f T)
    (hnear : NearCrossDeg θ ε (transversalSet T)) :
    ∃ z : ℤ, θ - ε - φ < a + 90 * (z : ℝ) ∧ a + 90 * (z : ℝ) < θ + ε := by
  obtain ⟨σ, hσ⟩ := hn T hT
  obtain ⟨p, hp, hclose⟩ := hnear
  have hm : T σ ∈ transversalSet T := Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩
  rw [hp] at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  obtain ⟨z, hz, hz'⟩ := hσ (p j) hj.symm
  obtain ⟨w, hw⟩ := hclose j
  obtain ⟨hw₁, hw₂⟩ := abs_lt.mp hw
  refine ⟨4 * z + 4 * w - (j.val : ℤ), ?_, ?_⟩ <;> push_cast <;> linarith

private lemma ow_forcing_grid {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {k : ℕ} (hk : 1 < k) (hsmall : ((k - 1 : ℕ) : ℝ) * φ < 90) :
    ∃ (m : ℕ) (ε : ℝ) (f : Fin m → OWForms),
      1 ≤ m ∧ 0 < ε ∧ (∀ i, HasOrthantWidth (f i) φ) ∧
      ∀ θ : Fin (k - 1) → ℝ, ∃ i : Fin m, ∀ T : OWRays,
        IsOrthantTransversal (f i) T →
          ∀ j : Fin (k - 1), ¬ NearCrossDeg (θ j) ε (transversalSet T) := by
  let l := k - 1
  have hl : 0 < l := by dsimp [l]; omega
  have hsmall' : (l : ℝ) * φ < 90 := hsmall
  have hden : 0 < 90 - (l : ℝ) * φ := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (φ / (90 - (l : ℝ) * φ))
  have hn' := (div_lt_iff₀ hden).mp hn
  have hn0 : 0 < n := by
    have : (0 : ℝ) < n := lt_trans (by positivity) hn
    exact_mod_cast this
  let m := l * n + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let D : ℝ := 90 / (m : ℝ)
  have hD : 0 < D := by dsimp [D]; positivity
  have hDm : D * (m : ℝ) = 90 := div_mul_cancel₀ _ hm'.ne'
  have hwidth : φ < D * (n : ℝ) := by
    dsimp [D]
    rw [div_mul_eq_mul_div, lt_div_iff₀ hm']
    dsimp [m]
    push_cast
    nlinarith
  let ε := (D * (n : ℝ) - φ) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε' : φ + 2 * ε < D * (n : ℝ) := by dsimp [ε]; linarith
  choose f hf hfn using fun i : Fin m => ow_model hφ hφ90 (D * (i.val : ℝ))
  refine ⟨m, ε, f, hm, hε, hf, ?_⟩
  intro θ
  by_contra! h
  choose T hT j hj using h
  have hh : ∀ i : Fin m, ∃ z : ℤ,
      θ (j i) - ε - φ < D * ((i.val : ℝ) + (m : ℝ) * (z : ℝ)) ∧
      D * ((i.val : ℝ) + (m : ℝ) * (z : ℝ)) < θ (j i) + ε := by
    intro i
    obtain ⟨z, hz, hz'⟩ := ow_near_narrow (hfn i) (hT i) (hj i)
    refine ⟨z, ?_⟩
    rw [mul_add, ← mul_assoc, hDm]
    exact ⟨hz, hz'⟩
  choose z hz hz' using hh
  let A : Fin m → ℤ := fun i => (i.val : ℤ) + (m : ℤ) * z i
  let b : Fin (k - 1) → ℤ := fun r => ⌊(θ r - ε - φ) / D⌋
  have hA : ∀ i, b (j i) < A i ∧ A i ≤ b (j i) + (n : ℤ) := by
    intro i
    have ha : (A i : ℝ) = (i.val : ℝ) + (m : ℝ) * (z i : ℝ) := by
      dsimp [A]
      push_cast
      rfl
    have h₁ : (b (j i) : ℝ) ≤ (θ (j i) - ε - φ) / D := Int.floor_le _
    have h₂ : (θ (j i) - ε - φ) / D < (b (j i) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have h₃ : (θ (j i) - ε - φ) / D < (A i : ℝ) := by
      rw [div_lt_iff₀ hD, ha, mul_comm]
      exact hz i
    have h₄ : (A i : ℝ) - (n : ℝ) < (θ (j i) - ε - φ) / D := by
      rw [lt_div_iff₀ hD, ha]
      nlinarith [hz' i]
    have h₅ : (A i : ℝ) < (b (j i) : ℝ) + (n : ℝ) + 1 := by linarith
    have h₆ : A i < b (j i) + (n : ℤ) + 1 := by exact_mod_cast h₅
    exact ⟨by exact_mod_cast h₁.trans_lt h₃, by omega⟩
  let index : Fin m → Fin n := fun i =>
    ⟨(A i - b (j i) - 1).toNat, by
      have := hA i
      omega⟩
  let e : Fin m → Fin (k - 1) × Fin n := fun i => (j i, index i)
  have hinj : Function.Injective e := by
    intro i i' he
    have hjj : j i = j i' := congrArg Prod.fst he
    have hii : (index i).val = (index i').val :=
      congrArg (fun p : Fin (k - 1) × Fin n => p.2.val) he
    have ha := hA i
    have ha' := hA i'
    dsimp [index] at hii
    rw [hjj] at hii ha
    have heA : A i = A i' := by omega
    dsimp [A] at heA
    have hi : (i.val : ℤ) < m := by exact_mod_cast i.isLt
    have hi' : (i'.val : ℤ) < m := by exact_mod_cast i'.isLt
    have hm0 : (0 : ℤ) ≤ m := by positivity
    have hi0 : (0 : ℤ) ≤ i.val := by positivity
    have hi0' : (0 : ℤ) ≤ i'.val := by positivity
    have hez : z i = z i' := by
      rcases lt_trichotomy (z i) (z i') with hh' | hh' | hh'
      · have hmz := mul_le_mul_of_nonneg_left
          (show z i + 1 ≤ z i' by omega) hm0
        nlinarith
      · exact hh'
      · have hmz := mul_le_mul_of_nonneg_left
          (show z i' + 1 ≤ z i by omega) hm0
        nlinarith
    rw [hez] at heA
    apply Fin.ext
    omega
  have hcard := Fintype.card_le_of_injective e hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  change l * n + 1 ≤ l * n at hcard
  omega

private lemma ow_forcing_family {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    ∃ (m : ℕ) (ε : ℝ) (f : Fin m → OWForms),
      1 ≤ m ∧ 0 < ε ∧ (∀ i, HasOrthantWidth (f i) φ) ∧
      (1 < kOrth φ → ∀ θ : Fin (kOrth φ - 1) → ℝ, ∃ i : Fin m,
        ∀ T : OWRays, IsOrthantTransversal (f i) T →
          ∀ j : Fin (kOrth φ - 1), ¬ NearCrossDeg (θ j) ε (transversalSet T)) := by
  by_cases hk : 1 < kOrth φ
  · have hsmall : ((kOrth φ - 1 : ℕ) : ℝ) * φ < 90 := by
      have hceil := Nat.ceil_lt_add_one (show 0 ≤ 90 / φ by positivity)
      change (kOrth φ : ℝ) < 90 / φ + 1 at hceil
      rw [Nat.cast_sub (by omega : 1 ≤ kOrth φ), Nat.cast_one]
      exact (lt_div_iff₀ hφ).mp (by linarith)
    obtain ⟨m, ε, f, hm, hε, hf, hforce⟩ := ow_forcing_grid hφ hφ90 hk hsmall
    exact ⟨m, ε, f, hm, hε, hf, fun _ => hforce⟩
  · obtain ⟨f, hf, _⟩ := ow_model hφ hφ90 0
    exact ⟨1, 1, fun _ => f, le_rfl, by norm_num, fun _ => hf, fun h => (hk h).elim⟩

private lemma ow_large_q {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) :
    ∃ Q₀ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, Q₀ ≤ q →
      deltaOrthWidth φ (completeMultipartiteGraph q k) =
        90 / ((q : ℝ) * (kOrth φ : ℝ)) ∧
      deltaOrthWidthAntipodal φ (completeMultipartiteGraph q k) =
        90 / ((q : ℝ) * (kOrth φ : ℝ)) := by
  obtain ⟨m, ε, f, hm, hε, hf, hforce⟩ := ow_forcing_family hφ hφ90
  obtain ⟨N, hN⟩ := exists_nat_gt (1080 / ε)
  refine ⟨max 2 N, m, hm, ?_⟩
  intro q hq
  have hq2 : 2 ≤ q := (le_max_left _ _).trans hq
  have hNq : N ≤ q := (le_max_right _ _).trans hq
  have hqε : 1080 / ε < (q : ℝ) := hN.trans_le (by exact_mod_cast hNq)
  let Valid : Fin m → Finset (Euc 2) → Prop := fun i S =>
    ∃ T : OWRays, IsOrthantTransversal (f i) T ∧ S = transversalSet T
  have hfour : ∀ i S, Valid i S → S.card = 4 ∧ ∀ v ∈ S, ‖v‖ = 1 := by
    rintro i _ ⟨T, hT, rfl⟩
    exact ow_card hT
  have hforce' : 1 < kOrth φ → ∀ θ : Fin (kOrth φ - 1) → ℝ, ∃ i : Fin m,
      ∀ S, Valid i S → ∀ j : Fin (kOrth φ - 1), ¬ NearCrossDeg (θ j) ε S := by
    intro hk θ
    obtain ⟨i, hi⟩ := hforce hk θ
    refine ⟨i, ?_⟩
    rintro _ ⟨T, hT, rfl⟩
    exact hi T hT
  have hbad : ∀ L : Fin q × Fin m → OWRays,
      (∀ u, IsOrthantTransversal (f u.2) (L u)) →
      90 - 90 / ((q : ℝ) * (kOrth φ : ℝ)) ≤
        maxEdgeGap (completeMultipartiteGraph q m) (fun u => transversalSet (L u)) := by
    intro L hL
    apply lem_k_forcing hm Valid hfour (kOrth φ) (ow_k_bounds hφ hφ90).1
      ε hε hforce' q hq2 hqε
    intro c i
    exact ⟨L (c, i), hL _, rfl⟩
  have hcol : (completeMultipartiteGraph q m).Colorable q :=
    ⟨⟨Prod.fst, fun {_ _} h => h⟩⟩
  obtain ⟨hl, hla⟩ := ow_grid_gain hφ hφ90 hq2 _ hcol
  obtain ⟨hu, hua, _⟩ := ow_le_of_obstruction hφ (completeMultipartiteGraph q m)
    (fun u => f u.2) (fun u => hf u.2) hbad
  exact ⟨le_antisymm hu hl, le_antisymm hua hla⟩

private lemma ow_chromatic {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {V : Type} [Fintype V] (G : SimpleGraph V) (he : HasEdge G) :
    let q := finChromaticNumber G
    φ / (2 * (q : ℝ)) ≤ 90 / ((q : ℝ) * (kOrth φ : ℝ)) ∧
    90 / ((q : ℝ) * (kOrth φ : ℝ)) ≤ deltaOrthWidth φ G ∧
    (¬ IsBipartite G → deltaOrthWidth φ G ≤ 8 * φ / (q : ℝ)) := by
  obtain ⟨hq, hc⟩ := ow_finite_coloring G he
  exact ⟨ow_chromatic_arith hφ hφ90 _, (ow_grid_gain hφ hφ90 hq G hc).1,
    ow_nonbip_upper hφ hφ90 G he⟩

private lemma ow_choose_below {V : Type} {φ b : ℝ} (hφ : 0 < φ)
    (G : SimpleGraph V) (f : V → OWForms) (hf : ∀ u, HasOrthantWidth (f u) φ)
    (hb : orthantGapWidth φ G < b) :
    ∃ L : V → OWRays, (∀ u, IsOrthantTransversal (f u) (L u)) ∧
      maxEdgeGap G (fun u => transversalSet (L u)) < b := by
  have hcost : owCost G IsOrthantTransversal f < b :=
    lt_of_le_of_lt (ow_cost_le_worst G (ow_exists_transversal hφ) hf) hb
  by_contra! hn
  apply (not_le_of_gt hcost)
  unfold owCost
  apply le_csInf
  · choose L hL using fun u => ow_exists_transversal hφ (f u) (hf u)
    exact ⟨_, L, hL, rfl⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact hn L hL

private lemma ow_margin {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {α b : ℝ} (hα : 0 ≤ α) (hb : 0 ≤ b)
    (hs : b + α < 180) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Euc (n + 2), HasRestrictedNormalArcBound π K z α →
      ∀ L : Finset (Euc 2), L.Nonempty → (∀ d ∈ L, ‖d‖ = 1) →
        circularGapDeg L ≤ b →
        ∃ d ∈ L, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c := by
  let β := degToRad (α / 2)
  let γ := Real.cos (degToRad (b / 2))
  have hpi := Real.pi_pos
  have hβ0 : 0 ≤ β := by
    dsimp [β, degToRad]
    positivity
  have hβlt : β < Real.pi / 2 := by
    dsimp [β, degToRad]
    nlinarith [mul_lt_mul_of_pos_right (show α < 180 by linarith) hpi]
  have hγ : Real.sin β < γ := by
    rw [← Real.cos_pi_div_two_sub]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi
    · dsimp [degToRad]
      positivity
    · linarith
    · dsimp [β, degToRad]
      nlinarith [mul_lt_mul_of_pos_right hs hpi]
  have hγle : γ ≤ 1 := Real.cos_le_one _
  have hpos : 0 < Real.cos (Real.arccos γ + β) := by
    have harg : Real.arccos γ < Real.pi / 2 - β := by
      rw [← Real.cos_pi_div_two_sub] at hγ
      by_contra! hh
      have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
        (show 0 ≤ Real.pi / 2 - β by linarith) (Real.arccos_le_pi γ) hh
      have hγlo : -1 ≤ γ := Real.neg_one_le_cos _
      rw [Real.cos_arccos hγlo hγle] at hcos
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.arccos_nonneg γ], by linarith⟩
  refine ⟨_, hpos, ?_⟩
  intro z hz L hL hunit hgap
  exact cap_margin_test π ι hβ0 hβlt hz hL hunit hγ
    (cos_half_gap_le_centeredInradius hL hb (by linarith) hgap)

private lemma ow_fiber_coords {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p)
    (hC : IsConvexBody (ι ⁻¹' fiberInKer π K z₀)) :
    HasFullFiber π K p ∧
      ∀ z ∈ fiber π K p, ∃ v ∈ ι ⁻¹' fiberInKer π K z₀,
        z = z₀ + (ι v : Euc (n + 2)) ∧
        ∀ d : Euc 2, Illuminates (ι ⁻¹' fiberInKer π K z₀) d v →
          RelIlluminates (fiber π K p) (ι d) z := by
  let C := ι ⁻¹' fiberInKer π K z₀
  let j : Euc 2 →ₗ[ℝ] Euc (n + 2) :=
    (LinearMap.ker π).subtype.comp ι.toLinearEquiv.toLinearMap
  let A : Euc 2 →ᵃ[ℝ] Euc (n + 2) :=
    { toFun := fun v => z₀ + j v
      linear := j
      map_vadd' := by
        intro x y
        simp only [vadd_eq_add, map_add]
        abel }
  let Φ : Euc 2 →ᵃⁱ[ℝ] Euc (n + 2) :=
    ⟨A, fun v => ι.norm_map v⟩
  have hΦ : ∀ v, Φ v = z₀ + (ι v : Euc (n + 2)) := fun _ => rfl
  have hp₀ : π z₀ = p := hz₀.2
  have he : Φ '' C = fiber π K p := by
    ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨hv, ?_⟩
      change π (z₀ + (ι v : Euc (n + 2))) = p
      rw [map_add, hp₀, LinearMap.mem_ker.mp (ι v).property, add_zero]
    · intro hz
      have hp : π z = p := hz.2
      let w : LinearMap.ker π :=
        ⟨z - z₀, LinearMap.mem_ker.mpr (by rw [map_sub, hp, hp₀, sub_self])⟩
      have hw : z₀ + (w : Euc (n + 2)) = z := by
        change z₀ + (z - z₀) = z
        abel
      refine ⟨ι.symm w, ?_, ?_⟩
      · change z₀ + (ι (ι.symm w) : Euc (n + 2)) ∈ K
        rw [ι.apply_symm_apply, hw]
        exact hz.1
      · rw [hΦ, ι.apply_symm_apply, hw]
  constructor
  · refine ⟨z₀, hz₀, ?_⟩
    have him : ι.toLinearEquiv.toAffineEquiv '' C = fiberInKer π K z₀ := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact hv
      · intro hw
        refine ⟨ι.symm w, ?_, ι.apply_symm_apply w⟩
        change ι (ι.symm w) ∈ fiberInKer π K z₀
        rwa [ι.apply_symm_apply]
    rw [← him]
    exact hC.affine_image _
  · intro z hz
    have hz' : z ∈ Φ '' C := by rwa [he]
    obtain ⟨v, hv, rfl⟩ := hz'
    refine ⟨v, hv, hΦ v, ?_⟩
    intro d hd
    obtain ⟨hd₀, s, hs, hvs⟩ :=
      (relIlluminates_iff_illuminates_of_isConvexBody hC d v).mpr hd
    refine ⟨?_, s, hs, ?_⟩
    · intro h
      have heq : ι d = 0 := Subtype.ext h
      exact hd₀ (ι.injective (heq.trans (map_zero ι).symm))
    · rw [← he, Φ.intrinsicInterior_image]
      refine ⟨v + s • d, hvs, ?_⟩
      change z₀ + j (v + s • d) = (z₀ + j v) + s • j d
      rw [map_add, map_smul, add_assoc]

private lemma ow_fiber_transport {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {f : OWForms}
    (hf : HasFiberOrthantTransversalWith π K p ι f)
    {T : OWRays} (hT : IsOrthantTransversal f T) :
    HasFullFiber π K p ∧
      ∀ z ∈ fiber π K p, ∃ d ∈ transversalSet T,
        RelIlluminates (fiber π K p) (ι d) z := by
  obtain ⟨z₀, hz₀, hC⟩ := hf
  obtain ⟨hfull, hcoords⟩ := ow_fiber_coords π ι hz₀ hC.2.1
  have hall : IlluminatesSet (ι ⁻¹' fiberInKer π K z₀) (transversalSet T)
      (ι ⁻¹' fiberInKer π K z₀) := by
    apply illuminates_of_illuminates_extremePoints hC.2.1
    intro v hv
    exact hC.2.2 T hT v (hC.2.1.extremePoints_subset_frontier hv)
  refine ⟨hfull, ?_⟩
  intro z hz
  obtain ⟨v, hv, _, hrel⟩ := hcoords z hz
  obtain ⟨d, hd, hdv⟩ := hall v hv
  exact ⟨d, hd, hrel d hdv⟩

private lemma ow_arc_pullback (ρ : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90) (a : ℝ) :
    ∃ b : ℝ, ∀ v ∈ openArcDeg b φ, ρ v ∈ openArcDeg a φ := by
  let m := a + φ / 2
  obtain ⟨t, _, ht⟩ := exists_angle_unitVecDeg
    (u := ρ.symm (unitVecDeg m)) (by rw [ρ.symm.norm_map, unitVecDeg_norm])
  have he : ρ (unitVecDeg t) = unitVecDeg m := by
    rw [← ht, ρ.apply_symm_apply]
  refine ⟨t - φ / 2, ?_⟩
  rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩
  let β := 2 * |s - t|
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hβφ : β < φ := by
    have : |s - t| < φ / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
    dsimp [β]
    linarith
  have hβ' : β ≤ 360 := by linarith
  have hm : unitVecDeg s ∈ closedArcDeg (t - β / 2) β := by
    refine ⟨s, ⟨?_, ?_⟩, rfl⟩ <;> dsimp [β] <;>
      linarith [le_abs_self (s - t), neg_le_abs (s - t)]
  rw [closedArcDeg_eq_inner_cap t β hβ hβ'] at hm
  have hm' : ρ (unitVecDeg s) ∈ closedArcDeg (m - β / 2) β := by
    rw [closedArcDeg_eq_inner_cap m β hβ hβ']
    refine ⟨by rw [ρ.norm_map, unitVecDeg_norm], ?_⟩
    rw [← he, ρ.inner_map_map]
    exact hm.2
  obtain ⟨u, ⟨hu, hu'⟩, heu⟩ := hm'
  dsimp [m] at hu hu'
  exact ⟨u, ⟨by linarith, by linarith⟩, heu⟩

private lemma ow_pullback_forms (ρ : Euc 2 ≃ₗᵢ[ℝ] Euc 2)
    {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {f : OWForms} (hf : HasOrthantWidth f φ)
    {C : Set (Euc 2)} (hC : IsOrthantTransversalBody f C) :
    ∃ g : OWForms, HasOrthantWidth g φ ∧ IsOrthantTransversalBody g (ρ ⁻¹' C) := by
  let g : OWForms := fun i => (f i).comp ρ.toLinearEquiv.toLinearMap
  have hgi : LinearIndependent ℝ g := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc
    apply Fintype.linearIndependent_iff.mp hf.1 c
    apply LinearMap.ext
    intro v
    have he := congrArg (fun F : Euc 2 →ₗ[ℝ] ℝ => F (ρ.symm v)) hc
    simpa [Fin.sum_univ_two, g] using he
  have hgw : HasOrthantWidth g φ := by
    refine ⟨hgi, ?_⟩
    intro σ
    obtain ⟨a, ha⟩ := hf.2 σ
    obtain ⟨b, hb⟩ := ow_arc_pullback ρ hφ hφ90 a
    exact ⟨b, fun v hv => ha (hb v hv)⟩
  have hbody : IsConvexBody (ρ ⁻¹' C) := by
    have he : ρ.symm.toLinearEquiv.toAffineEquiv '' C = ρ ⁻¹' C := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        change ρ (ρ.symm w) ∈ C
        rwa [ρ.apply_symm_apply]
      · intro hv
        exact ⟨ρ v, hv, ρ.symm_apply_apply v⟩
    rw [← he]
    exact hC.2.1.affine_image _
  refine ⟨g, hgw, hgi, hbody, ?_⟩
  intro T hT
  let U : OWRays := fun σ => ρ (T σ)
  have hU : IsOrthantTransversal f U := by
    intro σ
    exact ⟨(ρ.norm_map _).trans (hT σ).1, (hT σ).2⟩
  have hall : IlluminatesSet C (transversalSet U) C := by
    apply illuminates_of_illuminates_extremePoints hC.2.1
    intro v hv
    exact hC.2.2 U hU v (hC.2.1.extremePoints_subset_frontier hv)
  intro x hx
  have hmem : ρ x ∈ C := hbody.frontier_subset hx
  obtain ⟨u, hu, _, s, hs, hxs⟩ := hall (ρ x) hmem
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hu
  refine ⟨T σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, ?_, s, hs, ?_⟩
  · intro he
    have hn := (hT σ).1
    rw [he, norm_zero] at hn
    norm_num at hn
  · have hsub : ρ ⁻¹' interior C ⊆ interior (ρ ⁻¹' C) :=
      interior_maximal (Set.preimage_mono interior_subset)
        (isOpen_interior.preimage ρ.continuous)
    apply hsub
    change ρ (x + s • T σ) ∈ interior C
    rw [map_add, map_smul]
    exact hxs

private lemma ow_align {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantWidth π K p φ) :
    ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (f : vertSet (π '' K) → OWForms),
      (∀ p, HasOrthantWidth (f p) φ) ∧
      ∀ p, HasFiberOrthantTransversalWith π K p.1 ι (f p) := by
  have hne : (vertSet (π '' K)).Nonempty := by
    by_contra he
    have hem : vertSet (π '' K) = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    have hh : convexHull ℝ (vertSet (π '' K)) = π '' K :=
      hB_poly.convexHull_extremePoints
    rw [hem, convexHull_empty] at hh
    obtain ⟨x, hx⟩ := hB_body.nonempty
    rw [← hh] at hx
    exact hx
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ι, _, _, _⟩ := hfib p₀ hp₀
  have aux : ∀ p : vertSet (π '' K), ∃ g : OWForms,
      HasOrthantWidth g φ ∧ HasFiberOrthantTransversalWith π K p.1 ι g := by
    intro p
    obtain ⟨κ, f, hf, z, hz, hC⟩ := hfib p.1 p.property
    let ρ := ι.trans κ.symm
    obtain ⟨g, hg, hgC⟩ := ow_pullback_forms ρ hφ hφ90 hf hC
    have he : ρ ⁻¹' (κ ⁻¹' fiberInKer π K z) = ι ⁻¹' fiberInKer π K z := by
      ext v
      change κ (κ.symm (ι v)) ∈ fiberInKer π K z ↔ ι v ∈ fiberInKer π K z
      rw [κ.apply_symm_apply]
    rw [he] at hgC
    exact ⟨g, hg, z, hz, hgC⟩
  choose f hf hft using aux
  exact ⟨ι, f, hf, hft⟩

set_option maxHeartbeats 800000 in
private lemma ow_tilt_lists {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (L₀ : vertSet (π '' K) → Finset (Euc 2))
    (W₀ : vertSet (π '' K) → Finset (Euc (n + 2)))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (hne₀ : ∀ p, (L₀ p).Nonempty)
    (hunit₀ : ∀ p, ∀ d ∈ L₀ p, ‖d‖ = 1)
    (hrel₀ : ∀ p, ∀ z ∈ fiber π K p.1,
      (∃ w ∈ W₀ p, Illuminates K w z) ∨
      (∃ d ∈ L₀ p, RelIlluminates (fiber π K p.1) (ι d) z))
    (hcard : ∀ p, (L₀ p).card + (W₀ p).card ≤ 4)
    {b : ℝ} (hb : 0 ≤ b) (hba : b + α < 180)
    (hgap : ∀ p q, (polytopeGraph (π '' K)).Adj p q →
      circularGapDeg (L₀ p ∪ L₀ q) ≤ b) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
    ((∃ p, (L₀ p).card + (W₀ p).card < 4) →
      illuminationNumber K < 4 * (vertSet (π '' K)).ncard) := by
  let B := π '' K
  let L : Euc n → Finset (Euc 2) := fun p =>
    if hp : p ∈ vertSet B then L₀ ⟨p, hp⟩ else ∅
  let W : Euc n → Finset (Euc (n + 2)) := fun p =>
    if hp : p ∈ vertSet B then W₀ ⟨p, hp⟩ else ∅
  let pM : Fin 0 → Euc n := Fin.elim0
  let qM : Fin 0 → Euc n := Fin.elim0
  let LM : Fin 0 → Finset (Euc 2) := Fin.elim0
  have hmatch : IsCompatibleMatching B pM qM := by
    constructor
    · intro i
      exact Fin.elim0 i
    · intro i
      cases i with
      | inl i => exact Fin.elim0 i
      | inr i => exact Fin.elim0 i
  have hum : ∀ p, p ∈ unmatchedVerts B pM qM ↔ p ∈ vertSet B := by
    intro p
    simp [unmatchedVerts, Set.mem_range]
  have hL : ∀ p : vertSet B, L p.1 = L₀ p := by
    intro p
    simp [L, p.property]
  have hW : ∀ p : vertSet B, W p.1 = W₀ p := by
    intro p
    simp [W, p.property]
  have hunit : ∀ p ∈ unmatchedVerts B pM qM, ∀ d ∈ L p, ‖d‖ = 1 := by
    intro p hp
    let v : vertSet B := ⟨p, (hum p).mp hp⟩
    rw [show L p = L₀ v from hL v]
    exact hunit₀ v
  have hrel : ∀ p ∈ unmatchedVerts B pM qM, ∀ z ∈ fiber π K p,
      (∃ w ∈ W p, Illuminates K w z) ∨
      (∃ d ∈ L p, RelIlluminates (fiber π K p) (ι d) z) := by
    intro p hp z hz
    let v : vertSet B := ⟨p, (hum p).mp hp⟩
    rw [show L p = L₀ v from hL v, show W p = W₀ v from hW v]
    exact hrel₀ v z hz
  obtain ⟨c, hc, hmargin⟩ := ow_margin π ι (K := K) hα0 hb hba
  have hmarg : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet B →
      ∀ p q : vertSet B, (polytopeGraph B).Adj p q →
        p.1 ∈ minExposedFace B (π z) → q.1 ∈ minExposedFace B (π z) →
        ∃ v ∈ ({p.1, q.1} : Set (Euc n)),
          (∃ i : Fin 0, (v = pM i ∨ v = qM i) ∧
            ∃ d ∈ LM i, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) ∨
          (v ∈ unmatchedVerts B pM qM ∧
            ∃ d ∈ L v, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) := by
    intro z hz hnz p q hpq _ _
    have hne : (L₀ p ∪ L₀ q).Nonempty := by
      obtain ⟨d, hd⟩ := hne₀ p
      exact ⟨d, Finset.mem_union.mpr (Or.inl hd)⟩
    have hun : ∀ d ∈ L₀ p ∪ L₀ q, ‖d‖ = 1 := by
      intro d hd
      exact (Finset.mem_union.mp hd).elim (hunit₀ p d) (hunit₀ q d)
    obtain ⟨d, hd, hd'⟩ := hmargin z (harc z hz hnz) _ hne hun (hgap p q hpq)
    rcases Finset.mem_union.mp hd with hd | hd
    · refine ⟨p.1, by simp, Or.inr ⟨(hum _).mpr p.property, d, ?_, hd'⟩⟩
      rw [hL p]
      exact hd
    · refine ⟨q.1, by simp, Or.inr ⟨(hum _).mpr q.property, d, ?_, hd'⟩⟩
      rw [hL q]
      exact hd
  have hbound := inward_tilt_global_matching hn (by norm_num : 1 ≤ 2) π hπ ι hK
    hB_body hB_poly hfull pM qM hmatch LM
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    L W hunit hrel hc hmarg
  let S : Finset (Euc n) :=
    (hB_poly.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts B pM qM ⊆ vertSet B)).toFinset
  have hS : ∀ p, p ∈ S ↔ p ∈ vertSet B := by
    intro p
    simp only [S, Set.Finite.mem_toFinset]
    exact hum p
  have hSc : S.card = (vertSet B).ncard := by
    have he : (S : Set (Euc n)) = vertSet B := by
      ext p
      exact hS p
    rw [← he, Set.ncard_coe_finset]
  have hsum : ∀ p ∈ S, (L p).card + (W p).card ≤ 4 := by
    intro p hp
    let v : vertSet B := ⟨p, (hS p).mp hp⟩
    rw [show L p = L₀ v from hL v, show W p = W₀ v from hW v]
    exact hcard v
  have heq : (∑ _p ∈ S, (4 : ℕ)) = 4 * (vertSet B).ncard := by
    simp [hSc, Nat.mul_comm]
  change illuminationNumber K ≤ (∑ i : Fin 0, (LM i).card) +
    ∑ p ∈ S, ((L p).card + (W p).card) at hbound
  have hbound' : illuminationNumber K ≤ ∑ p ∈ S, ((L p).card + (W p).card) := by
    simpa using hbound
  constructor
  · exact hbound'.trans ((Finset.sum_le_sum hsum).trans_eq heq)
  · rintro ⟨p, hp⟩
    apply lt_of_le_of_lt hbound'
    rw [← heq]
    apply Finset.sum_lt_sum hsum
    refine ⟨p.1, (hS _).mpr p.property, ?_⟩
    rw [hL p, hW p]
    exact hp

private lemma ow_tilt {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (f : vertSet (π '' K) → OWForms)
    (hfib : ∀ p, HasFiberOrthantTransversalWith π K p.1 ι (f p))
    (T : vertSet (π '' K) → OWRays)
    (hT : ∀ p, IsOrthantTransversal (f p) (T p))
    {b : ℝ} (hb : 0 ≤ b) (hba : b + α < 180)
    (hgap : ∀ p q, (polytopeGraph (π '' K)).Adj p q →
      circularGapDeg (transversalSet (T p) ∪ transversalSet (T q)) ≤ b) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard := by
  have hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p := by
    intro p hp
    exact (ow_fiber_transport π ι (hfib ⟨p, hp⟩) (hT ⟨p, hp⟩)).1
  have hne : ∀ p, (transversalSet (T p)).Nonempty := by
    intro p
    rw [← Finset.card_pos, (ow_card (hT p)).1]
    norm_num
  refine (ow_tilt_lists hn π hπ ι hK hB_body hB_poly hα0 harc
    (fun p => transversalSet (T p)) (fun _ => ∅) hfull hne
    (fun p => (ow_card (hT p)).2) ?_ ?_ hb hba hgap).1
  · intro p z hz
    exact Or.inr ((ow_fiber_transport π ι (hfib p) (hT p)).2 z hz)
  · intro p
    simp [(ow_card (hT p)).1]

private lemma ow_projection_grid {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantWidth π K p φ)
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hα : α < 90 + 90 / ((q : ℝ) * (kOrth φ : ℝ))) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, f, hf, hft⟩ := ow_align hn π hπ hK hB_body hB_poly hφ hφ90 hfib
  have hg := (ow_grid_gain hφ hφ90 hq _ hcol).1
  unfold deltaOrthWidth at hg
  obtain ⟨T, hT, hgap⟩ := ow_choose_below hφ (polytopeGraph (π '' K)) f hf
    (b := 180 - α) (by linarith)
  exact ow_tilt hn π hπ ι hK hB_body hB_poly hα0 harc f hft T hT
    (ow_edge_nonneg (polytopeGraph (π '' K)) (fun u => transversalSet (T u)))
    (by linarith) (fun _ _ h => ow_le_edge (fun u => transversalSet (T u)) h)

private lemma ow_projection_clique {φ : ℝ} (hφ : 0 < φ)
    {q n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hhom : ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (fH : Fin q → OWForms)
        (hom : polytopeGraph (π '' K) →g (⊤ : SimpleGraph (Fin q))),
        (∀ c, HasOrthantWidth (fH c) φ) ∧
        (∀ p : vertSet (π '' K), HasFiberOrthantTransversalWith π K p.1 ι (fH (hom p))))
    (hα : α < 90 + deltaOrthWidth φ (⊤ : SimpleGraph (Fin q))) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, fH, hom, hfH, hft⟩ := hhom
  unfold deltaOrthWidth at hα
  obtain ⟨T, hT, hgap⟩ := ow_choose_below hφ (⊤ : SimpleGraph (Fin q)) fH hfH
    (b := 180 - α) (by linarith)
  refine ow_tilt hn π hπ ι hK hB_body hB_poly hα0 harc
    (fun p => fH (hom p)) hft (fun p => T (hom p)) (fun p => hT (hom p))
    (ow_edge_nonneg (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (T u)))
    (by linarith) ?_
  intro p r hpr
  exact ow_le_edge (fun u => transversalSet (T u)) (hom.map_rel hpr)

private lemma ow_mem_half_turn {L : Finset (Euc 2)} {t : ℝ}
    (ht : unitVecDeg t ∈ L) (ht' : -unitVecDeg t ∈ L) (k : ℤ) :
    unitVecDeg (t + 180 * (k : ℝ)) ∈ L := by
  rcases show k = 2 * (k / 2) ∨ k = 1 + 2 * (k / 2) by omega with h | h
  · have he : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [show t + 180 * (k : ℝ) = t + 360 * ((k / 2 : ℤ) : ℝ) by linarith,
      ow_period]
    exact ht
  · have he : (k : ℝ) = 1 + 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast h
    rw [show t + 180 * (k : ℝ) = t + 180 + 360 * ((k / 2 : ℤ) : ℝ) by linarith,
      ow_period, ow_unit_neg]
    exact ht'

private def OWSkew (L : Finset (Euc 2)) (p η : ℝ) : Prop :=
  ∀ k : ℤ, unitVecDeg (p + 180 * (k : ℝ)) ∈ L ∧
    unitVecDeg (p + 180 * (k : ℝ) + 90 + η) ∈ L

private lemma ow_skew_of_window {φ η : ℝ} {f : OWForms}
    {a : ℝ}
    (ha : ∀ t ∈ Set.Ioo a (a + φ), ∀ t' ∈ Set.Ioo a (a + φ),
      ∃ T : OWRays, OWPaired f T ∧
        unitVecDeg t ∈ transversalSet T ∧
        -unitVecDeg t ∈ transversalSet T ∧
        unitVecDeg (t' + 90) ∈ transversalSet T ∧
        -unitVecDeg (t' + 90) ∈ transversalSet T)
    {r : ℝ} (hl : r - η / 2 ∈ Set.Ioo a (a + φ))
    (hu : r + η / 2 ∈ Set.Ioo a (a + φ)) (z : ℤ) :
    ∃ T : OWRays, OWPaired f T ∧
      OWSkew (transversalSet T) (r + 90 * (z : ℝ) - η / 2) η := by
  rcases show z = 2 * (z / 2) ∨ z = 1 + 2 * (z / 2) by omega with h | h
  · obtain ⟨T, hT, h₁, h₂, h₃, h₄⟩ := ha _ hl _ hu
    have he : (z : ℝ) = 2 * ((z / 2 : ℤ) : ℝ) := by exact_mod_cast h
    refine ⟨T, hT, ?_⟩
    intro k
    constructor
    · convert ow_mem_half_turn h₁ h₂ (z / 2 + k) using 2
      push_cast
      linarith
    · convert ow_mem_half_turn h₃ h₄ (z / 2 + k) using 2
      push_cast
      linarith
  · obtain ⟨T, hT, h₁, h₂, h₃, h₄⟩ := ha _ hu _ hl
    have he : (z : ℝ) = 1 + 2 * ((z / 2 : ℤ) : ℝ) := by exact_mod_cast h
    refine ⟨T, hT, ?_⟩
    intro k
    constructor
    · convert ow_mem_half_turn h₃ h₄ (z / 2 + k) using 2
      push_cast
      linarith
    · convert ow_mem_half_turn h₁ h₂ (z / 2 + k + 1) using 2
      push_cast
      linarith

private lemma ow_skew_miss {L : Finset (Euc 2)} {p η a b : ℝ}
    (h : OWSkew L p η) (hb : 90 - η < b)
    (hmiss : Disjoint (L : Set (Euc 2)) (openArcDeg a b)) :
    ∃ k : ℤ, p + 180 * (k : ℝ) ≤ a ∧
      a + b ≤ p + 180 * (k : ℝ) + 90 + η := by
  let k : ℤ := ⌊(a - p) / 180⌋
  have hk : (k : ℝ) ≤ (a - p) / 180 := Int.floor_le _
  have hk' : (a - p) / 180 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hnext : a + b ≤ p + 180 * (k : ℝ) + 180 := by
    by_contra! hn
    apply Set.disjoint_left.mp hmiss (h (k + 1)).1
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> push_cast <;> linarith
  refine ⟨k, by linarith, ?_⟩
  by_contra! hn
  apply Set.disjoint_left.mp hmiss (h k).2
  exact ⟨_, ⟨by linarith, hn⟩, rfl⟩

private lemma ow_skew_gap {L M : Finset (Euc 2)} {p r η : ℝ}
    (hL : OWSkew L p η) (hM : OWSkew M r η)
    (hsep : ∀ k l : ℤ,
      2 * η ≤ |(p + 180 * (k : ℝ)) - (r + 180 * (l : ℝ))|) :
    circularGapDeg (L ∪ M) ≤ 90 - η := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨x, ⟨hx, hx'⟩, _⟩
    linarith
  · rintro b ⟨_, _, a, ha⟩
    by_contra! hb
    have hl : Disjoint (L : Set (Euc 2)) (openArcDeg a b) := by
      apply Set.disjoint_left.mpr
      intro v hv
      exact Set.disjoint_left.mp ha (Finset.mem_union.mpr (Or.inl hv))
    have hr : Disjoint (M : Set (Euc 2)) (openArcDeg a b) := by
      apply Set.disjoint_left.mpr
      intro v hv
      exact Set.disjoint_left.mp ha (Finset.mem_union.mpr (Or.inr hv))
    obtain ⟨k, hk, hk'⟩ := ow_skew_miss hL hb hl
    obtain ⟨l, hl₀, hl₁⟩ := ow_skew_miss hM hb hr
    have hd := hsep k l
    rw [le_abs] at hd
    rcases hd with hd | hd <;> linarith

private def OWNearPair (S : Finset (Euc 2)) (θ η : ℝ) : Prop :=
  ∀ k : ℤ, ∃ t : ℝ, |t - (θ + 180 * (k : ℝ))| ≤ η / 2 ∧ unitVecDeg t ∈ S

private lemma ow_skew_pair_gap {L S : Finset (Euc 2)} {p θ η : ℝ}
    (hη : 0 < η) (hL : OWSkew L p η) (hS : OWNearPair S θ η)
    (hl : θ - 90 + 2 * η ≤ p) (hu : p ≤ θ - 3 * η) :
    circularGapDeg (L ∪ S) ≤ 90 - η := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
    rintro v _ ⟨x, ⟨hx, hx'⟩, _⟩
    linarith
  · rintro b ⟨_, _, a, ha⟩
    by_contra! hb
    have hm : Disjoint (L : Set (Euc 2)) (openArcDeg a b) := by
      apply Set.disjoint_left.mpr
      intro v hv
      exact Set.disjoint_left.mp ha (Finset.mem_union.mpr (Or.inl hv))
    obtain ⟨k, hk, hk'⟩ := ow_skew_miss hL hb hm
    obtain ⟨t, ht, htmem⟩ := hS k
    obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
    apply Set.disjoint_left.mp ha (Finset.mem_union.mpr (Or.inr htmem))
    exact ⟨t, ⟨by linarith, by linarith⟩, rfl⟩

private lemma ow_near_angle {η : ℝ} (hη : 0 < η) (hη' : η < 90)
    (a : ℝ) {v : Euc 2} (hv : ‖v‖ = 1)
    (hclose : ‖v - unitVecDeg a‖ < 1 - Real.cos (degToRad (η / 2))) :
    ∃ t : ℝ, |t - a| ≤ η / 2 ∧ v = unitVecDeg t := by
  have hinner := real_inner_le_norm (unitVecDeg a - v) (unitVecDeg a)
  rw [inner_sub_left, unitVecDeg_inner, sub_self,
    show degToRad 0 = 0 by simp [degToRad], Real.cos_zero,
    unitVecDeg_norm, mul_one, norm_sub_rev] at hinner
  have hm : v ∈ closedArcDeg (a - η / 2) η := by
    rw [closedArcDeg_eq_inner_cap a η hη.le (by linarith)]
    exact ⟨hv, by linarith⟩
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ := hm
  exact ⟨t, abs_le.mpr ⟨by linarith, by linarith⟩, he⟩

private lemma ow_near_pair {η : ℝ} (hη : 0 < η) (hη' : η < 90)
    (θ : ℝ) {v w : Euc 2} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hv' : ‖v - unitVecDeg θ‖ < 1 - Real.cos (degToRad (η / 2)))
    (hw' : ‖w - (-unitVecDeg θ)‖ < 1 - Real.cos (degToRad (η / 2))) :
    OWNearPair {v, w} θ η := by
  obtain ⟨s, hs, he⟩ := ow_near_angle hη hη' θ hv hv'
  rw [← ow_unit_neg] at hw'
  obtain ⟨t, ht, he'⟩ := ow_near_angle hη hη' (θ + 180) hw hw'
  intro k
  rcases show k = 2 * (k / 2) ∨ k = 1 + 2 * (k / 2) by omega with h | h
  · have hk : (k : ℝ) = 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast h
    refine ⟨s + 360 * ((k / 2 : ℤ) : ℝ), ?_, ?_⟩
    · rw [show s + 360 * ((k / 2 : ℤ) : ℝ) - (θ + 180 * (k : ℝ)) =
        s - θ by linarith]
      exact hs
    · rw [ow_period, ← he]
      simp
  · have hk : (k : ℝ) = 1 + 2 * ((k / 2 : ℤ) : ℝ) := by exact_mod_cast h
    refine ⟨t + 360 * ((k / 2 : ℤ) : ℝ), ?_, ?_⟩
    · rw [show t + 360 * ((k / 2 : ℤ) : ℝ) - (θ + 180 * (k : ℝ)) =
        t - (θ + 180) by linarith]
      exact ht
    · rw [ow_period, ← he']
      simp

private lemma ow_center_grid {a φ P x : ℝ} (hP : 0 < P) (hPφ : P ≤ φ / 2) :
    ∃ m : ℤ, a + φ / 4 < x + P * (m : ℝ) ∧
      x + P * (m : ℝ) ≤ a + 3 * φ / 4 := by
  let m : ℤ := ⌊(a + φ / 4 - x) / P⌋ + 1
  have hm : (a + φ / 4 - x) / P < (m : ℝ) := by
    dsimp [m]
    push_cast
    exact Int.lt_floor_add_one _
  have hm' : (m : ℝ) - 1 ≤ (a + φ / 4 - x) / P := by
    dsimp [m]
    push_cast
    rw [add_sub_cancel_right]
    exact Int.floor_le _
  have h₁ := (div_lt_iff₀ hP).mp hm
  have h₂ := (le_div_iff₀ hP).mp hm'
  exact ⟨m, by linarith, by linarith⟩

private lemma ow_half_grid_dist {q k : ℕ} {g : ℝ} (hg : 0 < g)
    (hper : g * (q : ℝ) * (k : ℝ) = 90)
    (i : Fin q) (m z : ℤ) :
    g / 2 ≤ |g / 2 + g * (i.val : ℝ) + g * (q : ℝ) * (m : ℝ) +
      90 * (z : ℝ)| := by
  let D : ℤ := (i.val : ℤ) + (q : ℤ) * m + (q : ℤ) * (k : ℤ) * z
  have he : g / 2 + g * (i.val : ℝ) + g * (q : ℝ) * (m : ℝ) +
      90 * (z : ℝ) = g / 2 + g * (D : ℝ) := by
    dsimp [D]
    push_cast
    rw [← hper]
    ring
  rw [he, le_abs]
  rcases le_or_gt 0 D with h | h
  · left
    have h' : (0 : ℝ) ≤ D := by exact_mod_cast h
    linarith [mul_nonneg hg.le h']
  · right
    have h' : (D : ℝ) ≤ -1 := by exact_mod_cast (show D ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_left h' hg.le]

set_option maxHeartbeats 800000 in
private lemma ow_special_grid {V : Type} {φ : ℝ}
    (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) (G : SimpleGraph V) (hcol : G.Colorable q)
    (f : V → OWForms) (hf : ∀ u, HasOrthantWidth (f u) φ)
    (θ : ℝ)
    (S : Finset (Euc 2))
    (hS : OWNearPair S θ ((90 / (Nat.ceil (180 / φ) : ℝ) / (q : ℝ)) / 5)) :
    let η := (90 / (Nat.ceil (180 / φ) : ℝ) / (q : ℝ)) / 5
    ∃ T : V → OWRays, (∀ u, IsOrthantTransversal (f u) (T u)) ∧
      (∀ u v, G.Adj u v →
        circularGapDeg (transversalSet (T u) ∪ transversalSet (T v)) ≤ 90 - η) ∧
      ∀ u, circularGapDeg (transversalSet (T u) ∪ S) ≤ 90 - η := by
  obtain ⟨c⟩ := hcol
  let k := Nat.ceil (180 / φ)
  let P := 90 / (k : ℝ)
  let g := P / (q : ℝ)
  let η := g / 5
  obtain ⟨hk, hkφ, _⟩ := ow_ceil_bounds (a := 180) (by norm_num) hφ
  have hk' : (0 : ℝ) < k := hk
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  have hPφ : P ≤ φ / 2 := by
    dsimp [P]
    rw [div_le_iff₀ hk']
    change 180 ≤ (k : ℝ) * φ at hkφ
    linarith
  have hgq : g * (q : ℝ) = P := div_mul_cancel₀ _ hq0.ne'
  have hper : g * (q : ℝ) * (k : ℝ) = 90 := by
    rw [hgq]
    exact div_mul_cancel₀ _ hk'.ne'
  have hgφ : g ≤ φ / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hq' hg.le]
  have hηg : 5 * η = g := by dsimp [η]; ring
  choose a ha using fun u => ow_mixed_window (hf u)
  let x : V → ℝ := fun u => θ + g / 2 + g * ((c u).val : ℝ)
  choose m hm hm' using fun u =>
    ow_center_grid (a := a u) (x := x u) hP hPφ
  let r : V → ℝ := fun u => x u + P * (m u : ℝ)
  let z : V → ℤ := fun u => ⌊(θ - r u) / 90⌋
  let p : V → ℝ := fun u => r u + 90 * (z u : ℝ) - η / 2
  have hbounds : ∀ u, θ - 90 + 2 * η ≤ p u ∧ p u ≤ θ - 3 * η := by
    intro u
    have hz : (z u : ℝ) ≤ (θ - r u) / 90 := Int.floor_le _
    have hz' : (θ - r u) / 90 < (z u : ℝ) + 1 := Int.lt_floor_add_one _
    have hd : ∀ j : ℤ, g / 2 ≤ |r u + 90 * (j : ℝ) - θ| := by
      intro j
      have h := ow_half_grid_dist hg hper (c u) (m u) j
      rw [hgq] at h
      rw [show r u + 90 * (j : ℝ) - θ =
        g / 2 + g * ((c u).val : ℝ) + P * (m u : ℝ) + 90 * (j : ℝ) by
          dsimp [r, x]
          ring]
      exact h
    have hl := hd (z u)
    have hu := hd (z u + 1)
    push_cast at hu
    rw [abs_of_nonpos (by linarith : r u + 90 * (z u : ℝ) - θ ≤ 0)] at hl
    rw [abs_of_pos (by linarith : 0 < r u + 90 * ((z u : ℝ) + 1) - θ)] at hu
    dsimp [p]
    constructor <;> linarith
  have hex : ∀ u, ∃ T : OWRays, OWPaired (f u) T ∧
      OWSkew (transversalSet T) (p u) η := by
    intro u
    have hr₁ : a u + φ / 4 < r u := hm u
    have hr₂ : r u ≤ a u + 3 * φ / 4 := hm' u
    exact ow_skew_of_window (ha u)
      (r := r u) (η := η) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (z u)
  choose T hT hsk using hex
  refine ⟨T, fun u => (hT u).1, ?_, ?_⟩
  · intro u v huv
    apply ow_skew_gap (hsk u) (hsk v)
    intro i j
    have hd := ow_grid_separation hg hper (c.valid huv)
      (m u) (m v) (z u + 2 * i) (z v + 2 * j)
    rw [hgq] at hd
    push_cast at hd
    have he : p u + 180 * (i : ℝ) - (p v + 180 * (j : ℝ)) =
        g * ((c u).val : ℝ) + P * (m u : ℝ) + 90 * ((z u : ℝ) + 2 * (i : ℝ)) -
        (g * ((c v).val : ℝ) + P * (m v : ℝ) + 90 * ((z v : ℝ) + 2 * (j : ℝ))) := by
      dsimp [p, r, x]
      ring
    rw [he]
    exact (show 2 * η ≤ g by linarith).trans hd
  · intro u
    exact ow_skew_pair_gap hη (hsk u) hS (hbounds u).1 (hbounds u).2

private lemma ow_special_saving {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantWidth π K p φ)
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hα : α < 90 + (90 / (Nat.ceil (180 / φ) : ℝ) / (q : ℝ)) / 5)
    (hnot : ¬ IsAffineProductWithBox (r := 2) K (π '' K)) :
    illuminationNumber K < 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, f, hf, hft⟩ := ow_align hn π hπ hK hB_body hB_poly hφ hφ90 hfib
  let B := π '' K
  have hcoords : ∀ p : vertSet B, ∃ z₀ ∈ fiber π K p.1,
      IsOrthantTransversalBody (f p) (ι ⁻¹' fiberInKer π K z₀) :=
    fun p => hft p
  choose z₀ hz₀ hC using hcoords
  have hspecial : ∃ p : vertSet B,
      ¬ (IsParallelotope (ι ⁻¹' fiberInKer π K (z₀ p)) ∧
        ∀ x ∈ vertSet (fiber π K p.1), ∀ y ∈ vertSet (fiber π K p.1),
          x ≠ y → ¬ AreCompatible K x y) := by
    by_contra h
    have hall : ∀ p : vertSet B,
        IsParallelotope (ι ⁻¹' fiberInKer π K (z₀ p)) ∧
        ∀ x ∈ vertSet (fiber π K p.1), ∀ y ∈ vertSet (fiber π K p.1),
          x ≠ y → ¬ AreCompatible K x y := by
      intro p
      by_contra hp
      exact h ⟨p, hp⟩
    apply hnot
    apply product_rigidity hn (by norm_num : 1 ≤ 2) π hπ ι hK hB_body hB_poly
    · intro p hp
      let v : vertSet B := ⟨p, hp⟩
      exact ⟨z₀ v, hz₀ v, (hall v).1⟩
    · intro p hp
      exact (hall ⟨p, hp⟩).2
  obtain ⟨p₀, hp₀⟩ := hspecial
  obtain ⟨u, w₀, U, hu, _, hU, hpair⟩ :=
    planar_antipodal_pair_saving hn π hπ ι hK (hz₀ p₀) (hC p₀).2.1 hp₀
  obtain ⟨θ, _, hθ⟩ := exists_angle_unitVecDeg hu
  let k := Nat.ceil (180 / φ)
  let η := (90 / (k : ℝ) / (q : ℝ)) / 5
  obtain ⟨hk, hkφ, _⟩ := ow_ceil_bounds (a := 180) (by norm_num) hφ
  have hk' : (0 : ℝ) < k := hk
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η < 90 := by
    have hP : 90 / (k : ℝ) ≤ φ / 2 := by
      rw [div_le_iff₀ hk']
      change 180 ≤ (k : ℝ) * φ at hkφ
      linarith
    have hg : 90 / (k : ℝ) / (q : ℝ) ≤ 45 := by
      rw [div_le_iff₀ hq0]
      linarith
    dsimp [η]
    linarith
  have hε : 0 < 1 - Real.cos (degToRad (η / 2)) := by
    have hrad : 0 < degToRad (η / 2) := by
      unfold degToRad
      positivity
    have hrad' : degToRad (η / 2) ≤ Real.pi := by
      unfold degToRad
      nlinarith [Real.pi_pos,
        mul_lt_mul_of_pos_right hη' Real.pi_pos]
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (le_refl (0 : ℝ)) hrad' hrad
    rw [Real.cos_zero] at hc
    linarith
  obtain ⟨u₁, u₂, hu₁, hu₂, hc₁, hc₂, hill⟩ := hpair _ hε
  rw [hθ] at hc₁ hc₂
  let S : Finset (Euc 2) := {u₁, u₂}
  have hS : OWNearPair S θ η := ow_near_pair hη hη' θ hu₁ hu₂ hc₁ hc₂
  obtain ⟨T, hT, hedge, hinc⟩ :=
    ow_special_grid hφ hφ90 hq (polytopeGraph B) hcol f hf θ S hS
  let L : vertSet B → Finset (Euc 2) := fun p =>
    if p = p₀ then S else transversalSet (T p)
  let W : vertSet B → Finset (Euc (n + 2)) := fun p =>
    if p = p₀ then {w₀} else ∅
  have hfull : ∀ p ∈ vertSet B, HasFullFiber π K p := by
    intro p hp
    let v : vertSet B := ⟨p, hp⟩
    exact (ow_fiber_coords π ι (hz₀ v) (hC v).2.1).1
  have hne : ∀ p, (L p).Nonempty := by
    intro p
    by_cases hp : p = p₀
    · exact ⟨u₁, by simp [L, hp, S]⟩
    · simp only [L, if_neg hp]
      rw [← Finset.card_pos, (ow_card (hT p)).1]
      norm_num
  have hunit : ∀ p, ∀ d ∈ L p, ‖d‖ = 1 := by
    intro p d hd
    by_cases hp : p = p₀
    · simp [L, hp, S] at hd
      rcases hd with rfl | rfl
      · exact hu₁
      · exact hu₂
    · simp only [L, if_neg hp] at hd
      exact (ow_card (hT p)).2 d hd
  have hrel : ∀ p, ∀ z ∈ fiber π K p.1,
      (∃ w ∈ W p, Illuminates K w z) ∨
      (∃ d ∈ L p, RelIlluminates (fiber π K p.1) (ι d) z) := by
    intro p z hz
    by_cases hp : p = p₀
    · subst p
      obtain ⟨v, hv, hev, htransport⟩ :=
        (ow_fiber_coords π ι (hz₀ p₀) (hC p₀).2.1).2 z hz
      by_cases hvU : v ∈ U
      · left
        refine ⟨w₀, by simp [W], ?_⟩
        rw [hev]
        exact hU v hvU hv
      · right
        have hlight : ∃ d ∈ S, Illuminates (ι ⁻¹' fiberInKer π K (z₀ p₀)) d v := by
          by_cases hi : v ∈ interior (ι ⁻¹' fiberInKer π K (z₀ p₀))
          · refine ⟨u₁, by simp [S], illuminates_of_mem_interior ?_ hi⟩
            intro he
            rw [he, norm_zero] at hu₁
            norm_num at hu₁
          · have hfr : v ∈ frontier (ι ⁻¹' fiberInKer π K (z₀ p₀)) := by
              rw [(hC p₀).2.1.frontier_eq_sdiff]
              exact ⟨hv, hi⟩
            exact hill v ⟨hfr, hvU⟩
        obtain ⟨d, hd, hdv⟩ := hlight
        exact ⟨d, by simpa only [L, if_true] using hd, htransport d hdv⟩
    · right
      simp only [L, if_neg hp]
      exact (ow_fiber_transport π ι (hft p) (hT p)).2 z hz
  have hScard : S.card ≤ 2 := by
    have h := Finset.card_insert_le u₁ ({u₂} : Finset (Euc 2))
    simpa [S] using h
  have hcard : ∀ p, (L p).card + (W p).card ≤ 4 := by
    intro p
    by_cases hp : p = p₀
    · simp only [L, W, if_pos hp, Finset.card_singleton]
      omega
    · simp [L, W, hp, (ow_card (hT p)).1]
  have hgap : ∀ p r, (polytopeGraph B).Adj p r →
      circularGapDeg (L p ∪ L r) ≤ 90 - η := by
    intro p r hpr
    by_cases hp : p = p₀
    · subst p
      have hr : r ≠ p₀ := hpr.ne.symm
      simp only [L, if_true, if_neg hr]
      rw [Finset.union_comm]
      exact hinc r
    · by_cases hr : r = p₀
      · subst r
        simp only [L, if_neg hp, if_true]
        exact hinc p
      · simp only [L, if_neg hp, if_neg hr]
        exact hedge p r hpr
  have hα' : α < 90 + η := hα
  apply (ow_tilt_lists hn π hπ ι hK hB_body hB_poly hα0 harc
    L W hfull hne hunit hrel hcard (b := 90 - η)
    (by linarith) (by linarith) hgap).2
  refine ⟨p₀, ?_⟩
  simp only [L, W, if_true, Finset.card_singleton]
  omega

private lemma ow_rigidity {φ : ℝ} (hφ : 0 < φ) (hφ90 : φ ≤ 90)
    {q : ℕ} (hq : 2 ≤ q) {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantWidth π K p φ)
    {α : ℝ} (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hα : α < 90 + (90 / (Nat.ceil (180 / φ) : ℝ) / (q : ℝ)) / 5) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
    (illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
      IsAffineProductWithBox (r := 2) K (π '' K)) ∧
    ((vertSet (π '' K)).ncard ≤ 2 ^ n →
      illuminationNumber K ≤ 2 ^ (n + 2) ∧
      (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)) := by
  by_cases hp : IsAffineProductWithBox (r := 2) K (π '' K)
  · obtain ⟨_, hle, heq⟩ := illuminationNumber_le_of_isAffineProductWithBox
      hn (by norm_num : 1 ≤ 2) hB_body hB_poly hp
    exact ⟨by simpa using hle, Or.inr hp, heq⟩
  · have hs := ow_special_saving hφ hφ90 hq hn π hπ hK hB_body hB_poly
      hcol hfib hα0 harc hα hp
    refine ⟨hs.le, Or.inl hs, ?_⟩
    intro hv
    have hlt : illuminationNumber K < 2 ^ (n + 2) := by
      rw [pow_add]
      norm_num
      omega
    refine ⟨hlt.le, ?_, ?_⟩
    · intro he
      exact (hlt.ne he).elim
    · intro hpar
      exact hpar.illuminationNumber (by omega)

/-- **Theorem 3.2 (`thm:orthant-width`):** Positive-width orthant transversals and exact clique law. -/
theorem thm_orthant_width_proof :
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      (∀ q : ℕ, 2 ≤ q →
        deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ ∧
        deltaOrthWidthAntipodal φ (⊤ : SimpleGraph (Fin q)) = orthantCliqueVal q φ) ∧
      ∃ f₀ : Fin 2 → (Euc 2 →ₗ[ℝ] ℝ), HasOrthantWidth f₀ φ ∧
        ∀ q : ℕ, 2 ≤ q →
          sInf {m : ℝ | ∃ L : Fin q → (Fin 2 → Bool) → Euc 2,
            (∀ u, IsOrthantTransversal f₀ (L u)) ∧
            m = maxEdgeGap (⊤ : SimpleGraph (Fin q)) (fun u => transversalSet (L u))} =
            90 - orthantCliqueVal q φ) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q → ∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      |(q : ℝ) * deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) / φ - 1| < ε) ∧
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      (∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
        let q := finChromaticNumber G
        φ / (2 * (q : ℝ)) ≤ 90 / ((q : ℝ) * (kOrth φ : ℝ)) ∧
        90 / ((q : ℝ) * (kOrth φ : ℝ)) ≤ deltaOrthWidth φ G ∧
        (¬ IsBipartite G → deltaOrthWidth φ G ≤ 8 * φ / (q : ℝ))) ∧
      (∃ Q₀ k : ℕ, 1 ≤ k ∧ ∀ q : ℕ, Q₀ ≤ q →
        deltaOrthWidth φ (completeMultipartiteGraph q k) = 90 / ((q : ℝ) * (kOrth φ : ℝ)) ∧
        deltaOrthWidthAntipodal φ (completeMultipartiteGraph q k) =
          90 / ((q : ℝ) * (kOrth φ : ℝ)))) ∧
    (∀ φ : ℝ, 0 < φ → φ ≤ 90 → ∀ q : ℕ, 2 ≤ q →
      let P : ℝ := 90 / (Nat.ceil (180 / φ) : ℝ)
      let g : ℝ := P / (q : ℝ)
      φ / (15 * (q : ℝ)) ≤ g / 5 ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
        (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
        (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
        (hcol : (polytopeGraph (π '' K)).Colorable q)
        (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantWidth π K p φ)
        (α : ℝ) (hα0 : 0 ≤ α)
        (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
          HasRestrictedNormalArcBound π K z α),
        (α < 90 + g / 5 →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
          (illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
            IsAffineProductWithBox (r := 2) K (π '' K)) ∧
          ((vertSet (π '' K)).ncard ≤ 2 ^ n →
            illuminationNumber K ≤ 2 ^ (n + 2) ∧
            (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K))) ∧
        (α < 90 + 90 / ((q : ℝ) * (kOrth φ : ℝ)) →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard) ∧
        ((∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (fH : Fin q → Fin 2 → (Euc 2 →ₗ[ℝ] ℝ))
            (hom : polytopeGraph (π '' K) →g (⊤ : SimpleGraph (Fin q))),
            (∀ c, HasOrthantWidth (fH c) φ) ∧
            (∀ p : vertSet (π '' K), HasFiberOrthantTransversalWith π K p.1 ι (fH (hom p)))) →
          α < 90 + deltaOrthWidth φ (⊤ : SimpleGraph (Fin q)) →
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard)) := by
  refine ⟨ow_clique, ow_uniform (fun φ hφ hφ90 q hq => ((ow_clique φ hφ hφ90).1 q hq).1),
    ?_, ?_⟩
  · intro φ hφ hφ90
    exact ⟨fun G he => ow_chromatic hφ hφ90 G he, ow_large_q hφ hφ90⟩
  · intro φ hφ hφ90 q hq
    refine ⟨ow_rigidity_arith hφ hφ90 hq, ?_⟩
    intro n hn π hπ K hK hB_body hB_poly hcol hfib α hα0 harc
    exact ⟨ow_rigidity hφ hφ90 hq hn π hπ hK hB_body hB_poly hcol hfib hα0 harc,
      ow_projection_grid hφ hφ90 hq hn π hπ hK hB_body hB_poly hcol hfib hα0 harc,
      ow_projection_clique hφ hn π hπ hK hB_body hB_poly hα0 harc⟩

end HadwigerChromatic.Planar
