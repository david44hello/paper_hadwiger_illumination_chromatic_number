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
public import Mathlib.Tactic

/-!
# Theorem 3.1 (`thm:circumference`): Exact Circumference Law on Bipartite Graphs

Proves Section 5 (`sec:circumference`) of the paper (version 1).
-/

open Set Finset
open scoped RealInnerProductSpace Classical Topology

@[expose] public section

namespace HadwigerChromatic.Planar

private abbrev Forms := Fin 2 → (Euc 2 →ₗ[ℝ] ℝ)
private abbrev Rays := (Fin 2 → Bool) → Euc 2

section GapBounds

variable {V : Type} {G : SimpleGraph V}

private lemma gap_nonneg (L : Finset (Euc 2)) :
    0 ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply le_csSup
  · exact ⟨360, fun _ h => h.2.1⟩
  · refine ⟨le_rfl, by norm_num, 0, ?_⟩
    rw [Set.disjoint_left]
    rintro x _ ⟨t, ht, _⟩
    exact (not_lt_of_ge (by linarith [ht.2] : t ≤ 0)) ht.1

private lemma gap_le_360 (L : Finset (Euc 2)) :
    circularGapDeg L ≤ 360 := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, ?_⟩
    rw [Set.disjoint_left]
    rintro x _ ⟨t, ht, _⟩
    linarith [ht.1, ht.2]
  · exact fun _ h => h.2.1

private lemma gap_ge_of_disjoint {L : Finset (Euc 2)} {a g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 360)
    (h : Disjoint (L : Set (Euc 2)) (openArcDeg a g)) :
    g ≤ circularGapDeg L := by
  unfold circularGapDeg
  exact le_csSup ⟨360, fun _ hx => hx.2.1⟩ ⟨hg, hg', a, h⟩

private lemma gap_le_of_no_common_miss {L M : Finset (Euc 2)} {η : ℝ}
    (h : ∀ s, IsMissedStartGain L η s → IsMissedStartGain M η s → False) :
    circularGapDeg (L ∪ M) ≤ 90 - η := by
  unfold circularGapDeg
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, ?_⟩
    rw [Set.disjoint_left]
    rintro x _ ⟨t, ht, _⟩
    linarith [ht.1, ht.2]
  · rintro g ⟨_, _, s, hs⟩
    by_contra! hg
    have he : 90 - η + (g - (90 - η)) = g := by ring
    apply h s
    · refine ⟨g - (90 - η), by linarith, ?_⟩
      rw [he]
      exact hs.mono_left (by
        intro x hx
        exact Finset.mem_union.mpr (Or.inl hx))
    · refine ⟨g - (90 - η), by linarith, ?_⟩
      rw [he]
      exact hs.mono_left (by
        intro x hx
        exact Finset.mem_union.mpr (Or.inr hx))

private lemma edge_gap_le_max (L : V → Finset (Euc 2))
    {u v : V} (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro _ ⟨x, y, _, rfl⟩
    exact gap_le_360 _
  · exact ⟨u, v, huv, rfl⟩

private lemma max_gap_nonneg (he : HasEdge G) (L : V → Finset (Euc 2)) :
    0 ≤ maxEdgeGap G L := by
  obtain ⟨u, v, huv⟩ := he
  exact (gap_nonneg _).trans (edge_gap_le_max L huv)

private lemma max_gap_le (he : HasEdge G) {L : V → Finset (Euc 2)} {g : ℝ}
    (h : ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ g) :
    maxEdgeGap G L ≤ g := by
  unfold maxEdgeGap
  apply csSup_le
  · obtain ⟨u, v, huv⟩ := he
    exact ⟨_, u, v, huv, rfl⟩
  · rintro _ ⟨u, v, huv, rfl⟩
    exact h u v huv

private lemma max_gap_le_360 (he : HasEdge G) (L : V → Finset (Euc 2)) :
    maxEdgeGap G L ≤ 360 :=
  max_gap_le he fun _ _ _ => gap_le_360 _

private lemma real_sup_upper {S : Set ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ S, x ≤ b) : sSup S ≤ b := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · simpa [hS] using hb
  · exact csSup_le hS h

private lemma real_inf_upper {S : Set ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ S, 0 ≤ x) (h' : ∀ x ∈ S, x ≤ b) :
    sInf S ≤ b := by
  rcases S.eq_empty_or_nonempty with hS | ⟨x, hx⟩
  · simpa [hS] using hb
  · exact (csInf_le ⟨0, h⟩ hx).trans (h' x hx)

private lemma trans_card {f : Forms} {T : Rays}
    (hT : IsOrthantTransversal f T) :
    (transversalSet T).card = 4 := by
  have hinj : Function.Injective T := by
    intro σ τ he
    funext i
    have hs := (hT σ).2 i
    have ht := (hT τ).2 i
    rw [he] at hs
    cases hσ : σ i <;> cases hτ : τ i <;>
      simp [signVal, hσ, hτ] at hs ht ⊢ <;> linarith
  unfold transversalSet
  rw [Finset.card_image_of_injective _ hinj]
  simp

private lemma trans_unit {f : Forms} {T : Rays}
    (hT : IsOrthantTransversal f T) :
    ∀ x ∈ transversalSet T, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hx
  exact (hT σ).1

private lemma trans_four {f : Forms} {C : Set (Euc 2)}
    (hC : IsOrthantTransversalBody f C) {T : Rays}
    (hT : IsOrthantTransversal f T) :
    IsFourUnitIllum C (transversalSet T) :=
  ⟨(trans_card hT).le, trans_unit hT, hC.2.2 T hT⟩

private lemma orthant_le_body (he : HasEdge G) :
    orthantGap G ≤ bodyGap G := by
  let S : Set ℝ := {t | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u)) ∧
    t = sInf {m : ℝ | ∃ L : V → Finset (Euc 2),
      (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L}}
  have hbd : BddAbove S := by
    refine ⟨360, ?_⟩
    rintro _ ⟨C, _, rfl⟩
    apply real_inf_upper (by norm_num)
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_nonneg he L
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_le_360 he L
  have hnonneg : 0 ≤ bodyGap G := by
    let C : V → Set (Euc 2) := fun _ => unitCube 2
    let U : Set ℝ := {m | ∃ L : V → Finset (Euc 2),
      (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L}
    have hu : 0 ≤ sInf U := by
      rcases U.eq_empty_or_nonempty with hU | hU
      · simp [hU]
      · apply le_csInf hU
        rintro _ ⟨L, _, rfl⟩
        exact max_gap_nonneg he L
    exact hu.trans (le_csSup hbd
      (show sInf U ∈ S from
        ⟨C, fun _ => (witness_unitCube_isConvexBody 2).1, rfl⟩))
  unfold orthantGap
  apply real_sup_upper hnonneg
  rintro _ ⟨f, hf, rfl⟩
  let C : V → Set (Euc 2) :=
    fun u => {v | ∀ i, f u i v ∈ Set.Icc (0 : ℝ) 1}
  have hC : ∀ u, IsConvexBody (C u) :=
    fun u => (parallelogram_of_forms_orthant_equiv (hf u)).1
  have heq :
      {m : ℝ | ∃ L : V → Rays,
        (∀ u, IsOrthantTransversal (f u) (L u)) ∧
        m = maxEdgeGap G (fun u => transversalSet (L u))} =
      {m : ℝ | ∃ L : V → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L} := by
    ext m
    constructor
    · rintro ⟨L, hL, rfl⟩
      refine ⟨fun u => transversalSet (L u), ?_, rfl⟩
      intro u
      exact trans_four
        (parallelogram_of_forms_orthant_equiv (hf u)).2.2.1 (hL u)
    · rintro ⟨L, hL, rfl⟩
      have hex : ∀ u, ∃ T : Rays,
          IsOrthantTransversal (f u) T ∧ transversalSet T = L u :=
        fun u => (parallelogram_of_forms_orthant_equiv (hf u)).2.2.2 _ (hL u)
      choose T hT hTL using hex
      refine ⟨T, hT, ?_⟩
      exact congrArg (maxEdgeGap G) (funext hTL).symm
  rw [heq]
  exact le_csSup hbd ⟨C, hC, rfl⟩

private lemma orthant_upper_of_lists (he : HasEdge G) {g : ℝ}
    (hg : 0 ≤ g)
    (h : ∀ f : V → Forms, (∀ u, LinearIndependent ℝ (f u)) →
      ∃ L : V → Rays,
        (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
        ∀ u v, G.Adj u v →
          circularGapDeg (transversalSet (L u) ∪ transversalSet (L v)) ≤ g) :
    orthantGap G ≤ g ∧ orthantGapAntipodal G ≤ g := by
  constructor
  · unfold orthantGap
    apply real_sup_upper hg
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨L, hL, hgap⟩ := h f hf
    refine le_trans (csInf_le ?_ ?_) (max_gap_le he
      (L := fun u => transversalSet (L u)) hgap)
    · refine ⟨0, ?_⟩
      rintro _ ⟨T, _, rfl⟩
      exact max_gap_nonneg he _
    · exact ⟨L, fun u => (hL u).1, rfl⟩
  · unfold orthantGapAntipodal
    apply real_sup_upper hg
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨L, hL, hgap⟩ := h f hf
    refine le_trans (csInf_le ?_ ?_) (max_gap_le he
      (L := fun u => transversalSet (L u)) hgap)
    · refine ⟨0, ?_⟩
      rintro _ ⟨T, _, rfl⟩
      exact max_gap_nonneg he _
    · exact ⟨L, hL, rfl⟩

private lemma body_upper_of_lists (he : HasEdge G) {g : ℝ}
    (hg : 0 ≤ g)
    (h : ∀ C : V → Set (Euc 2), (∀ u, IsConvexBody (C u)) →
      ∃ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) ∧
        ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ g) :
    bodyGap G ≤ g := by
  unfold bodyGap
  apply real_sup_upper hg
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨L, hL, hgap⟩ := h C hC
  refine le_trans (csInf_le ?_ ?_) (max_gap_le he hgap)
  · refine ⟨0, ?_⟩
    rintro _ ⟨T, _, rfl⟩
    exact max_gap_nonneg he _
  · exact ⟨L, hL, rfl⟩

end GapBounds

section NumericalBounds

variable {V : Type} (G : SimpleGraph V)

private lemma circumference_ge_two : 2 ≤ longestCycleParam G :=
  le_max_left _ _

private lemma circumference_real_ge_two :
    (2 : ℝ) ≤ (longestCycleParam G : ℝ) := by
  exact_mod_cast circumference_ge_two G

private lemma orth_gain_bounds :
    0 < 90 / (3 * (longestCycleParam G : ℝ) - 1) ∧
    90 / (3 * (longestCycleParam G : ℝ) - 1) ≤ 18 ∧
    (3 * (longestCycleParam G : ℝ) - 1) *
      (90 / (3 * (longestCycleParam G : ℝ) - 1)) = 90 := by
  have hl := circumference_real_ge_two G
  have hd : 0 < 3 * (longestCycleParam G : ℝ) - 1 := by linarith
  refine ⟨div_pos (by norm_num) hd, ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    linarith
  · field_simp

private lemma body_gain_bounds :
    0 < 1 / (10 * (longestCycleParam G : ℝ)) ∧
    1 / (10 * (longestCycleParam G : ℝ)) ≤ 1 / 20 ∧
    10 * (longestCycleParam G : ℝ) *
      (1 / (10 * (longestCycleParam G : ℝ))) = 1 := by
  have hl := circumference_real_ge_two G
  have hd : 0 < 10 * (longestCycleParam G : ℝ) := by linarith
  refine ⟨div_pos (by norm_num) hd, ?_, ?_⟩
  · rw [div_le_iff₀ hd]
    linarith
  · field_simp

end NumericalBounds

section SignedConstraints

private inductive Route {V : Type} (R : V → V → ℤ → Prop) :
    V → V → ℕ → ℤ → Prop where
  | nil (u : V) : Route R u u 0 0
  | cons {u v w : V} {n : ℕ} {k t : ℤ} :
      R u v k → Route R v w n t → Route R u w (n + 1) (k + t)

variable {V : Type} {R : V → V → ℤ → Prop}

private lemma route_append {u v w : V} {n m : ℕ} {k t : ℤ}
    (p : Route R u v n k) (q : Route R v w m t) :
    Route R u w (n + m) (k + t) := by
  induction p with
  | nil => simpa using q
  | @cons x y z l a b h p ih =>
    have h' := Route.cons h (ih q)
    rw [show l + 1 + m = l + m + 1 by omega, add_assoc a b t]
    exact h'

private lemma route_single {u v : V} {k : ℤ} (h : R u v k) :
    Route R u v 1 k := by
  simpa using Route.cons h (Route.nil v)

private lemma route_reverse (hs : ∀ u v k, R u v k → R v u (-k))
    {u v : V} {n : ℕ} {k : ℤ} (p : Route R u v n k) :
    Route R v u n (-k) := by
  induction p with
  | nil => simpa using (Route.nil (R := R) _)
  | @cons x y z l a b h p ih =>
    have h' := route_append ih (route_single (hs x y a h))
    simpa only [neg_add_rev] using h'

private lemma circ_end_mem {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    y ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

private lemma circ_start_mem {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    x ∈ p.support := by
  cases p <;> simp

private lemma circ_edge_mem {G : SimpleGraph V} {x y u v : V}
    (p : G.Walk u v) (h : s(x, y) ∈ p.edges) :
    y ∈ p.support := by
  induction p with
  | nil => simp at h
  | @cons a b c hab q ih =>
    change s(x, y) ∈ s(a, b) :: q.edges at h
    change y ∈ a :: q.support
    rcases List.mem_cons.mp h with h | h
    · rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨_, h⟩
      · rw [h]
        exact List.mem_cons_of_mem _ (circ_start_mem q)
      · rw [h]
        simp
    · exact List.mem_cons_of_mem _ (ih h)

private lemma circ_path_ends_ne {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (hp : p.support.Nodup) (hl : 0 < p.length) :
    x ≠ y := by
  intro he
  subst y
  cases p with
  | nil => simp at hl
  | cons _ q =>
    exact (List.nodup_cons.mp hp).1 (circ_end_mem q)

private lemma circ_close_edges {G : SimpleGraph V} {x y z : V}
    (h : G.Adj x y) (h' : G.Adj y z) (q : G.Walk z x)
    (hp : (y :: q.support).Nodup) (hl : 0 < q.length) :
    (SimpleGraph.Walk.cons h (.cons h' q)).edges.Nodup := by
  have hzx := circ_path_ends_ne q (List.nodup_cons.mp hp).2 hl
  have he : s(x, y) ∉ (SimpleGraph.Walk.cons h' q).edges := by
    intro he
    change s(x, y) ∈ s(y, z) :: q.edges at he
    rcases List.mem_cons.mp he with he | he
    · rcases Sym2.eq_iff.mp he with ⟨he, _⟩ | ⟨he, _⟩
      · exact h.ne he
      · exact hzx he.symm
    · exact (List.nodup_cons.mp hp).1 (circ_edge_mem q he)
  exact List.nodup_cons.mpr
    ⟨he, SimpleGraph.Walk.edges_nodup_of_support_nodup
      (p := SimpleGraph.Walk.cons h' q) hp⟩

private lemma circ_cycle_of_long {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.support.tail.Nodup) (hl : 2 < p.length) :
    p.IsCycle := by
  have hn : p ≠ .nil := by
    intro h
    subst p
    simp at hl
  have hd : p.edges.Nodup := by
    cases p with
    | nil => simp at hl
    | cons h q =>
      cases q with
      | nil => simp at hl
      | cons h' r =>
        apply circ_close_edges h h' r hp
        simp only [SimpleGraph.Walk.length_cons] at hl
        omega
  exact ⟨⟨⟨hd⟩, hn⟩, hp⟩

private lemma circ_tail_length {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    p.support.tail.length = p.length := by
  have hs : p.support.length = p.length + 1 := by
    induction p with
    | nil => rfl
    | cons _ _ ih =>
      simp only [SimpleGraph.Walk.support_cons, List.length_cons,
        SimpleGraph.Walk.length_cons, ih]
  rw [List.length_tail, hs]
  omega

private lemma simple_closed_walk_bound [Fintype V] {G : SimpleGraph V}
    {u : V} (p : G.Walk u u) (hp : p.support.tail.Nodup) :
    p.length ≤ longestCycleParam G := by
  by_cases hl : p.length ≤ 2
  · exact hl.trans (circumference_ge_two G)
  have hc := circ_cycle_of_long p hp (by omega)
  unfold longestCycleParam
  apply le_max_of_le_right
  apply le_csSup
  · refine ⟨Fintype.card V, ?_⟩
    rintro _ ⟨x, q, hq, rfl⟩
    obtain ⟨_, hnodup⟩ := hq
    rw [← circ_tail_length q, ← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  · exact ⟨u, p, hc, rfl⟩

private def NoLoop (R : V → V → ℤ → Prop)
    (u v : V) (n : ℕ) (t : ℤ) : Prop :=
  ∀ (x : V) (i j l : ℕ) (a b c : ℤ),
    Route R u x i a → Route R x x j b → Route R x v l c →
    i + j + l = n → a + b + c = t → 0 < j → False

private lemma route_support {G : SimpleGraph V}
    (ha : ∀ u v k, R u v k → G.Adj u v)
    {u v : V} {n : ℕ} {t : ℤ} (p : Route R u v n t)
    (hn : NoLoop R u v n t) :
    ∃ w : G.Walk u v, w.length = n ∧ w.support.Nodup ∧
      ∀ x ∈ w.support, ∃ i j : ℕ, ∃ a b : ℤ,
        Route R u x i a ∧ Route R x v j b ∧ i + j = n ∧ a + b = t := by
  induction p with
  | nil u =>
    refine ⟨.nil, rfl, by simp, ?_⟩
    intro x hx
    have : x = u := by simpa using hx
    subst x
    exact ⟨0, 0, 0, 0, .nil _, .nil _, rfl, by norm_num⟩
  | @cons u v z n k t h p ih =>
    have htail : NoLoop R v z n t := by
      intro x i j l a b c hi hj hl hn' ht' hj'
      exact hn x (i + 1) j l (k + a) b c (.cons h hi) hj hl
        (by omega) (by omega) hj'
    obtain ⟨w, hw, hnodup, hsplit⟩ := ih htail
    have hnot : u ∉ w.support := by
      intro hu
      obtain ⟨i, j, a, b, hi, hj, hn', ht'⟩ := hsplit u hu
      exact hn u 0 (i + 1) j 0 (k + a) b (.nil _) (.cons h hi) hj
        (by omega) (by omega) (by omega)
    refine ⟨.cons (ha u v k h) w, ?_, ?_, ?_⟩
    · simp [hw]
    · simpa using List.nodup_cons.mpr ⟨hnot, hnodup⟩
    · intro x hx
      change x ∈ u :: w.support at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨0, n + 1, 0, k + t, .nil _, .cons h p, by omega, by omega⟩
      · obtain ⟨i, j, a, b, hi, hj, hn', ht'⟩ := hsplit x hx
        exact ⟨i + 1, j, k + a, b, .cons h hi, hj, by omega, by omega⟩

private lemma short_bad_route [Fintype V] {G : SimpleGraph V}
    (ha : ∀ u v k, R u v k → G.Adj u v)
    (hbad : ∃ n : ℕ, ∃ u : V, ∃ t : ℤ, Route R u u n t ∧
      (t + (n : ℤ)) % 2 = 1) :
    ∃ n : ℕ, ∃ u : V, ∃ t : ℤ, Route R u u n t ∧
      (t + (n : ℤ)) % 2 = 1 ∧ n ≤ longestCycleParam G := by
  let P : ℕ → Prop := fun n => ∃ u : V, ∃ t : ℤ,
    Route R u u n t ∧ (t + (n : ℤ)) % 2 = 1
  have hex : ∃ n, P n := hbad
  let N := Nat.find hex
  have hmin : ∀ m, P m → N ≤ m := fun m hm => Nat.find_min' hex hm
  obtain ⟨u, t, p, ht⟩ := (show P N from Nat.find_spec hex)
  refine ⟨N, u, t, p, ht, ?_⟩
  have aux : ∀ {x y : V} {n : ℕ} {k s : ℤ},
      R x y k → Route R y x n s → N = n + 1 →
      (k + s + (N : ℤ)) % 2 = 1 → N ≤ longestCycleParam G := by
    intro x y n k s hxy q hN hodd
    have hn : NoLoop R y x n s := by
      intro z i j l a b c hi hj hl hlen hsum hjpos
      by_cases hb : (b + (j : ℤ)) % 2 = 1
      · have hle := hmin j ⟨z, b, hj, hb⟩
        omega
      · have hrest : Route R x x (i + l + 1) (k + (a + c)) :=
          .cons hxy (route_append hi hl)
        have hrestodd : (k + (a + c) + ((i + l + 1 : ℕ) : ℤ)) % 2 = 1 := by
          omega
        have hle := hmin (i + l + 1) ⟨x, _, hrest, hrestodd⟩
        omega
    obtain ⟨w, hw, hnodup, _⟩ := route_support ha q hn
    let c : G.Walk x x := .cons (ha x y k hxy) w
    have hc : c.support.tail.Nodup := by
      simpa [c] using hnodup
    have hlen : c.length = N := by simp [c, hw, hN]
    exact hlen ▸ simple_closed_walk_bound c hc
  generalize hN : N = m at p ht ⊢
  cases p with
  | nil => norm_num at ht
  | @cons x y z n k s h q =>
    have hN' : N = n + 1 := hN
    have hodd : (k + s + (N : ℤ)) % 2 = 1 := by
      rw [hN']
      exact ht
    rw [← hN']
    exact aux h q hN' hodd

private lemma route_even_of_bipartite {G : SimpleGraph V}
    (hb : IsBipartite G)
    (ha : ∀ u v k, R u v k → G.Adj u v)
    {u : V} {n : ℕ} {k : ℤ} (p : Route R u u n k) :
    n % 2 = 0 := by
  obtain ⟨c⟩ := hb
  have aux : ∀ {x y : V} {m : ℕ} {t : ℤ}, Route R x y m t →
      ((c x).val + m) % 2 = (c y).val := by
    intro x y m t q
    induction q with
    | nil x =>
      have hx := (c x).isLt
      omega
    | @cons x y z m a b h q ih =>
      have hne : c x ≠ c y := c.map_rel (ha x y a h)
      have hne' : (c x).val ≠ (c y).val := fun hh => hne (Fin.ext hh)
      have hx := (c x).isLt
      have hy := (c y).isLt
      omega
  have h := aux p
  omega

private lemma signs_of_closed_routes
    (hs : ∀ u v k, R u v k → R v u (-k))
    (hclosed : ∀ u n t, Route R u u n t → (t + (n : ℤ)) % 2 = 0) :
    ∃ b : V → Bool, ∀ u v k, R u v k → (b u = b v ↔ k % 2 = 1) := by
  let S : V → {s : Set V // s.Nonempty} := fun v =>
    ⟨{u | ∃ n t, Route R u v n t}, ⟨v, 0, 0, .nil v⟩⟩
  let root : {s : Set V // s.Nonempty} → V := fun s => s.2.choose
  have hr : ∀ v, ∃ n t, Route R (root (S v)) v n t :=
    fun v => (S v).2.choose_spec
  choose n t p using hr
  refine ⟨fun v => if (t v + (n v : ℤ)) % 2 = 0 then true else false, ?_⟩
  intro u v k h
  have he : S u = S v := by
    apply Subtype.ext
    ext x
    change (∃ n t, Route R x u n t) ↔ ∃ n t, Route R x v n t
    constructor
    · rintro ⟨l, a, q⟩
      exact ⟨_, _, route_append q (route_single h)⟩
    · rintro ⟨l, a, q⟩
      exact ⟨_, _, route_append q (route_single (hs _ _ _ h))⟩
  have pu := p u
  rw [he] at pu
  have hloop := route_append (route_append pu (route_single h)) (route_reverse hs (p v))
  have hpar := hclosed _ _ _ hloop
  dsimp only
  split_ifs <;> simp <;> omega

private def NearStep (a : V → ℝ) (M d : ℝ) (u v : V) (k : ℤ) : Prop :=
  |a v - a u - 90 * (k : ℝ)| < if k % 2 = 0 then M - d else M

private lemma route_deviation {a : V → ℝ} {M d : ℝ}
    (hd : 0 ≤ d)
    (hR : ∀ u v k, R u v k → NearStep a M d u v k)
    {u v : V} {n : ℕ} {t : ℤ} (p : Route R u v n t) :
    |a v - a u - 90 * (t : ℝ)| ≤ (n : ℝ) * M ∧
    ((t + (n : ℤ)) % 2 = 1 →
      |a v - a u - 90 * (t : ℝ)| < (n : ℝ) * M - d) := by
  induction p with
  | nil u => simp
  | @cons x y z n k t h p ih =>
    have hk := hR x y k h
    unfold NearStep at hk
    have hstep : |a y - a x - 90 * (k : ℝ)| < M := by
      split_ifs at hk <;> linarith
    have htri :
        |a z - a x - 90 * ((k + t : ℤ) : ℝ)| ≤
          |a y - a x - 90 * (k : ℝ)| + |a z - a y - 90 * (t : ℝ)| := by
      rw [show a z - a x - 90 * ((k + t : ℤ) : ℝ) =
        (a y - a x - 90 * (k : ℝ)) + (a z - a y - 90 * (t : ℝ)) by
          push_cast
          ring]
      exact abs_add_le _ _
    push_cast at htri
    constructor
    · push_cast
      linarith [ih.1]
    · intro hodd
      push_cast
      by_cases hk0 : k % 2 = 0
      · rw [if_pos hk0] at hk
        linarith [ih.1]
      · have ht : (t + (n : ℤ)) % 2 = 1 := by omega
        linarith [ih.2 ht]

private lemma signed_assignment [Fintype V] {G : SimpleGraph V}
    (hb : IsBipartite G) (a : V → ℝ) {M d : ℝ}
    (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hbudget : (longestCycleParam G : ℝ) * M - d ≤ 90) :
    ∃ b : V → Bool, ∀ u v, G.Adj u v → ∀ k : ℤ, NearStep a M d u v k →
      (b u = b v ↔ k % 2 = 1) := by
  let R : V → V → ℤ → Prop := fun u v k => G.Adj u v ∧ NearStep a M d u v k
  have ha : ∀ u v k, R u v k → G.Adj u v := fun _ _ _ h => h.1
  have hs : ∀ u v k, R u v k → R v u (-k) := by
    intro u v k h
    refine ⟨h.1.symm, ?_⟩
    have hk := h.2
    unfold NearStep at hk ⊢
    rw [show a u - a v - 90 * ((-k : ℤ) : ℝ) =
      -(a v - a u - 90 * (k : ℝ)) by push_cast; ring, abs_neg]
    have he : (-k) % 2 = 0 ↔ k % 2 = 0 := by omega
    simpa only [he] using hk
  have hc : ∀ x n t, Route R x x n t → (t + (n : ℤ)) % 2 = 0 := by
    intro x n t p
    by_contra hne
    have ho : (t + (n : ℤ)) % 2 = 1 := by omega
    obtain ⟨m, y, s, q, hodd, hm⟩ :=
      short_bad_route ha ⟨n, x, t, p, ho⟩
    have heven := route_even_of_bipartite hb ha q
    have hsodd : s % 2 = 1 := by omega
    have hdev := (route_deviation (a := a) (M := M) hd
      (fun _ _ _ h => h.2) q).2 hodd
    have hmr : (m : ℝ) ≤ (longestCycleParam G : ℝ) := by exact_mod_cast hm
    have hmul := mul_le_mul_of_nonneg_right hmr hM
    have hsabs : 90 ≤ |a y - a y - 90 * (s : ℝ)| := by
      rcases (show s ≤ -1 ∨ 1 ≤ s by omega) with hs' | hs'
      · have hr : (s : ℝ) ≤ -1 := by exact_mod_cast hs'
        exact le_trans (by linarith) (le_abs_self _)
      · have hr : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'
        exact le_trans (by linarith) (neg_le_abs _)
    linarith
  obtain ⟨b, h⟩ := signs_of_closed_routes hs hc
  exact ⟨b, fun u v huv k hk => h u v k ⟨huv, hk⟩⟩

end SignedConstraints

section MissedStarts

private def Localized (L : Finset (Euc 2)) (η a r c : ℝ) (b : Bool) : Prop :=
  ∀ s, IsMissedStartGain L η s →
    ∃ i : ℤ,
      a + 180 * (i : ℝ) + (if b then c else 90) - r ≤ s ∧
      s < a + 180 * (i : ℝ) + (if b then c else 90) + r

private lemma localized_disjoint {V : Type} {G : SimpleGraph V}
    {a : V → ℝ} {r c η : ℝ} (hc : 0 ≤ c)
    {b : V → Bool}
    (hb : ∀ u v, G.Adj u v → ∀ k : ℤ, NearStep a (2 * r + c) c u v k →
      (b u = b v ↔ k % 2 = 1))
    {L : V → Finset (Euc 2)}
    (hL : ∀ u, Localized (L u) η (a u) r c (b u))
    (u v : V) (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ 90 - η := by
  apply gap_le_of_no_common_miss
  intro s hu hv
  obtain ⟨i, hi, hi'⟩ := hL u s hu
  obtain ⟨j, hj, hj'⟩ := hL v s hv
  cases hbu : b u <;> cases hbv : b v
  · simp [hbu, hbv] at hi hi' hj hj'
    let k : ℤ := 2 * (i - j)
    have hk : k % 2 = 0 := by unfold k; omega
    have hn : NearStep a (2 * r + c) c u v k := by
      unfold NearStep
      rw [if_pos hk, abs_lt]
      unfold k
      push_cast
      constructor <;> linarith
    have hh := (hb u v huv k hn).mp (by simp [hbu, hbv])
    omega
  · simp [hbu, hbv] at hi hi' hj hj'
    let k : ℤ := 2 * (i - j) + 1
    have hk : k % 2 = 1 := by unfold k; omega
    have hn : NearStep a (2 * r + c) c u v k := by
      unfold NearStep
      rw [if_neg (show k % 2 ≠ 0 by omega), abs_lt]
      unfold k
      push_cast
      constructor <;> linarith
    have hh := (hb u v huv k hn).mpr hk
    simp [hbu, hbv] at hh
  · simp [hbu, hbv] at hi hi' hj hj'
    let k : ℤ := 2 * (i - j) - 1
    have hk : k % 2 = 1 := by unfold k; omega
    have hn : NearStep a (2 * r + c) c u v k := by
      unfold NearStep
      rw [if_neg (show k % 2 ≠ 0 by omega), abs_lt]
      unfold k
      push_cast
      constructor <;> linarith
    have hh := (hb u v huv k hn).mpr hk
    simp [hbu, hbv] at hh
  · simp [hbu, hbv] at hi hi' hj hj'
    let k : ℤ := 2 * (i - j)
    have hk : k % 2 = 0 := by unfold k; omega
    have hn : NearStep a (2 * r + c) c u v k := by
      unfold NearStep
      rw [if_pos hk, abs_lt]
      unfold k
      push_cast
      constructor <;> linarith
    have hh := (hb u v huv k hn).mp (by simp [hbu, hbv])
    omega

private lemma miss_forbids_ray {L : Finset (Euc 2)} {η s t : ℝ}
    (hm : IsMissedStartGain L η s) (ht : unitVecDeg t ∈ L)
    (hst : s < t) : s + (90 - η) < t := by
  obtain ⟨d, hd, h⟩ := hm
  by_contra! hle
  exact Set.disjoint_left.mp h ht
    ⟨t, ⟨hst, by linarith⟩, rfl⟩

private lemma angle_half_turn (a : ℝ) :
    unitVecDeg (a + 180) = -unitVecDeg a := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_add, degToRad_180,
      Real.cos_add_pi, Real.sin_add_pi]

private lemma angle_full_turn_int (a : ℝ) (k : ℤ) :
    unitVecDeg (a + 360 * (k : ℝ)) = unitVecDeg a := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul, mul_comm] using (hp.zsmul k) a

private lemma diameter_mem {L : Finset (Euc 2)} {a : ℝ}
    (h : unitVecDeg a ∈ L) (h' : -unitVecDeg a ∈ L) (k : ℤ) :
    unitVecDeg (a + 180 * (k : ℝ)) ∈ L := by
  rcases (show k = 2 * (k / 2) ∨ k = 2 * (k / 2) + 1 by omega) with he | he
  · have ht : a + 180 * (k : ℝ) = a + 360 * ((k / 2 : ℤ) : ℝ) := by
      have hh := congrArg (fun n : ℤ => (n : ℝ)) he
      push_cast at hh
      linarith
    rw [ht, angle_full_turn_int]
    exact h
  · have ht : a + 180 * (k : ℝ) = (a + 180) + 360 * ((k / 2 : ℤ) : ℝ) := by
      have hh := congrArg (fun n : ℤ => (n : ℝ)) he
      push_cast at hh
      linarith
    rw [ht, angle_full_turn_int, angle_half_turn]
    exact h'

private lemma orth_cross_localized {L : Finset (Euc 2)} {a δ : ℝ}
    (b : Bool)
    (h₀ : unitVecDeg a ∈ L) (h₁ : -unitVecDeg a ∈ L)
    (h₂ : unitVecDeg (a + 90 + (if b then δ else -δ)) ∈ L)
    (h₃ : -unitVecDeg (a + 90 + (if b then δ else -δ)) ∈ L) :
    Localized L δ a δ δ b := by
  intro s hm
  let i : ℤ := ⌊(s - a) / 180⌋
  have hi : (i : ℝ) ≤ (s - a) / 180 := Int.floor_le _
  have hi' : (s - a) / 180 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hlow : a + 180 * (i : ℝ) ≤ s := by linarith
  have hnext : s < a + 180 * ((i + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hstop := miss_forbids_ray hm (diameter_mem h₀ h₁ (i + 1)) hnext
  push_cast at hstop
  have hm' := diameter_mem h₂ h₃ i
  cases b
  · simp at hm' ⊢
    refine ⟨i, ?_, ?_⟩
    · by_contra! hh
      have hf := miss_forbids_ray hm hm' (by linarith)
      linarith
    · linarith
  · simp at hm' ⊢
    refine ⟨i, ?_, ?_⟩
    · linarith
    · have hf := miss_forbids_ray hm hm' (by linarith)
      linarith

end MissedStarts

section OrthantGeometry

private lemma circ_cos_pos {x : ℝ} (hl : -(Real.pi / 2) < x)
    (hu : x < Real.pi / 2) : 0 < Real.cos x := by
  have hp := Real.pi_pos
  have aux : ∀ y : ℝ, 0 ≤ y → y < Real.pi / 2 → 0 < Real.cos y := by
    intro y hy hy'
    have h := Real.cos_lt_cos_of_nonneg_of_le_pi hy
      (show Real.pi / 2 ≤ Real.pi by linarith) hy'
    rwa [Real.cos_pi_div_two] at h
  rcases le_total 0 x with hx | hx
  · exact aux x hx hu
  · simpa only [Real.cos_neg] using
      aux (-x) (by linarith) (by linarith)

private lemma cos_deg_pos {a : ℝ} (hl : -90 < a) (hu : a < 90) :
    0 < Real.cos (degToRad a) := by
  have hpi := Real.pi_pos
  apply circ_cos_pos
  · unfold degToRad
    nlinarith [mul_lt_mul_of_pos_right hl hpi]
  · unfold degToRad
    nlinarith [mul_lt_mul_of_pos_right hu hpi]

private lemma cos_deg_neg {a : ℝ} (hl : 90 < a) (hu : a < 270) :
    Real.cos (degToRad a) < 0 := by
  have h := cos_deg_pos (a := a - 180) (by linarith) (by linarith)
  rw [degToRad_sub, degToRad_180, Real.cos_sub_pi] at h
  linarith

private lemma cos_deg_neg_left {a : ℝ} (hl : -270 < a) (hu : a < -90) :
    Real.cos (degToRad a) < 0 := by
  have h := cos_deg_neg (a := -a) (by linarith) (by linarith)
  have he : degToRad (-a) = -degToRad a := by unfold degToRad; ring
  rwa [he, Real.cos_neg] at h

private lemma normal_representation {f : Euc 2 →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    ∃ w : Euc 2, ‖w‖ = 1 ∧ ∃ c : ℝ, 0 < c ∧
      ∀ x, f x = c * inner ℝ w x := by
  let w := (InnerProductSpace.toDual ℝ (Euc 2)).symm f.toContinuousLinearMap
  have hw : ∀ x, inner ℝ w x = f x := by
    intro x
    change (InnerProductSpace.toDual ℝ (Euc 2)) w x = f x
    unfold w
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hw0 : w ≠ 0 := by
    intro h
    apply hf
    ext x
    rw [← hw x, h]
    simp
  have hn := norm_pos_iff.mpr hw0
  refine ⟨‖w‖⁻¹ • w, ?_, ‖w‖, hn, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  · intro x
    rw [← hw x, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]

private lemma aligned_normals {f : Forms} (hf : LinearIndependent ℝ f) :
    ∃ α β c d : ℝ, 0 < c ∧ d ≠ 0 ∧ α - 90 ≤ β ∧ β ≤ α + 90 ∧ β ≠ α ∧
      (∀ x, f 0 x = c * inner ℝ (unitVecDeg α) x) ∧
      (∀ x, f 1 x = d * inner ℝ (unitVecDeg β) x) := by
  obtain ⟨w, hw, c, hc, h₀⟩ := normal_representation (hf.ne_zero 0)
  obtain ⟨α, _, rfl⟩ := exists_angle_unitVecDeg hw
  obtain ⟨v, hv, e, he, h₁⟩ := normal_representation (hf.ne_zero 1)
  have hex : ∃ v' : Euc 2, ∃ d : ℝ, ‖v'‖ = 1 ∧ d ≠ 0 ∧
      0 ≤ inner ℝ v' (unitVecDeg α) ∧
      ∀ x, f 1 x = d * inner ℝ v' x := by
    by_cases h : 0 ≤ inner ℝ v (unitVecDeg α)
    · exact ⟨v, e, hv, he.ne', h, h₁⟩
    · refine ⟨-v, -e, by simpa using hv, neg_ne_zero.mpr he.ne', ?_, ?_⟩
      · rw [inner_neg_left]
        linarith
      · intro x
        rw [h₁ x, inner_neg_left]
        ring
  obtain ⟨v', d, hv', hd, hpos, hvf⟩ := hex
  have hmem : v' ∈ closedArcDeg (α - 180 / 2) 180 := by
    rw [closedArcDeg_eq_inner_cap α 180 (by norm_num) (by norm_num)]
    refine ⟨hv', ?_⟩
    rw [show (180 : ℝ) / 2 = 90 by norm_num, degToRad_90, Real.cos_pi_div_two]
    exact hpos
  obtain ⟨β, hβ, rfl⟩ := hmem
  have hne : β ≠ α := by
    intro heq
    subst β
    have hlin : ∑ i : Fin 2, (![d, -c] : Fin 2 → ℝ) i • f i = 0 := by
      rw [Fin.sum_univ_two]
      apply LinearMap.ext
      intro x
      simp [h₀ x, hvf x]
      <;> ring
    have hzero := Fintype.linearIndependent_iff.mp hf _ hlin 0
    exact hd (by simpa using hzero)
  exact ⟨α, β, c, d, hc, hd, by linarith [hβ.1], by linarith [hβ.2],
    hne, h₀, hvf⟩

private lemma list_of_two_diameters {f : Forms} {x y : Euc 2} {b : Bool}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hx₀ : 0 < f 0 x) (hy₀ : 0 < f 0 y)
    (hx₁ : 0 < signVal (!b) * f 1 x) (hy₁ : 0 < signVal b * f 1 y) :
    ∃ T : Rays, IsOrthantTransversal f T ∧ IsAntipodalList T ∧
      x ∈ transversalSet T ∧ -x ∈ transversalSet T ∧
      y ∈ transversalSet T ∧ -y ∈ transversalSet T := by
  let pick : Bool → Euc 2 := fun q => if q = b then y else x
  have hp : ∀ q, ‖pick q‖ = 1 ∧ 0 < f 0 (pick q) ∧
      0 < signVal q * f 1 (pick q) := by
    intro q
    by_cases hq : q = b
    · subst q
      simpa [pick] using And.intro hy (And.intro hy₀ hy₁)
    · have hq' : q = !b := by cases q <;> cases b <;> simp_all
      rw [show pick q = x by simp [pick, hq], hq']
      exact ⟨hx, hx₀, hx₁⟩
  let T : Rays := fun σ =>
    if σ 0 then pick (σ 1) else -pick (!(σ 1))
  have hT : IsOrthantTransversal f T := by
    intro σ
    cases h : σ 0
    · have hh := hp (!(σ 1))
      constructor
      · simpa [T, h] using hh.1
      · intro i
        fin_cases i
        · simpa [T, h, signVal] using hh.2.1
        · cases h' : σ 1 <;>
            simpa [T, h, h', signVal] using hh.2.2
    · have hh := hp (σ 1)
      constructor
      · simpa [T, h] using hh.1
      · intro i
        fin_cases i
        · simpa [T, h, signVal] using hh.2.1
        · simpa [T, h] using hh.2.2
  have hanti : IsAntipodalList T := by
    intro σ
    cases h : σ 0 <;> simp [T, h]
  have hmem : ∀ q, pick q ∈ transversalSet T ∧ -pick q ∈ transversalSet T := by
    intro q
    constructor
    · exact Finset.mem_image.mpr
        ⟨![true, q], Finset.mem_univ _, by simp [T]⟩
    · exact Finset.mem_image.mpr
        ⟨![false, !q], Finset.mem_univ _, by simp [T]⟩
  have hmx := hmem (!b)
  have hmy := hmem b
  have he : (!b) ≠ b := by cases b <;> decide
  simp [pick, he] at hmx hmy
  exact ⟨T, hT, hanti, hmx.1, hmx.2, hmy.1, hmy.2⟩

private lemma orthant_cross {f : Forms} (hf : LinearIndependent ℝ f)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 18) :
    ∃ a : ℝ, ∃ L : Bool → Rays,
      (∀ b, IsOrthantTransversal f (L b) ∧ IsAntipodalList (L b)) ∧
      ∀ b, Localized (transversalSet (L b)) δ a δ δ b := by
  obtain ⟨α, β, c, d, hc, hd0, hlo, hhi, hne, h₀, h₁⟩ :=
    aligned_normals hf
  let m := (α + β) / 2
  let a := m - 90
  obtain ⟨q, hq⟩ : ∃ q : Bool, 0 < signVal q * d := by
    rcases lt_or_gt_of_ne hd0 with h | h
    · exact ⟨false, by simp [signVal]; linarith⟩
    · exact ⟨true, by simpa [signVal] using h⟩
  have hsign : signVal (!q) = -signVal q := by
    cases q <;> norm_num [signVal]
  have hx : ∃ x : Euc 2, ‖x‖ = 1 ∧ 0 < f 0 x ∧
      0 < signVal (!q) * f 1 x ∧
      (x = unitVecDeg a ∨ x = -unitVecDeg a) := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨-unitVecDeg a, by simp [unitVecDeg_norm], ?_, ?_, Or.inr rfl⟩
      · rw [map_neg, h₀, unitVecDeg_inner]
        have hn := cos_deg_neg (a := α - a)
          (by unfold a m; linarith) (by unfold a m; linarith)
        exact neg_pos.mpr (mul_neg_of_pos_of_neg hc hn)
      · rw [map_neg, h₁, unitVecDeg_inner, hsign]
        have hp := cos_deg_pos (a := β - a)
          (by unfold a m; linarith) (by unfold a m; linarith)
        have hh := mul_pos hq hp
        nlinarith
    · refine ⟨unitVecDeg a, unitVecDeg_norm _, ?_, ?_, Or.inl rfl⟩
      · rw [h₀, unitVecDeg_inner]
        exact mul_pos hc (cos_deg_pos
          (by unfold a m; linarith) (by unfold a m; linarith))
      · rw [h₁, unitVecDeg_inner, hsign]
        have hn := cos_deg_neg (a := β - a)
          (by unfold a m; linarith) (by unfold a m; linarith)
        have hh := mul_neg_of_pos_of_neg hq hn
        nlinarith
  obtain ⟨x, hxn, hx₀, hx₁, he⟩ := hx
  have hex : ∀ b : Bool, ∃ T : Rays,
      (IsOrthantTransversal f T ∧ IsAntipodalList T) ∧
      Localized (transversalSet T) δ a δ δ b := by
    intro b
    let t := a + 90 + (if b then δ else -δ)
    have ht₀ : 0 < f 0 (unitVecDeg t) := by
      rw [h₀, unitVecDeg_inner]
      apply mul_pos hc
      apply cos_deg_pos <;> unfold t a m <;> split_ifs <;> linarith
    have ht₁ : 0 < signVal q * f 1 (unitVecDeg t) := by
      rw [h₁, unitVecDeg_inner, ← mul_assoc]
      apply mul_pos hq
      apply cos_deg_pos <;> unfold t a m <;> split_ifs <;> linarith
    obtain ⟨T, hT, hA, hX, hX', hY, hY'⟩ :=
      list_of_two_diameters hxn (unitVecDeg_norm t) hx₀ ht₀ hx₁ ht₁
    refine ⟨T, ⟨hT, hA⟩, ?_⟩
    apply orth_cross_localized b _ _ hY hY'
    · rcases he with he | he
      · rwa [← he]
      · simpa [he] using hX'
    · rcases he with he | he
      · rwa [← he]
      · rwa [← he]
  choose L hL hloc using hex
  exact ⟨a, L, hL, hloc⟩

private lemma orthant_lists_90 {V : Type} (G : SimpleGraph V)
    (f : V → Forms) (hf : ∀ u, LinearIndependent ℝ (f u)) :
    ∃ L : V → Rays,
      (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
      ∀ u v, G.Adj u v →
        circularGapDeg (transversalSet (L u) ∪ transversalSet (L v)) ≤ 90 := by
  have hex := fun u => orthant_cross (hf u) (δ := 0) le_rfl (by norm_num)
  choose a L hL hm using hex
  refine ⟨fun u => L u true, fun u => hL u true, ?_⟩
  intro u v _
  rw [show (90 : ℝ) = 90 - 0 by ring]
  apply gap_le_of_no_common_miss
  intro s hu _
  obtain ⟨i, hi, hi'⟩ := hm u true s hu
  linarith

private lemma orthant_lists_bipartite {V : Type} [Fintype V]
    {G : SimpleGraph V} (hb : IsBipartite G)
    (f : V → Forms) (hf : ∀ u, LinearIndependent ℝ (f u)) :
    ∃ L : V → Rays,
      (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
      ∀ u v, G.Adj u v →
        circularGapDeg (transversalSet (L u) ∪ transversalSet (L v)) ≤
          90 - 90 / (3 * (longestCycleParam G : ℝ) - 1) := by
  let δ := 90 / (3 * (longestCycleParam G : ℝ) - 1)
  obtain ⟨hd, hd', heq⟩ := orth_gain_bounds G
  have hex := fun u => orthant_cross (hf u) hd.le hd'
  choose a L hL hm using hex
  have hbudget : (longestCycleParam G : ℝ) * (2 * δ + δ) - δ ≤ 90 := by
    unfold δ
    linarith
  obtain ⟨b, hsign⟩ := signed_assignment hb a
    (show 0 ≤ 2 * δ + δ by unfold δ; linarith) hd.le hbudget
  refine ⟨fun u => L u (b u), fun u => hL u (b u), ?_⟩
  exact localized_disjoint (L := fun u => transversalSet (L u (b u)))
    hd.le hsign (fun u => hm u (b u))

end OrthantGeometry

section LowerBounds

variable {V : Type} {G : SimpleGraph V}

private lemma orthant_le_antipodal (he : HasEdge G) :
    orthantGap G ≤ orthantGapAntipodal G := by
  let S : Set ℝ := {t | ∃ f : V → Forms,
    (∀ u, LinearIndependent ℝ (f u)) ∧
    t = sInf {m : ℝ | ∃ L : V → Rays,
      (∀ u, IsOrthantTransversal (f u) (L u) ∧ IsAntipodalList (L u)) ∧
      m = maxEdgeGap G (fun u => transversalSet (L u))}}
  have hbd : BddAbove S := by
    refine ⟨360, ?_⟩
    rintro _ ⟨f, _, rfl⟩
    apply real_inf_upper (by norm_num)
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_nonneg he _
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_le_360 he _
  have hnn : 0 ≤ sSup S := by
    rcases S.eq_empty_or_nonempty with h | ⟨t, ht⟩
    · simp [h]
    · apply le_trans _ (le_csSup hbd ht)
      obtain ⟨f, hf, rfl⟩ := ht
      obtain ⟨L, hL, _⟩ := orthant_lists_90 G f hf
      apply le_csInf
      · exact ⟨_, L, hL, rfl⟩
      · rintro _ ⟨T, _, rfl⟩
        exact max_gap_nonneg he _
  unfold orthantGap
  apply real_sup_upper hnn
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨L, hL, _⟩ := orthant_lists_90 G f hf
  let A : Set ℝ := {m | ∃ T : V → Rays,
    (∀ u, IsOrthantTransversal (f u) (T u) ∧ IsAntipodalList (T u)) ∧
    m = maxEdgeGap G (fun u => transversalSet (T u))}
  have hA : sInf A ∈ S := ⟨f, hf, rfl⟩
  apply le_trans _ (le_csSup hbd hA)
  apply le_csInf (show A.Nonempty from ⟨_, L, hL, rfl⟩)
  rintro _ ⟨T, hT, rfl⟩
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨U, _, rfl⟩
    exact max_gap_nonneg he _
  · exact ⟨T, fun u => (hT u).1, rfl⟩

private lemma orthant_lower_of_forms (he : HasEdge G) {g : ℝ}
    (f : V → Forms) (hf : ∀ u, LinearIndependent ℝ (f u))
    (h : ∀ T : V → Rays, (∀ u, IsOrthantTransversal (f u) (T u)) →
      g ≤ maxEdgeGap G (fun u => transversalSet (T u))) :
    g ≤ orthantGap G := by
  unfold orthantGap
  let A : Set ℝ := {m | ∃ T : V → Rays,
    (∀ u, IsOrthantTransversal (f u) (T u)) ∧
    m = maxEdgeGap G (fun u => transversalSet (T u))}
  have hA : g ≤ sInf A := by
    obtain ⟨T, hT, _⟩ := orthant_lists_90 G f hf
    apply le_csInf (show A.Nonempty from ⟨_, T, fun u => (hT u).1, rfl⟩)
    rintro _ ⟨L, hL, rfl⟩
    exact h L hL
  apply hA.trans
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro _ ⟨f', _, rfl⟩
    apply real_inf_upper (by norm_num)
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_nonneg he _
    · rintro _ ⟨L, _, rfl⟩
      exact max_gap_le_360 he _
  · exact ⟨f, hf, rfl⟩

private noncomputable def angleForm (a : ℝ) : Euc 2 →ₗ[ℝ] ℝ where
  toFun := fun v => inner ℝ (unitVecDeg a) v
  map_add' := fun x y => inner_add_right _ _ _
  map_smul' := fun c x => by simp [inner_smul_right]

private lemma angleForm_apply (a t : ℝ) :
    angleForm a (unitVecDeg t) = Real.cos (degToRad (a - t)) :=
  unitVecDeg_inner _ _

private lemma thin_forms_independent {ε : ℝ} (hε : 0 < ε) (hε' : ε < 90) :
    LinearIndependent ℝ (![angleForm 90, angleForm (90 + ε)] : Forms) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have h₀ := DFunLike.congr_fun hg (unitVecDeg 0)
  have h₁ := DFunLike.congr_fun hg (unitVecDeg 90)
  simp [angleForm_apply, degToRad_90, degToRad] at h₀ h₁
  have hz : g 1 = 0 := by
    have hp := cos_deg_neg (a := 90 + ε) (by linarith) (by linarith)
    have hcos : Real.cos (degToRad 90) = 0 := by
      rw [degToRad_90, Real.cos_pi_div_two]
    have hh := DFunLike.congr_fun hg (unitVecDeg 0)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.zero_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, angleForm_apply,
      sub_zero, hcos, mul_zero, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hp.ne
  have hz' : g 0 = 0 := by
    have hh := DFunLike.congr_fun hg (unitVecDeg 90)
    simp [hz, angleForm_apply, degToRad] at hh
    exact hh
  intro i
  fin_cases i <;> assumption

private lemma thin_forms_positive {ε t : ℝ}
    (hε : 0 < ε) (ht : ε < t) (ht' : t < 180) :
    ∀ i, 0 < (![angleForm 90, angleForm (90 + ε)] : Forms) i (unitVecDeg t) := by
  intro i
  fin_cases i
  · change 0 < angleForm 90 (unitVecDeg t)
    rw [angleForm_apply]
    exact cos_deg_pos (by linarith) (by linarith)
  · change 0 < angleForm (90 + ε) (unitVecDeg t)
    rw [angleForm_apply]
    exact cos_deg_pos (by linarith) (by linarith)

private lemma thin_hit_index {ε : ℝ} (hε : 0 < ε)
    {T : Rays}
    (hT : IsOrthantTransversal
      (![angleForm 90, angleForm (90 + ε)] : Forms) T)
    {t : ℝ} (ht : ε < t) (ht' : t < 180)
    (hmem : unitVecDeg t ∈ transversalSet T) :
    T (fun _ => true) = unitVecDeg t := by
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmem
  have he : σ = fun _ => true := by
    funext i
    have hp := thin_forms_positive hε ht ht' i
    have hs := (hT σ).2 i
    rw [hσ] at hs
    cases hi : σ i
    · simp [signVal, hi] at hs
      linarith
    · rfl
  rwa [← he]

private lemma thin_disjoint {ε : ℝ} (hε : 0 < ε) (hε' : ε < 90)
    {T : Rays}
    (hT : IsOrthantTransversal
      (![angleForm 90, angleForm (90 + ε)] : Forms) T)
    (h : ¬ Disjoint (transversalSet T : Set (Euc 2)) (openArcDeg ε (90 - ε))) :
    Disjoint (transversalSet T : Set (Euc 2)) (openArcDeg 90 (90 - ε)) := by
  rw [Set.disjoint_left] at h ⊢
  push Not at h
  obtain ⟨x, hx, t, ht, rfl⟩ := h
  rintro y hy ⟨s, hs, rfl⟩
  have ht' := thin_hit_index hε hT ht.1 (by linarith [ht.2]) hx
  have hs' := thin_hit_index hε hT (by linarith [hs.1]) (by linarith [hs.2]) hy
  have he := congrArg (angleForm 0) (ht'.symm.trans hs')
  rw [angleForm_apply, angleForm_apply] at he
  have hp := cos_deg_pos (a := 0 - t) (by linarith [ht.2]) (by linarith [ht.1])
  have hn := cos_deg_neg_left (a := 0 - s)
    (by linarith [hs.2]) (by linarith [hs.1])
  linarith

private lemma nonbipartite_lower (he : HasEdge G) (hb : ¬ IsBipartite G) :
    90 ≤ orthantGap G := by
  by_contra! hlt
  let ε := min 45 ((90 - orthantGap G) / 2)
  have hε : 0 < ε := by
    unfold ε
    exact lt_min (by norm_num) (by linarith)
  have hε' : ε < 90 := by
    have hh : ε ≤ 45 := min_le_left _ _
    linarith
  have hsmall : orthantGap G < 90 - ε := by
    have hh : ε ≤ (90 - orthantGap G) / 2 := min_le_right _ _
    linarith
  apply (not_le_of_gt hsmall)
  let f : Forms := ![angleForm 90, angleForm (90 + ε)]
  apply orthant_lower_of_forms he (fun _ => f) (fun _ => thin_forms_independent hε hε')
  intro T hT
  let L : V → Finset (Euc 2) := fun u => transversalSet (T u)
  let P : V → Prop := fun u =>
    Disjoint (L u : Set (Euc 2)) (openArcDeg ε (90 - ε))
  by_contra! hgap
  apply hb
  let c : V → Fin 2 := fun u => if P u then 0 else 1
  have hvalid : ∀ {u v}, G.Adj u v → c u ≠ c v := by
    intro u v huv
    have hlt' : circularGapDeg (L u ∪ L v) < 90 - ε :=
      lt_of_le_of_lt (edge_gap_le_max L huv) hgap
    intro heq
    by_cases hu : P u
    · have hv : P v := by
        by_contra hv
        simp [c, hu, hv] at heq
      have hd : Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2))
          (openArcDeg ε (90 - ε)) := by
        rw [Finset.coe_union]
        exact Disjoint.union_left hu hv
      exact (not_le_of_gt hlt') (gap_ge_of_disjoint (by linarith) (by linarith) hd)
    · have hv : ¬ P v := by
        intro hv
        simp [c, hu, hv] at heq
      have hu' := thin_disjoint hε hε' (hT u) hu
      have hv' := thin_disjoint hε hε' (hT v) hv
      have hd : Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2))
          (openArcDeg 90 (90 - ε)) := by
        rw [Finset.coe_union]
        exact Disjoint.union_left hu' hv'
      exact (not_le_of_gt hlt') (gap_ge_of_disjoint (by linarith) (by linarith) hd)
  exact ⟨⟨c, fun {_ _} h => hvalid h⟩⟩

private lemma nonbipartite_equalities (he : HasEdge G) (hb : ¬ IsBipartite G) :
    orthantGap G = 90 ∧ orthantGapAntipodal G = 90 := by
  have hu := orthant_upper_of_lists he (by norm_num : (0 : ℝ) ≤ 90)
    (orthant_lists_90 G)
  have hl := nonbipartite_lower he hb
  exact ⟨le_antisymm hu.1 hl,
    le_antisymm hu.2 (hl.trans (orthant_le_antipodal he))⟩

private lemma bipartite_upper [Fintype V] (he : HasEdge G) (hb : IsBipartite G) :
    orthantGap G ≤ 90 - 90 / (3 * (longestCycleParam G : ℝ) - 1) ∧
    orthantGapAntipodal G ≤ 90 - 90 / (3 * (longestCycleParam G : ℝ) - 1) := by
  apply orthant_upper_of_lists he _ (orthant_lists_bipartite hb)
  linarith [(orth_gain_bounds G).2.1]

private noncomputable def anchorForms (a ε : ℝ) : Forms :=
  ![angleForm (a + 90), angleForm (a + 90 + ε)]

private lemma anchor_independent (a : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 90) :
    LinearIndependent ℝ (anchorForms a ε) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hz : g 1 = 0 := by
    have hh := DFunLike.congr_fun hg (unitVecDeg a)
    have hcos : Real.cos (degToRad 90) = 0 := by
      rw [degToRad_90, Real.cos_pi_div_two]
    have hn := cos_deg_neg (a := 90 + ε) (by linarith) (by linarith)
    simp only [anchorForms, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, angleForm_apply,
      show a + 90 - a = 90 by ring,
      show a + 90 + ε - a = 90 + ε by ring,
      hcos, mul_zero, zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hn.ne
  have hz' : g 0 = 0 := by
    have hh := DFunLike.congr_fun hg (unitVecDeg (a + 90))
    simp [anchorForms, hz, angleForm_apply, degToRad] at hh
    exact hh
  intro i
  fin_cases i <;> assumption

private lemma anchor_same_sign (a t s : ℝ) (i : ℤ)
    (ht : a + 180 * (i : ℝ) < t)
    (ht' : t < a + 180 * (i : ℝ) + 180)
    (hs : a + 180 * (i : ℝ) < s)
    (hs' : s < a + 180 * (i : ℝ) + 180) :
    0 < angleForm (a + 90) (unitVecDeg t) *
      angleForm (a + 90) (unitVecDeg s) := by
  let b := a + 90
  have ht₀ : 0 < inner ℝ (unitVecDeg (b + 180 * (i : ℝ))) (unitVecDeg t) := by
    rw [unitVecDeg_inner]
    apply cos_deg_pos <;> unfold b <;> linarith
  have hs₀ : 0 < inner ℝ (unitVecDeg (b + 180 * (i : ℝ))) (unitVecDeg s) := by
    rw [unitVecDeg_inner]
    apply cos_deg_pos <;> unfold b <;> linarith
  have hh := diameter_mem
    (L := {unitVecDeg b, -unitVecDeg b}) (a := b)
    (by simp) (by simp) i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  change 0 < inner ℝ (unitVecDeg b) (unitVecDeg t) *
    inner ℝ (unitVecDeg b) (unitVecDeg s)
  rcases hh with hh | hh
  · rw [hh] at ht₀ hs₀
    exact mul_pos ht₀ hs₀
  · rw [hh, inner_neg_left] at ht₀ hs₀
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private def AtMostOneRay (L : Finset (Euc 2)) (a ε : ℝ) : Prop :=
  ∀ t s : ℝ, a + ε < t → t < s → s < a + 180 →
    unitVecDeg t ∈ L → unitVecDeg s ∈ L → False

private lemma anchor_one_ray {a ε : ℝ} (hε : 0 < ε)
    {T : Rays} (hT : IsOrthantTransversal (anchorForms a ε) T) (i : ℤ) :
    AtMostOneRay (transversalSet T) (a + 180 * (i : ℝ)) ε := by
  intro t s ht hts hs hmt hms
  obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hmt
  obtain ⟨τ, _, hτ⟩ := Finset.mem_image.mp hms
  have hprod : ∀ j : Fin 2,
      0 < anchorForms a ε j (unitVecDeg t) *
        anchorForms a ε j (unitVecDeg s) := by
    intro j
    fin_cases j
    · exact anchor_same_sign a t s i (by linarith) (by linarith)
        (by linarith) (by linarith)
    · change 0 < angleForm (a + 90 + ε) (unitVecDeg t) *
        angleForm (a + 90 + ε) (unitVecDeg s)
      rw [show a + 90 + ε = a + ε + 90 by ring]
      exact anchor_same_sign (a + ε) t s i (by linarith) (by linarith)
        (by linarith) (by linarith)
  have he : σ = τ := by
    funext j
    have h₁ := (hT σ).2 j
    have h₂ := (hT τ).2 j
    rw [hσ] at h₁
    rw [hτ] at h₂
    have hj := hprod j
    cases hσj : σ j <;> cases hτj : τ j <;>
      simp [signVal, hσj, hτj] at h₁ h₂ ⊢
    · exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h₁.le h₂.le)) hj
    · exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h₁.le h₂.le)) hj
  subst τ
  have hh := congrArg (angleForm (t - 90)) (hσ.symm.trans hτ)
  rw [angleForm_apply, angleForm_apply] at hh
  have hz : Real.cos (degToRad (t - 90 - t)) = 0 := by
    rw [show t - 90 - t = 0 - 90 by ring, degToRad_sub, degToRad_90]
    simp [degToRad]
  have hn := cos_deg_neg_left (a := t - 90 - s) (by linarith) (by linarith)
  linarith

private def RayHit (L : Finset (Euc 2)) (a b : ℝ) : Prop :=
  ∃ t : ℝ, a < t ∧ t < b ∧ unitVecDeg t ∈ L

private lemma edge_hit {L M : Finset (Euc 2)} {a b : ℝ}
    (hg : circularGapDeg (L ∪ M) < b - a) (hl : b - a ≤ 360) :
    RayHit L a b ∨ RayHit M a b := by
  by_contra h
  have hd : Disjoint ((L ∪ M : Finset (Euc 2)) : Set (Euc 2))
      (openArcDeg a (b - a)) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨t, ht, rfl⟩
    apply h
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Or.inl ⟨t, ht.1, by linarith [ht.2], hx⟩
    · exact Or.inr ⟨t, ht.1, by linarith [ht.2], hx⟩
  exact (not_le_of_gt hg)
    (gap_ge_of_disjoint ((gap_nonneg _).trans hg.le) hl hd)

private def Blocked (L : Finset (Euc 2)) (a ε δ : ℝ) (b : Bool) : Prop :=
  ∀ i : ℤ,
    ¬ RayHit L
      (a + 180 * (i : ℝ) + (if b then 0 else 90 - δ) + ε)
      (a + 180 * (i : ℝ) + (if b then 0 else 90 - δ) + (90 + δ))

private lemma leaf_forcing {a ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ)
    {T U : Rays}
    (hT : IsOrthantTransversal (anchorForms a ε) T)
    (hU : IsOrthantTransversal (anchorForms (a + 90) ε) U)
    (hg : circularGapDeg (transversalSet T ∪ transversalSet U) < 90 - δ - ε) :
    ∃ b : Bool, Blocked (transversalSet T) a ε δ b := by
  let L := transversalSet T
  let M := transversalSet U
  let A : ℤ → ℝ := fun i => a + 180 * (i : ℝ)
  let Q : ℤ → Prop := fun i => RayHit L (A i + ε) (A i + 90)
  have ha : ∀ i : ℤ, A (i + 1) = A i + 180 := by
    intro i
    unfold A
    push_cast
    ring
  have hone : ∀ i, AtMostOneRay L (A i) ε :=
    fun i => anchor_one_ray hε hT i
  have htwo : ∀ i, AtMostOneRay M (A i + 90) ε := by
    intro i
    rw [show A i + 90 = a + 90 + 180 * (i : ℝ) by unfold A; ring]
    exact anchor_one_ray hε hU i
  have hfront : ∀ t : ℝ, RayHit L (t + ε) (t + 90 - δ) ∨
      RayHit M (t + ε) (t + 90 - δ) := by
    intro t
    apply edge_hit
    · change circularGapDeg (transversalSet T ∪ transversalSet U) < _
      linarith
    · linarith
  have hback : ∀ t : ℝ, RayHit L (t + δ + ε) (t + 90) ∨
      RayHit M (t + δ + ε) (t + 90) := by
    intro t
    apply edge_hit
    · change circularGapDeg (transversalSet T ∪ transversalSet U) < _
      linarith
    · linarith
  have step : ∀ i : ℤ, Q i →
      RayHit L (A (i + 1) + ε) (A (i + 1) + 90 - δ) := by
    intro i hi
    obtain ⟨t, ht, ht', hmt⟩ := hi
    have hm : RayHit M (A i + 90 + ε) (A i + 90 + 90 - δ) := by
      rcases hfront (A i + 90) with ⟨s, hs, hs', hms⟩ | hm
      · exact (hone i t s ht (by linarith) (by linarith) hmt hms).elim
      · exact hm
    obtain ⟨s, hs, hs', hms⟩ := hm
    rcases hfront (A (i + 1)) with hl | ⟨r, hr, hr', hmr⟩
    · exact hl
    · exact (htwo i s r hs (by linarith [ha i]) (by linarith [ha i])
        hms hmr).elim
  have hnext : ∀ i : ℤ, Q i → Q (i + 1) := by
    intro i hi
    obtain ⟨t, ht, ht', hmt⟩ := step i hi
    exact ⟨t, ht, by linarith, hmt⟩
  have hprev : ∀ i : ℤ, Q (i + 1) → Q i := by
    intro i hi
    obtain ⟨t, ht, ht', hmt⟩ := hnext (i + 1) hi
    refine ⟨t - 360, by linarith [ha i, ha (i + 1)],
      by linarith [ha i, ha (i + 1)], ?_⟩
    have he := unitVecDeg_periodic (t - 360)
    rw [sub_add_cancel] at he
    rwa [← he]
  have hconst : ∀ i : ℤ, Q i ↔ Q 0 := by
    intro i
    induction i using Int.induction_on with
    | zero => rfl
    | succ n ih =>
      exact (Iff.intro (hprev _) (hnext _)).trans ih
    | pred n ih =>
      have h : Q (-(n : ℤ) - 1 + 1) ↔ Q (-(n : ℤ) - 1) :=
        ⟨hprev _, hnext _⟩
      rw [sub_add_cancel] at h
      exact h.symm.trans ih
  by_cases hq : Q 0
  · refine ⟨false, ?_⟩
    intro i
    have hi := step (i - 1) ((hconst _).mpr hq)
    rw [sub_add_cancel] at hi
    obtain ⟨t, ht, ht', hmt⟩ := hi
    change ¬ RayHit L (A i + (90 - δ) + ε) (A i + (90 - δ) + (90 + δ))
    rintro ⟨s, hs, hs', hms⟩
    exact hone i t s ht (by linarith) (by linarith) hmt hms
  · refine ⟨true, ?_⟩
    intro i
    have hm : RayHit M (A (i + 1) + ε) (A (i + 1) + 90 - δ) := by
      rcases hfront (A (i + 1)) with ⟨t, ht, ht', hmt⟩ | hm
      · exact (hq ((hconst _).mp ⟨t, ht, by linarith, hmt⟩)).elim
      · exact hm
    obtain ⟨t, ht, ht', hmt⟩ := hm
    have hl : RayHit L (A i + 90 + δ + ε) (A i + 90 + 90) := by
      rcases hback (A i + 90) with hl | ⟨r, hr, hr', hmr⟩
      · exact hl
      · exact (htwo i r t (by linarith) (by linarith [ha i])
          (by linarith [ha i]) hmr hmt).elim
    obtain ⟨r, hr, hr', hmr⟩ := hl
    change ¬ RayHit L (A i + 0 + ε) (A i + 0 + (90 + δ))
    rintro ⟨s, hs, hs', hms⟩
    exact hone i s r (by linarith) (by linarith) (by linarith) hms hmr

private lemma blocked_conflict {L M : Finset (Euc 2)}
    {a a' ε δ : ℝ} {b b' : Bool}
    (hε : 0 < ε) (hδ : 0 < δ)
    (hL : Blocked L a ε δ b) (hM : Blocked M a' ε δ b')
    (hg : circularGapDeg (L ∪ M) < 90 - δ - ε)
    (i : ℤ)
    (hc : |(a' + 180 * (i : ℝ) + (if b' then 0 else 90 - δ)) -
      (a + (if b then 0 else 90 - δ))| ≤ 2 * δ) :
    False := by
  let x := a + (if b then 0 else 90 - δ)
  let y := a' + 180 * (i : ℝ) + (if b' then 0 else 90 - δ)
  change |y - x| ≤ 2 * δ at hc
  obtain ⟨hl, hu⟩ := abs_le.mp hc
  have hx : ¬ RayHit L (x + ε) (x + (90 + δ)) := by
    simpa [x] using hL 0
  have hy : ¬ RayHit M (y + ε) (y + (90 + δ)) := hM i
  have hit := edge_hit (L := L) (M := M)
    (a := max x y + ε) (b := max x y + (90 - δ))
    (by linarith) (by linarith)
  rcases hit with ⟨t, ht, ht', hmt⟩ | ⟨t, ht, ht', hmt⟩
  · apply hx
    refine ⟨t, by linarith [le_max_left x y], ?_, hmt⟩
    rcases le_total x y with h | h
    · rw [max_eq_right h] at ht'
      linarith
    · rw [max_eq_left h] at ht'
      linarith
  · apply hy
    refine ⟨t, by linarith [le_max_right x y], ?_, hmt⟩
    rcases le_total x y with h | h
    · rw [max_eq_right h] at ht'
      linarith
    · rw [max_eq_left h] at ht'
      linarith

private lemma sharp_obstruction (he : HasEdge G) {ℓ : ℕ}
    (heven : Even ℓ) (hl : 2 ≤ ℓ)
    (a : V → ℝ) (v : Bool → Fin ℓ → V)
    (hroot : ∀ b, v b ⟨0, by omega⟩ = v true ⟨0, by omega⟩)
    (hanchor : ∀ b i, a (v b i) = signVal b * (i.val : ℝ) *
      (90 + 3 * (90 / (3 * (ℓ : ℝ) - 1))))
    (hstep : ∀ b i j, i.val + 1 = j.val → G.Adj (v b i) (v b j))
    (hclose : ∀ b, G.Adj (v b ⟨0, by omega⟩) (v b ⟨ℓ - 1, by omega⟩))
    (hleaf : ∀ b i, ∃ w, G.Adj (v b i) w ∧ a w = a (v b i) + 90) :
    90 - 90 / (3 * (ℓ : ℝ) - 1) ≤ orthantGap G := by
  let δ := 90 / (3 * (ℓ : ℝ) - 1)
  have hlr : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hl
  have hden : 0 < 3 * (ℓ : ℝ) - 1 := by linarith
  have hδ : 0 < δ := div_pos (by norm_num) hden
  have heq : (3 * (ℓ : ℝ) - 1) * δ = 90 := by
    unfold δ
    field_simp
  change 90 - δ ≤ orthantGap G
  by_contra! hlt
  let ε := min 1 ((90 - δ - orthantGap G) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε' : ε < 90 := by
    have h : ε ≤ 1 := min_le_left _ _
    linarith
  have hsmall : orthantGap G < 90 - δ - ε := by
    have h : ε ≤ (90 - δ - orthantGap G) / 2 := min_le_right _ _
    linarith
  apply (not_le_of_gt hsmall)
  apply orthant_lower_of_forms he (fun u => anchorForms (a u) ε)
    (fun u => anchor_independent (a u) hε hε')
  intro T hT
  let L := fun u => transversalSet (T u)
  by_contra! hgap
  have hedge : ∀ x y, G.Adj x y →
      circularGapDeg (L x ∪ L y) < 90 - δ - ε :=
    fun x y h => lt_of_le_of_lt (edge_gap_le_max L h) hgap
  have htype : ∀ b i, ∃ c, Blocked (L (v b i)) (a (v b i)) ε δ c := by
    intro b i
    obtain ⟨w, hw, ha⟩ := hleaf b i
    have ht : IsOrthantTransversal (anchorForms (a w) ε) (T w) := hT w
    rw [ha] at ht
    exact leaf_forcing hε hδ (hT (v b i)) ht (hedge _ _ hw)
  let o : Fin ℓ := ⟨0, by omega⟩
  let last : Fin ℓ := ⟨ℓ - 1, by omega⟩
  obtain ⟨b, hb⟩ := htype true o
  have hstart : Blocked (L (v b o)) (a (v b o)) ε δ b := by
    have hr : v b o = v true o := hroot b
    rw [hr]
    exact hb
  have hall : ∀ k : ℕ, ∀ hk : k < ℓ,
      Blocked (L (v b ⟨k, hk⟩)) (a (v b ⟨k, hk⟩)) ε δ b := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact hstart
    | succ k ih =>
      intro hk
      let i : Fin ℓ := ⟨k, by omega⟩
      let j : Fin ℓ := ⟨k + 1, hk⟩
      have hi : Blocked (L (v b i)) (a (v b i)) ε δ b := ih _
      obtain ⟨c, hc⟩ := htype b j
      by_cases hcb : c = b
      · subst c
        exact hc
      have hcb' : c = !b := by cases c <;> cases b <;> simp_all
      subst c
      exfalso
      apply blocked_conflict hε hδ hi hc (hedge _ _ (hstep b i j rfl))
        (if b then -1 else 1)
      rw [hanchor, hanchor]
      change |signVal b * ((k + 1 : ℕ) : ℝ) * (90 + 3 * δ) +
          180 * ((if b then -1 else 1 : ℤ) : ℝ) +
          (if !b then 0 else 90 - δ) -
          (signVal b * (k : ℝ) * (90 + 3 * δ) +
            (if b then 0 else 90 - δ))| ≤ 2 * δ
      cases b <;> norm_num [signVal, abs_le] <;>
        constructor <;> linarith
  have hend : Blocked (L (v b last)) (a (v b last)) ε δ b :=
    hall (ℓ - 1) (by omega)
  obtain ⟨q, hq⟩ := heven
  have hqr : (ℓ : ℝ) = (q : ℝ) + (q : ℝ) := by exact_mod_cast hq
  have hlast : (last.val : ℝ) = (ℓ : ℝ) - 1 := by
    change ((ℓ - 1 : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega : 1 ≤ ℓ)]
    norm_num
  have hangle : (last.val : ℝ) * (90 + 3 * δ) =
      180 * (q : ℝ) - 2 * δ := by
    rw [hlast]
    linarith
  apply blocked_conflict hε hδ hstart hend (hedge _ _ (hclose b))
    (if b then -(q : ℤ) else (q : ℤ))
  rw [hanchor, hanchor]
  change |signVal b * (last.val : ℝ) * (90 + 3 * δ) +
      180 * ((if b then -(q : ℤ) else (q : ℤ) : ℤ) : ℝ) +
      (if b then 0 else 90 - δ) -
      (signVal b * (o.val : ℝ) * (90 + 3 * δ) +
        (if b then 0 else 90 - δ))| ≤ 2 * δ
  rw [mul_assoc, hangle]
  cases b <;> norm_num [signVal, o, abs_le] <;> linarith

private abbrev Wing (ℓ : ℕ) := (Fin ℓ × Bool) × Bool

private def wingColor {ℓ : ℕ} (x : Wing ℓ) : Fin 2 :=
  ⟨if x.2 then 1 - x.1.1.val % 2 else x.1.1.val % 2, by
    split <;> omega⟩

private def wingFlip {ℓ : ℕ} (x : Wing ℓ) : Wing ℓ :=
  (x.1, !x.2)

private def wingCore {ℓ : ℕ} (r x : Wing ℓ) : Prop :=
  x.2 = false ∧ (x.1.1.val = 0 → x = r)

private def wingLink {ℓ : ℕ} (r x y : Wing ℓ) : Prop :=
  wingColor x ≠ wingColor y ∧
  (x = r ∨ y = r ∨ x.1.2 = y.1.2) ∧
  (¬ wingCore r x → y = wingFlip x) ∧
  (¬ wingCore r y → x = wingFlip y)

private def wingGraph {ℓ : ℕ} (e : V ≃ Wing ℓ) (r : Wing ℓ) :
    SimpleGraph V where
  Adj x y := wingLink r (e x) (e y)
  symm := ⟨by
    intro x y h
    obtain ⟨hc, hb, hx, hy⟩ := h
    exact ⟨hc.symm, by
      rcases hb with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h.symm), hy, hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma circ_walk_core {P : V → Prop}
    (hP : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → P x)
    {u v : V} (p : G.Walk u v) (hp : p.support.Nodup)
    (a b : V) (ha : G.Adj a u) (hb : G.Adj v b)
    (ha' : a ∉ p.support) (hb' : b ∉ p.support)
    (hne : u = v → a ≠ b) :
    ∀ x ∈ p.support, P x := by
  induction p generalizing a b with
  | @nil u =>
    intro x hx
    have he : x = u := by simpa using hx
    subst x
    exact hP u a b ha.symm hb (hne rfl)
  | @cons u v w huv q ih =>
    obtain ⟨hu, hq⟩ := List.nodup_cons.mp hp
    have hav : a ≠ v := by
      intro he
      subst a
      exact ha' (List.mem_cons_of_mem _ (circ_start_mem q))
    have hub : u ≠ b := by
      intro he
      subst b
      exact hb' (by simp)
    have hbq : b ∉ q.support := fun h => hb' (List.mem_cons_of_mem _ h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hP _ _ _ ha.symm huv hav
    · exact ih hq u b huv hb hu hbq (fun _ => hub) x hx

private lemma circ_walk_constant {o : V} {f : V → Bool}
    (h : ∀ x y, G.Adj x y → x ≠ o → y ≠ o → f x = f y)
    {u v : V} (p : G.Walk u v) (ho : o ∉ p.support) :
    ∀ x ∈ p.support, f x = f u := by
  induction p with
  | @nil u =>
    intro x hx
    have he : x = u := by simpa using hx
    rw [he]
  | @cons u v w huv q ih =>
    have hqo : o ∉ q.support := fun h' => ho (List.mem_cons_of_mem _ h')
    have huo : u ≠ o := by
      intro he
      subst u
      exact ho (by simp)
    have hvo : v ≠ o := by
      intro he
      subst v
      exact hqo (circ_start_mem q)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact (ih hqo _ hx).trans (h _ _ huv huo hvo).symm

private lemma circ_walk_branches {o : V} {f : V → Bool}
    (h : ∀ x y, G.Adj x y → x ≠ o → y ≠ o → f x = f y)
    {u v : V} (p : G.Walk u v) (hp : p.support.Nodup) :
    ∀ x ∈ p.support, x ≠ o →
      (u ≠ o ∧ f x = f u) ∨ (v ≠ o ∧ f x = f v) := by
  induction p with
  | @nil u =>
    intro x hx hxo
    have he : x = u := by simpa using hx
    subst he
    exact Or.inl ⟨hxo, rfl⟩
  | @cons u v w huv q ih =>
    obtain ⟨hu, hq⟩ := List.nodup_cons.mp hp
    intro x hx hxo
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Or.inl ⟨hxo, rfl⟩
    · by_cases huo : u = o
      · subst u
        have hconst := circ_walk_constant h q hu
        have hwo : w ≠ o := by
          intro he
          subst w
          exact hu (circ_end_mem q)
        exact Or.inr ⟨hwo, (hconst _ hx').trans
          (hconst _ (circ_end_mem q)).symm⟩
      · rcases ih hq x hx' hxo with ⟨hvo, hfx⟩ | hh
        · exact Or.inl ⟨huo, hfx.trans (h _ _ huv huo hvo).symm⟩
        · exact Or.inr hh

private lemma wing_path_bound {ℓ : ℕ} (e : V ≃ Wing ℓ) (r : Wing ℓ)
    (hr : r.1.1.val = 0)
    {x y : V} (hxy : (wingGraph e r).Adj x y)
    (p : (wingGraph e r).Walk y x) (hp : p.support.Nodup)
    (hl : 1 < p.length) :
    p.support.length ≤ ℓ := by
  let H := wingGraph e r
  let o := e.symm r
  let f : V → Bool := fun u => (e u).1.2
  let P : V → Prop := fun u => wingCore r (e u)
  have hP : ∀ u v w, H.Adj u v → H.Adj u w → v ≠ w → P u := by
    intro u v w huv huw hne
    by_contra hn
    exact hne (e.injective ((huv.2.2.1 hn).trans (huw.2.2.1 hn).symm))
  have hbranch : ∀ u v, H.Adj u v → u ≠ o → v ≠ o → f u = f v := by
    intro u v huv hu hv
    rcases huv.2.1 with he | he | he
    · exact (hu (e.injective (he.trans (e.apply_symm_apply r).symm))).elim
    · exact (hv (e.injective (he.trans (e.apply_symm_apply r).symm))).elim
    · exact he
  have hcore : ∀ u ∈ p.support, P u := by
    cases p with
    | nil => simp at hl
    | @cons y z x hyz q =>
      obtain ⟨hy, hq⟩ := List.nodup_cons.mp hp
      have hzx : z ≠ x := circ_path_ends_ne q hq (by
        simp only [SimpleGraph.Walk.length_cons] at hl
        omega)
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hP _ _ _ hxy.symm hyz hzx.symm
      · exact circ_walk_core hP q hq y y hyz hxy hy hy
          (fun he => (hzx he).elim) u hu
  have hsame : ∀ u ∈ p.support, ∀ v ∈ p.support,
      u ≠ o → v ≠ o → f u = f v := by
    intro u hu v hv huo hvo
    have hu' := circ_walk_branches hbranch p hp u hu huo
    have hv' := circ_walk_branches hbranch p hp v hv hvo
    rcases hu' with ⟨hy, hu'⟩ | ⟨hx, hu'⟩ <;>
      rcases hv' with ⟨hy', hv'⟩ | ⟨hx', hv'⟩
    · exact hu'.trans hv'.symm
    · exact hu'.trans ((hbranch _ _ hxy hx' hy).symm.trans hv'.symm)
    · exact hu'.trans ((hbranch _ _ hxy hx hy').trans hv'.symm)
    · exact hu'.trans hv'.symm
  let idx : V → Fin ℓ := fun u => (e u).1.1
  have hinj : Set.InjOn idx (p.support.toFinset : Set V) := by
    intro u hu v hv he
    have hu' : u ∈ p.support := by simpa using hu
    have hv' : v ∈ p.support := by simpa using hv
    have hcu : wingCore r (e u) := hcore u hu'
    have hcv : wingCore r (e v) := hcore v hv'
    change (e u).1.1 = (e v).1.1 at he
    by_cases hz : (e u).1.1.val = 0
    · have hz' : (e v).1.1.val = 0 := by rwa [← he]
      exact e.injective ((hcu.2 hz).trans (hcv.2 hz').symm)
    · have huo : u ≠ o := by
        intro huo
        apply hz
        rw [huo, show e o = r from e.apply_symm_apply _]
        exact hr
      have hvo : v ≠ o := by
        intro hvo
        apply hz
        rw [he, hvo, show e o = r from e.apply_symm_apply _]
        exact hr
      apply e.injective
      exact Prod.ext (Prod.ext he (hsame u hu' v hv' huo hvo))
        (hcu.1.trans hcv.1.symm)
  have hcard := Finset.card_le_univ (p.support.toFinset.image idx)
  rw [Finset.card_image_iff.mpr hinj, List.toFinset_card_of_nodup hp,
    Fintype.card_fin] at hcard
  exact hcard

private lemma wing_circumference {ℓ : ℕ} (hl : 2 ≤ ℓ)
    (e : V ≃ Wing ℓ) (r : Wing ℓ) (hr : r.1.1.val = 0) :
    longestCycleParam (wingGraph e r) ≤ ℓ := by
  let H := wingGraph e r
  let S : Set ℕ := {k | ∃ (u : V) (p : H.Walk u u), p.IsCycle ∧ p.length = k}
  change max 2 (sSup S) ≤ ℓ
  apply max_le hl
  rcases S.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  apply csSup_le hs
  rintro _ ⟨u, p, hc, rfl⟩
  by_cases h : p.length ≤ 2
  · exact h.trans hl
  obtain ⟨_, hp⟩ := hc
  cases p with
  | nil => simp
  | cons hxy q =>
    have hq : 1 < q.length := by
      simp only [SimpleGraph.Walk.length_cons] at h
      omega
    have hb := wing_path_bound e r hr hxy q hp hq
    have he : q.support.length = q.length + 1 := by
      have ht := circ_tail_length q
      rw [List.length_tail] at ht
      omega
    rw [he] at hb
    exact hb

private lemma sharp_family_lower (ℓ : ℕ) (heven : Even ℓ) (hl : 2 ≤ ℓ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      HasEdge G ∧ IsBipartite G ∧ longestCycleParam G = ℓ ∧
      90 - 90 / (3 * (ℓ : ℝ) - 1) ≤ orthantGap G := by
  let m := Fintype.card (Wing ℓ)
  let e : Fin m ≃ Wing ℓ := (Fintype.equivFin (Wing ℓ)).symm
  let o : Fin ℓ := ⟨0, by omega⟩
  let r : Wing ℓ := ((o, true), false)
  let H := wingGraph e r
  let X : Bool → Fin ℓ → Wing ℓ := fun b i =>
    ((i, if i.val = 0 then true else b), false)
  let v : Bool → Fin ℓ → Fin m := fun b i => e.symm (X b i)
  let δ := 90 / (3 * (ℓ : ℝ) - 1)
  let A : Wing ℓ → ℝ := fun x =>
    signVal x.1.2 * (x.1.1.val : ℝ) * (90 + 3 * δ) +
      (if x.2 then 90 else 0)
  let a : Fin m → ℝ := fun u => A (e u)
  have hX : ∀ b i, e (v b i) = X b i :=
    fun b i => e.apply_symm_apply _
  have hr : ∀ b, X b o = r := by
    intro b
    simp [X, o, r]
  have hxcore : ∀ b i, wingCore r (X b i) := by
    intro b i
    refine ⟨rfl, ?_⟩
    intro hi
    have he : i = o := Fin.ext hi
    rw [he, hr]
  have hroot : ∀ b, v b o = v true o := by
    intro b
    apply e.injective
    rw [hX, hX, hr, hr]
  have hanchor : ∀ b i, a (v b i) =
      signVal b * (i.val : ℝ) * (90 + 3 * δ) := by
    intro b i
    unfold a
    rw [hX]
    by_cases hi : i.val = 0
    · simp [A, X, hi]
    · simp [A, X, hi]
  have hlink : ∀ b i j, i.val % 2 ≠ j.val % 2 →
      H.Adj (v b i) (v b j) := by
    intro b i j hij
    change wingLink r (e (v b i)) (e (v b j))
    rw [hX, hX]
    refine ⟨?_, ?_, fun hn => (hn (hxcore b i)).elim,
      fun hn => (hn (hxcore b j)).elim⟩
    · intro he
      apply hij
      simpa [wingColor, X] using congrArg Fin.val he
    · by_cases hi : i.val = 0
      · exact Or.inl ((hxcore b i).2 hi)
      by_cases hj : j.val = 0
      · exact Or.inr (Or.inl ((hxcore b j).2 hj))
      exact Or.inr (Or.inr (by simp [X, hi, hj]))
  have hstep : ∀ b i j, i.val + 1 = j.val → H.Adj (v b i) (v b j) := by
    intro b i j hij
    exact hlink b i j (by omega)
  have hclose : ∀ b, H.Adj (v b o) (v b ⟨ℓ - 1, by omega⟩) := by
    intro b
    apply hlink
    obtain ⟨k, hk⟩ := heven
    change 0 % 2 ≠ (ℓ - 1) % 2
    omega
  have hleaf : ∀ b i, ∃ w, H.Adj (v b i) w ∧ a w = a (v b i) + 90 := by
    intro b i
    let w := e.symm (wingFlip (X b i))
    have hw : e w = wingFlip (X b i) := e.apply_symm_apply _
    refine ⟨w, ?_, ?_⟩
    · change wingLink r (e (v b i)) (e w)
      rw [hX, hw]
      refine ⟨?_, Or.inr (Or.inr rfl), fun _ => rfl, ?_⟩
      · intro he
        have hh := congrArg Fin.val he
        simp [wingColor, wingFlip, X] at hh
        omega
      · intro _
        simp [wingFlip]
    · unfold a
      rw [hw, hX]
      simp [A, wingFlip, X]
  have he : HasEdge H := ⟨_, _, hclose true⟩
  have hb : IsBipartite H := by
    exact ⟨⟨fun x => wingColor (e x), fun {_ _} h => h.1⟩⟩
  have hlow := sharp_obstruction he heven hl a v hroot hanchor hstep hclose hleaf
  have hle : longestCycleParam H ≤ ℓ := wing_circumference hl e r rfl
  have hge : ℓ ≤ longestCycleParam H := by
    by_contra! hlt
    have hlt' : (longestCycleParam H : ℝ) < (ℓ : ℝ) := by exact_mod_cast hlt
    have hpos : 0 < 3 * (longestCycleParam H : ℝ) - 1 := by
      linarith [circumference_real_ge_two H]
    have hd := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 90)
      hpos (show 3 * (longestCycleParam H : ℝ) - 1 < 3 * (ℓ : ℝ) - 1 by
        linarith)
    linarith [(bipartite_upper he hb).1]
  exact ⟨m, H, he, hb, le_antisymm hle hge, hlow⟩

private lemma sharp_family (ℓ : ℕ) (heven : Even ℓ) (hl : 2 ≤ ℓ) :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      HasEdge G ∧ IsBipartite G ∧ longestCycleParam G = ℓ ∧
      orthantGap G = 90 - 90 / (3 * (ℓ : ℝ) - 1) ∧
      orthantGapAntipodal G = 90 - 90 / (3 * (ℓ : ℝ) - 1) := by
  obtain ⟨m, G, he, hb, hℓ, hlower⟩ := sharp_family_lower ℓ heven hl
  have hu := bipartite_upper he hb
  rw [hℓ] at hu
  exact ⟨m, G, he, hb, hℓ, le_antisymm hu.1 hlower,
    le_antisymm hu.2 (hlower.trans (orthant_le_antipodal he))⟩

end LowerBounds

section BodyLists

private noncomputable def tiltedList (a t p q : ℝ) (b : Bool) :
    Finset (Euc 2) :=
  {unitVecDeg (a + p), unitVecDeg (a + 180 + q),
    unitVecDeg (a + 90 + signVal b * t),
    -unitVecDeg (a + 90 + signVal b * t)}

private lemma tilted_anchor (a t p q : ℝ) (b : Bool) (i : ℤ) :
    ∃ z : ℝ, (z = p ∨ z = q) ∧
      unitVecDeg (a + 180 * (i : ℝ) + z) ∈ tiltedList a t p q b := by
  rcases (show i = 2 * (i / 2) ∨ i = 2 * (i / 2) + 1 by omega) with hi | hi
  · refine ⟨p, Or.inl rfl, ?_⟩
    have he : a + 180 * (i : ℝ) + p =
        a + p + 360 * ((i / 2 : ℤ) : ℝ) := by
      have hh := congrArg (fun k : ℤ => (k : ℝ)) hi
      push_cast at hh
      linarith
    rw [he, angle_full_turn_int]
    simp [tiltedList]
  · refine ⟨q, Or.inr rfl, ?_⟩
    have he : a + 180 * (i : ℝ) + q =
        a + 180 + q + 360 * ((i / 2 : ℤ) : ℝ) := by
      have hh := congrArg (fun k : ℤ => (k : ℝ)) hi
      push_cast at hh
      linarith
    rw [he, angle_full_turn_int]
    simp [tiltedList]

private lemma tilted_localized {a t p q η : ℝ} (b : Bool)
    (hη : 0 < η) (ht : t ≤ 60 * η)
    (hp : |p| ≤ t - η) (hq : |q| ≤ t - η) :
    Localized (tiltedList a t p q b) η a (100 * η) 0 b := by
  intro s hm
  let y := a + 90 + signVal b * t
  let i : ℤ := ⌊(s - y) / 180⌋
  have hi : (i : ℝ) ≤ (s - y) / 180 := Int.floor_le _
  have hi' : (s - y) / 180 < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hlo : y + 180 * (i : ℝ) ≤ s := by linarith
  have hhi : s < y + 180 * ((i + 1 : ℤ) : ℝ) := by
    push_cast
    linarith
  have hmem : unitVecDeg y ∈ tiltedList a t p q b := by
    simp [tiltedList, y]
  have hmem' : -unitVecDeg y ∈ tiltedList a t p q b := by
    simp [tiltedList, y]
  have hstop := miss_forbids_ray hm (diameter_mem hmem hmem' (i + 1)) hhi
  obtain ⟨z, hz, hmz⟩ := tilted_anchor a t p q b (i + 1)
  have hbound : |z| ≤ t - η := by
    rcases hz with rfl | rfl
    · exact hp
    · exact hq
  obtain ⟨hz₀, hz₁⟩ := abs_le.mp hbound
  push_cast at hstop hmz
  cases b
  · refine ⟨i, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp [y, signVal] at hlo
      linarith
    · simp only [Bool.false_eq_true, ↓reduceIte]
      simp [y, signVal] at hstop
      by_cases hs : s < a + 180 * ((i : ℝ) + 1) + z
      · have h := miss_forbids_ray hm hmz hs
        linarith
      · linarith
  · refine ⟨i + 1, ?_, ?_⟩
    · simp only [↓reduceIte]
      push_cast
      simp [y, signVal] at hlo
      by_cases hs : s < a + 180 * ((i : ℝ) + 1) + z
      · have h := miss_forbids_ray hm hmz hs
        linarith
      · linarith
    · simp only [↓reduceIte]
      push_cast
      simp [y, signVal] at hstop
      linarith

private lemma distinct_angles {x y : ℝ} (hxy : x < y) (hspan : y < x + 360) :
    unitVecDeg x ≠ unitVecDeg y := by
  intro he
  let m := (x + y) / 2 + 90
  have hn := cos_deg_neg (a := m - x) (by unfold m; linarith)
    (by unfold m; linarith)
  have hp := cos_deg_pos (a := m - y) (by unfold m; linarith)
    (by unfold m; linarith)
  have hh := congrArg (angleForm m) he
  rw [angleForm_apply, angleForm_apply] at hh
  linarith

private lemma tilted_four {C : Set (Euc 2)} {a t p q η : ℝ}
    (b : Bool) (hη : 0 < η) (hη' : η ≤ 1 / 20)
    (ht : t ≤ 60 * η) (hp : |p| ≤ t - η) (hq : |q| ≤ t - η)
    (hill : IlluminatesSet C (tiltedList a t p q b) (frontier C)) :
    (tiltedList a t p q b).card = 4 ∧ IsFourUnitIllum C (tiltedList a t p q b) := by
  let x := a + p
  let y := a + 90 + signVal b * t
  let z := a + 180 + q
  obtain ⟨hp₀, hp₁⟩ := abs_le.mp hp
  obtain ⟨hq₀, hq₁⟩ := abs_le.mp hq
  have hs : -t ≤ signVal b * t ∧ signVal b * t ≤ t := by
    cases b <;> norm_num [signVal] <;> linarith
  have hxy : x < y := by unfold x y; linarith [hs.1]
  have hyz : y < z := by unfold y z; linarith [hs.2]
  have hzw : z < y + 180 := by unfold z y; linarith [hs.1]
  have hwx : y + 180 < x + 360 := by unfold x y; linarith [hs.2]
  have h₁ := distinct_angles hxy (by linarith)
  have h₂ := distinct_angles (show x < z by linarith) (by linarith)
  have h₃ := distinct_angles (show x < y + 180 by linarith) hwx
  have h₄ := distinct_angles hyz (by linarith)
  have h₅ := distinct_angles (show y < y + 180 by linarith) (by linarith)
  have h₆ := distinct_angles hzw (by linarith)
  rw [angle_half_turn] at h₃ h₅ h₆
  have hcard : (tiltedList a t p q b).card = 4 := by
    change ({unitVecDeg x, unitVecDeg z, unitVecDeg y,
      -unitVecDeg y} : Finset (Euc 2)).card = 4
    rw [Finset.card_insert_of_notMem (by simp [h₁, h₂, h₃]),
      Finset.card_insert_of_notMem (by simp [h₄.symm, h₆]),
      Finset.card_insert_of_notMem (by simp [h₅]),
      Finset.card_singleton]
  refine ⟨hcard, hcard.le, ?_, hill⟩
  intro u hu
  simp only [tiltedList, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl <;> simp [unitVecDeg_norm]

private lemma sin_deg_pos {a : ℝ} (h0 : 0 < a) (h180 : a < 180) :
    0 < Real.sin (degToRad a) := by
  have hpi := Real.pi_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold degToRad; positivity
  · unfold degToRad; nlinarith

private lemma unitVecDeg_combo (a t b : ℝ) :
    Real.sin (degToRad (b - t)) • unitVecDeg a +
      Real.sin (degToRad (t - a)) • unitVecDeg b =
      Real.sin (degToRad (b - a)) • unitVecDeg t := by
  ext i
  fin_cases i <;>
    simp [unitVecDeg, degToRad_sub, Real.sin_sub] <;> ring

private lemma unitVecDeg_lin_indep {a b : ℝ} (hab : a < b) (hspan : b < a + 180)
    {v : Euc 2} (ha : inner ℝ (unitVecDeg a) v = 0)
    (hb : inner ℝ (unitVecDeg b) v = 0) : v = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct] at ha hb
  simp only [unitVecDeg, dotProduct, Fin.sum_univ_two, Pi.star_apply, star_trivial,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one] at ha hb
  have hsin : Real.sin (degToRad (b - a)) ≠ 0 :=
    (sin_deg_pos (by linarith) (by linarith)).ne'
  have hdet : Real.cos (degToRad a) * Real.sin (degToRad b) -
      Real.sin (degToRad a) * Real.cos (degToRad b) =
      Real.sin (degToRad (b - a)) := by
    rw [degToRad_sub, Real.sin_sub]; ring
  have hv0 : Real.sin (degToRad (b - a)) * v 0 = 0 := by
    rw [← hdet]
    linear_combination Real.sin (degToRad b) * ha - Real.sin (degToRad a) * hb
  have hv1 : Real.sin (degToRad (b - a)) * v 1 = 0 := by
    rw [← hdet]
    linear_combination -Real.cos (degToRad b) * ha + Real.cos (degToRad a) * hb
  ext i
  fin_cases i
  · exact (mul_eq_zero.mp hv0).resolve_left hsin
  · exact (mul_eq_zero.mp hv1).resolve_left hsin

private lemma continuous_unitVecDeg : Continuous unitVecDeg := by
  have h0 : Continuous (fun θ : ℝ => Real.cos (degToRad θ)) := by
    unfold degToRad; fun_prop
  have h1 : Continuous (fun θ : ℝ => Real.sin (degToRad θ)) := by
    unfold degToRad; fun_prop
  have hpi : Continuous (fun θ : ℝ => ![Real.cos (degToRad θ), Real.sin (degToRad θ)]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact h0
    · exact h1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.continuous_of_finiteDimensional.comp hpi

private lemma exists_outwardNormal {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z : Euc 2} (hz : z ∈ frontier C) : ∃ N, IsOutwardNormal C z N := by
  obtain ⟨x₀, hx₀⟩ := hC.interior_nonempty
  have hz_not_int : z ∉ interior C := by
    rw [hC.frontier_eq_sdiff] at hz
    exact hz.2
  have hne : x₀ - z ≠ 0 := by
    intro h
    have : x₀ = z := sub_eq_zero.mp h
    exact hz_not_int (this ▸ hx₀)
  have hnot : ¬ Illuminates C (-(x₀ - z)) z := by
    rintro ⟨_, r, hr, hri⟩
    have h1r : 0 < 1 + r := by linarith
    have hz_eq : (r / (1 + r)) • x₀ + (1 / (1 + r)) • (z + r • (-(x₀ - z))) = z := by
      rw [smul_add, smul_smul, smul_neg, smul_sub]
      have hc1 : (r / (1 + r) : ℝ) - 1 / (1 + r) * r = 0 := by field_simp; ring
      have hc2 : (1 / (1 + r) : ℝ) + 1 / (1 + r) * r = 1 := by field_simp
      calc
        (r / (1 + r)) • x₀ + ((1 / (1 + r)) • z + -((1 / (1 + r) * r) • x₀ - (1 / (1 + r) * r) • z))
            = (r / (1 + r) - 1 / (1 + r) * r) • x₀ + (1 / (1 + r) + 1 / (1 + r) * r) • z := by
              rw [sub_smul, add_smul]; abel
        _ = (0 : ℝ) • x₀ + (1 : ℝ) • z := by rw [hc1, hc2]
        _ = z := by simp
    have hmem : z ∈ interior C := by
      rw [← hz_eq]
      exact hC.convex.interior hx₀ hri (by positivity) (by positivity) (by field_simp; ring)
    exact hz_not_int hmem
  have hiff := illuminates_iff_forall_outwardNormal_neg hC hz (neg_ne_zero.mpr hne)
  by_contra hall
  push Not at hall
  exact hnot (hiff.mpr fun N hN => (hall N hN).elim)

private lemma normal_arc_exists {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z : Euc 2} (hz : z ∈ frontier C) :
    ∃ α β : ℝ, α ≤ β ∧ β < α + 180 ∧
      (∀ θ ∈ Icc α β, IsOutwardNormal C z (angleForm θ)) ∧
      (∀ φ : ℝ, (∃ k : ℤ, β + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α + 270) →
        Illuminates C (unitVecDeg φ) z) := by
  obtain ⟨x₀, hx₀⟩ := hC.interior_nonempty
  have hzC : z ∈ C := hC.frontier_subset hz
  have hz_not_int : z ∉ interior C := by
    rw [hC.frontier_eq_sdiff] at hz; exact hz.2
  have hne : x₀ - z ≠ 0 := by
    intro h; exact hz_not_int ((sub_eq_zero.mp h) ▸ hx₀)
  have hnorm_pos : 0 < ‖x₀ - z‖ := norm_pos_iff.mpr hne
  let u₀ : Euc 2 := ‖x₀ - z‖⁻¹ • (x₀ - z)
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
  have hill₀ : Illuminates C u₀ z := by
    refine ⟨by intro h; rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm,
      ‖x₀ - z‖, hnorm_pos, ?_⟩
    have : z + ‖x₀ - z‖ • u₀ = x₀ := by
      simp [u₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    rwa [this]
  obtain ⟨φ₀, _, hφ₀⟩ := exists_angle_unitVecDeg hu₀_norm
  have hillφ₀ : Illuminates C (unitVecDeg φ₀) z := hφ₀ ▸ hill₀
  have hangle_ne : ∀ θ : ℝ, angleForm θ ≠ 0 := by
    intro θ h0
    have h1 := DFunLike.congr_fun h0 (unitVecDeg θ)
    rw [angleForm_apply, sub_self, degToRad, zero_mul, Real.cos_zero] at h1
    norm_num at h1
  have hcos_neg : ∀ θ : ℝ, IsOutwardNormal C z (angleForm θ) →
      Real.cos (degToRad (θ - φ₀)) < 0 := by
    intro θ hN
    have hu_ne : unitVecDeg φ₀ ≠ 0 := by
      intro h; have := unitVecDeg_norm φ₀; rw [h, norm_zero] at this; norm_num at this
    have h := (illuminates_iff_forall_outwardNormal_neg hC hz hu_ne).mp hillφ₀ _ hN
    rwa [angleForm_apply] at h
  let Nang : Set ℝ :=
    Icc (φ₀ + 90) (φ₀ + 270) ∩ ⋂ y ∈ C, {θ : ℝ | inner ℝ (unitVecDeg θ) y ≤ inner ℝ (unitVecDeg θ) z}
  have hmem_out : ∀ θ ∈ Nang, IsOutwardNormal C z (angleForm θ) := by
    intro θ hθ
    refine ⟨hzC, hangle_ne θ, fun y hy => ?_⟩
    exact Set.mem_iInter₂.mp hθ.2 y hy
  have hmem_open : ∀ θ ∈ Nang, φ₀ + 90 < θ ∧ θ < φ₀ + 270 := by
    intro θ hθ
    have hneg := hcos_neg θ (hmem_out θ hθ)
    constructor
    · refine lt_of_le_of_ne hθ.1.1 ?_
      rintro rfl
      rw [show φ₀ + 90 - φ₀ = 90 by ring, degToRad_90, Real.cos_pi_div_two] at hneg
      linarith
    · refine lt_of_le_of_ne hθ.1.2 ?_
      rintro rfl
      have h270 : degToRad (φ₀ + 270 - φ₀) = Real.pi / 2 + Real.pi := by
        unfold degToRad; ring
      rw [h270, Real.cos_add_pi, Real.cos_pi_div_two] at hneg
      linarith
  have hshift_mem : ∀ θ₀ : ℝ, IsOutwardNormal C z (angleForm θ₀) →
      ∃ k : ℤ, θ₀ + 360 * (k : ℝ) ∈ Nang := by
    intro θ₀ hN₀
    let k : ℤ := -⌊(θ₀ - (φ₀ - 90)) / 360⌋
    let θ := θ₀ + 360 * (k : ℝ)
    have hk_le : (⌊(θ₀ - (φ₀ - 90)) / 360⌋ : ℝ) ≤ (θ₀ - (φ₀ - 90)) / 360 := Int.floor_le _
    have hk_lt : (θ₀ - (φ₀ - 90)) / 360 < (⌊(θ₀ - (φ₀ - 90)) / 360⌋ : ℝ) + 1 :=
      Int.lt_floor_add_one _
    have hlo : φ₀ - 90 ≤ θ := by
      unfold θ k; push_cast; linarith
    have hhi : θ < φ₀ + 270 := by
      unfold θ k; push_cast; linarith
    have hN : IsOutwardNormal C z (angleForm θ) := by
      refine ⟨hzC, hangle_ne θ, fun y hy => ?_⟩
      change inner ℝ (unitVecDeg θ) y ≤ inner ℝ (unitVecDeg θ) z
      have heq : unitVecDeg θ = unitVecDeg θ₀ := angle_full_turn_int θ₀ k
      rw [heq]
      exact hN₀.2.2 y hy
    have hneg := hcos_neg θ hN
    have hgt90 : φ₀ + 90 < θ := by
      by_contra! hle
      have hpi := Real.pi_pos
      have hnonneg : 0 ≤ Real.cos (degToRad (θ - φ₀)) := by
        apply Real.cos_nonneg_of_mem_Icc
        constructor <;> (unfold degToRad; nlinarith)
      linarith
    refine ⟨k, ⟨⟨hgt90.le, hhi.le⟩, ?_⟩⟩
    exact Set.mem_iInter₂.mpr fun y hy => hN.2.2 y hy
  have hNang_nonempty : Nang.Nonempty := by
    obtain ⟨N, hN⟩ := exists_outwardNormal hC hz
    obtain ⟨w, hw_norm, c, hc, hNw⟩ := normal_representation hN.2.1
    obtain ⟨θ₀, _, rfl⟩ := exists_angle_unitVecDeg hw_norm
    have hN₀ : IsOutwardNormal C z (angleForm θ₀) := by
      refine ⟨hzC, hangle_ne θ₀, fun y hy => ?_⟩
      have hle := hN.2.2 y hy
      rw [hNw y, hNw z] at hle
      exact le_of_mul_le_mul_left hle hc
    obtain ⟨k, hk⟩ := hshift_mem θ₀ hN₀
    exact ⟨_, hk⟩
  have hNang_compact : IsCompact Nang := by
    apply isCompact_Icc.inter_right
    apply isClosed_biInter
    intro y _
    exact isClosed_le (continuous_unitVecDeg.inner continuous_const)
      (continuous_unitVecDeg.inner continuous_const)
  let α := sInf Nang
  let β := sSup Nang
  have hα_mem : α ∈ Nang := hNang_compact.sInf_mem hNang_nonempty
  have hβ_mem : β ∈ Nang := hNang_compact.sSup_mem hNang_nonempty
  have hα_open := hmem_open α hα_mem
  have hβ_open := hmem_open β hβ_mem
  have hαβ : α ≤ β := csInf_le hNang_compact.bddBelow hβ_mem
  have hspan : β < α + 180 := by linarith [hα_open.1, hβ_open.2]
  refine ⟨α, β, hαβ, hspan, ?_, ?_⟩
  · intro θ ⟨h1, h2⟩
    rcases eq_or_lt_of_le h1 with rfl | h1'
    · exact hmem_out α hα_mem
    rcases eq_or_lt_of_le h2 with rfl | h2'
    · exact hmem_out β hβ_mem
    refine ⟨hzC, hangle_ne θ, fun y hy => ?_⟩
    have hs1 : 0 < Real.sin (degToRad (β - θ)) := sin_deg_pos (by linarith) (by linarith)
    have hs2 : 0 < Real.sin (degToRad (θ - α)) := sin_deg_pos (by linarith) (by linarith)
    have hs3 : 0 < Real.sin (degToRad (β - α)) := sin_deg_pos (by linarith) (by linarith)
    have hα_le : inner ℝ (unitVecDeg α) y ≤ inner ℝ (unitVecDeg α) z :=
      (hmem_out α hα_mem).2.2 y hy
    have hβ_le : inner ℝ (unitVecDeg β) y ≤ inner ℝ (unitVecDeg β) z :=
      (hmem_out β hβ_mem).2.2 y hy
    have hcomb := unitVecDeg_combo α θ β
    have hin : ∀ x : Euc 2,
        Real.sin (degToRad (β - α)) * inner ℝ (unitVecDeg θ) x =
          Real.sin (degToRad (β - θ)) * inner ℝ (unitVecDeg α) x +
          Real.sin (degToRad (θ - α)) * inner ℝ (unitVecDeg β) x := by
      intro x
      have := congrArg (fun u : Euc 2 => inner ℝ u x) hcomb
      simpa [inner_add_left, real_inner_smul_left] using this.symm
    have hmul : Real.sin (degToRad (β - α)) * inner ℝ (unitVecDeg θ) y ≤
        Real.sin (degToRad (β - α)) * inner ℝ (unitVecDeg θ) z := by
      rw [hin y, hin z]
      nlinarith
    exact le_of_mul_le_mul_left hmul hs3
  · intro φ ⟨k, hk1, hk2⟩
    have hu_ne : unitVecDeg φ ≠ 0 := by
      intro h; have := unitVecDeg_norm φ; rw [h, norm_zero] at this; norm_num at this
    rw [illuminates_iff_forall_outwardNormal_neg hC hz hu_ne]
    intro N hN
    obtain ⟨w, hw_norm, c, hc, hNw⟩ := normal_representation hN.2.1
    obtain ⟨θ₀, _, rfl⟩ := exists_angle_unitVecDeg hw_norm
    have hN₀ : IsOutwardNormal C z (angleForm θ₀) := by
      refine ⟨hzC, hangle_ne θ₀, fun y hy => ?_⟩
      have hle := hN.2.2 y hy
      rw [hNw y, hNw z] at hle
      exact le_of_mul_le_mul_left hle hc
    obtain ⟨m, hm⟩ := hshift_mem θ₀ hN₀
    let θ := θ₀ + 360 * (m : ℝ)
    have hα_le : α ≤ θ := csInf_le hNang_compact.bddBelow hm
    have hθ_le : θ ≤ β := le_csSup hNang_compact.bddAbove hm
    rw [hNw (unitVecDeg φ)]
    rw [← angle_full_turn_int θ₀ m, ← angle_full_turn_int φ k, unitVecDeg_inner]
    have hneg : Real.cos (degToRad (θ - (φ + 360 * (k : ℝ)))) < 0 :=
      cos_deg_neg_left (by unfold θ; linarith) (by unfold θ; linarith)
    exact mul_neg_of_pos_of_neg hc hneg

private lemma normal_arcs_disjoint {C : Set (Euc 2)} {z₁ z₂ : Euc 2} (hne : z₁ ≠ z₂)
    {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : ∀ θ ∈ Icc α₁ β₁, IsOutwardNormal C z₁ (angleForm θ))
    (h₂ : ∀ θ ∈ Icc α₂ β₂, IsOutwardNormal C z₂ (angleForm θ)) (k : ℤ) :
    Disjoint (Ioo α₁ β₁) (Ioo (α₂ + 360 * (k : ℝ)) (β₂ + 360 * (k : ℝ))) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hr : 0 < min (β₁ - x) (min (β₂ + 360 * (k : ℝ) - x) 1) / 2 := by
    have : 0 < β₁ - x := by linarith [hx₁.2]
    have : 0 < β₂ + 360 * (k : ℝ) - x := by linarith [hx₂.2]
    positivity
  let y := x + min (β₁ - x) (min (β₂ + 360 * (k : ℝ) - x) 1) / 2
  have hxy : x < y := by unfold y; linarith
  have hspan : y < x + 180 := by
    have : min (β₁ - x) (min (β₂ + 360 * (k : ℝ) - x) 1) ≤ 1 :=
      (min_le_right _ _).trans (min_le_right _ _)
    unfold y; linarith
  have hy₁ : y ∈ Icc α₁ β₁ := by
    have : min (β₁ - x) (min (β₂ + 360 * (k : ℝ) - x) 1) ≤ β₁ - x := min_le_left _ _
    exact ⟨by linarith [hx₁.1], by unfold y; linarith⟩
  have hy₂ : y - 360 * (k : ℝ) ∈ Icc α₂ β₂ := by
    have : min (β₁ - x) (min (β₂ + 360 * (k : ℝ) - x) 1) ≤ β₂ + 360 * (k : ℝ) - x :=
      (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨by unfold y; linarith [hx₂.1], by unfold y; linarith⟩
  have hx₁' : x ∈ Icc α₁ β₁ := ⟨hx₁.1.le, hx₁.2.le⟩
  have hx₂' : x - 360 * (k : ℝ) ∈ Icc α₂ β₂ := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have horth : ∀ t : ℝ, t ∈ Icc α₁ β₁ → t - 360 * (k : ℝ) ∈ Icc α₂ β₂ →
      inner ℝ (unitVecDeg t) (z₁ - z₂) = 0 := by
    intro t ht₁ ht₂
    have hn₁ := h₁ t ht₁
    have hn₂ := h₂ (t - 360 * (k : ℝ)) ht₂
    have hle1 : angleForm t z₂ ≤ angleForm t z₁ := hn₁.2.2 z₂ hn₂.1
    have hle2 : angleForm (t - 360 * (k : ℝ)) z₁ ≤ angleForm (t - 360 * (k : ℝ)) z₂ :=
      hn₂.2.2 z₁ hn₁.1
    have hper : unitVecDeg (t - 360 * (k : ℝ)) = unitVecDeg t := by
      have := angle_full_turn_int t (-k)
      simpa [sub_eq_add_neg, mul_neg] using this
    change inner ℝ (unitVecDeg t) z₂ ≤ inner ℝ (unitVecDeg t) z₁ at hle1
    change inner ℝ (unitVecDeg (t - 360 * (k : ℝ))) z₁ ≤
      inner ℝ (unitVecDeg (t - 360 * (k : ℝ))) z₂ at hle2
    rw [hper] at hle2
    rw [inner_sub_right]
    linarith
  have hv0 := unitVecDeg_lin_indep hxy hspan (horth x hx₁' hx₂') (horth y hy₁ hy₂)
  exact hne (sub_eq_zero.mp hv0)

private lemma sum_disjoint_intervals_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (L R : ι → ℝ) :
    ∀ a b : ℝ, a ≤ b →
      (∀ i ∈ S, a ≤ L i ∧ L i < R i ∧ R i ≤ b) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i ≤ L j ∨ R j ≤ L i) →
      ∑ i ∈ S, (R i - L i) ≤ b - a := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro a b hab hsub hdisj
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp; linarith
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S L hne
    have hcard : (S.erase i₀).card < n := by
      rw [← hn]; exact Finset.card_erase_lt_of_mem hi₀
    have hsub' : ∀ j ∈ S.erase i₀, R i₀ ≤ L j ∧ L j < R j ∧ R j ≤ b := by
      intro j hj
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hne' : i₀ ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hle : L i₀ ≤ L j := hmin j hjS
      rcases hdisj i₀ hi₀ j hjS hne' with h | h
      · exact ⟨h, (hsub j hjS).2.1, (hsub j hjS).2.2⟩
      · exfalso; linarith [(hsub j hjS).2.1]
    have hdisj' : ∀ i ∈ S.erase i₀, ∀ j ∈ S.erase i₀, i ≠ j → R i ≤ L j ∨ R j ≤ L i :=
      fun i hi j hj => hdisj i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj)
    have hih := ih _ hcard (S.erase i₀) rfl (R i₀) b (hsub i₀ hi₀).2.2 hsub' hdisj'
    rw [← Finset.add_sum_erase S (fun i => R i - L i) hi₀]
    linarith [(hsub i₀ hi₀).1]

private lemma disjoint_Ioo_imp_sep {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (hd : Disjoint (Ioo a₁ b₁) (Ioo a₂ b₂)) :
    b₁ ≤ a₂ ∨ b₂ ≤ a₁ := by
  by_contra! h
  obtain ⟨h1, h2⟩ := h
  let m := (max a₁ a₂ + min b₁ b₂) / 2
  have hlo : max a₁ a₂ < min b₁ b₂ := max_lt (lt_min h₁ h2) (lt_min h1 h₂)
  have hm₁ : m ∈ Ioo a₁ b₁ := ⟨by unfold m; linarith [le_max_left a₁ a₂],
    by unfold m; linarith [min_le_left b₁ b₂]⟩
  have hm₂ : m ∈ Ioo a₂ b₂ := ⟨by unfold m; linarith [le_max_right a₁ a₂],
    by unfold m; linarith [min_le_right b₁ b₂]⟩
  exact Set.disjoint_left.mp hd hm₁ hm₂

private lemma sum_disjoint_arcs_le_360 {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (α β : ι → ℝ)
    (hpos : ∀ i ∈ S, α i < β i ∧ β i < α i + 180)
    (hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k : ℤ,
      Disjoint (Ioo (α i) (β i)) (Ioo (α j + 360 * (k : ℝ)) (β j + 360 * (k : ℝ)))) :
    ∑ i ∈ S, (β i - α i) ≤ 360 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · simp
  let c := α i₀
  let m : ι → ℤ := fun i => -⌊(α i - c) / 360⌋
  let L : ι → ℝ := fun i => α i + 360 * (m i : ℝ)
  let R : ι → ℝ := fun i => β i + 360 * (m i : ℝ)
  have hRL : ∀ i, R i - L i = β i - α i := fun i => by unfold L R; ring
  have hsub : ∀ i ∈ S, c ≤ L i ∧ L i < R i ∧ R i ≤ c + 360 := by
    intro i hi
    have hfl := Int.floor_le ((α i - c) / 360)
    have hlt := Int.lt_floor_add_one ((α i - c) / 360)
    have hcL : c ≤ L i := by unfold L m; push_cast; linarith
    have hLc : L i < c + 360 := by unfold L m; push_cast; linarith
    have hLR : L i < R i := by unfold L R; linarith [(hpos i hi).1]
    have hRc : R i ≤ c + 360 := by
      by_cases he : i = i₀
      · subst he
        have hm0 : m i = 0 := by simp [m, c]
        have : R i = β i := by simp [R, hm0]
        rw [this]; linarith [(hpos i hi).2]
      · by_contra! hgt
        have hd := hdisj i₀ hi₀ i hi (Ne.symm he) (m i - 1)
        have hd' : Disjoint (Ioo (c + 360) (β i₀ + 360)) (Ioo (L i) (R i)) := by
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          have hm1 : x - 360 ∈ Ioo (α i₀) (β i₀) :=
            ⟨by unfold c at hx₁; linarith [hx₁.1], by linarith [hx₁.2]⟩
          have hm2 : x - 360 ∈ Ioo (α i + 360 * ((m i - 1 : ℤ) : ℝ))
              (β i + 360 * ((m i - 1 : ℤ) : ℝ)) := by
            unfold L R at hx₂; push_cast
            exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
          exact Set.disjoint_left.mp hd hm1 hm2
        rcases disjoint_Ioo_imp_sep (by unfold c; linarith [(hpos i₀ hi₀).1]) hLR hd' with h | h
        · unfold c at hLc; linarith [(hpos i₀ hi₀).1]
        · linarith
    exact ⟨hcL, hLR, hRc⟩
  have hdisj' : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → R i ≤ L j ∨ R j ≤ L i := by
    intro i hi j hj hne
    have hd := hdisj i hi j hj hne (m j - m i)
    have hd' : Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hm1 : x - 360 * (m i : ℝ) ∈ Ioo (α i) (β i) := by
        unfold L R at hx₁; exact ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      have hm2 : x - 360 * (m i : ℝ) ∈ Ioo (α j + 360 * ((m j - m i : ℤ) : ℝ))
          (β j + 360 * ((m j - m i : ℤ) : ℝ)) := by
        unfold L R at hx₂; push_cast; exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
      exact Set.disjoint_left.mp hd hm1 hm2
    exact disjoint_Ioo_imp_sep (hsub i hi).2.1 (hsub j hj).2.1 hd'
  have hsum := sum_disjoint_intervals_le S L R c (c + 360) (by linarith) hsub hdisj'
  have heq : (∑ i ∈ S, (β i - α i)) = ∑ i ∈ S, (R i - L i) :=
    Finset.sum_congr rfl fun i _ => (hRL i).symm
  linarith

private lemma tilted_illuminates_of_large_light {C : Set (Euc 2)}
    {a t p q : ℝ} {b : Bool} {z : Euc 2} {α β L : ℝ}
    (ht0 : 0 ≤ t) (hp : |p| ≤ t) (hq : |q| ≤ t)
    (hgap : 90 + t + max |p| |q| ≤ L)
    (hlight : ∀ φ : ℝ, (∃ k : ℤ, β + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α + 270) →
      Illuminates C (unitVecDeg φ) z)
    (hd : L < 180 - (β - α)) :
    ∃ u ∈ tiltedList a t p q b, Illuminates C u z := by
  let θ₀ := a + p
  let θ₁ := a + 90 + signVal b * t
  let θ₂ := a + 180 + q
  let θ₃ := a + 270 + signVal b * t
  obtain ⟨hp0, hp1⟩ := abs_le.mp hp
  obtain ⟨hq0, hq1⟩ := abs_le.mp hq
  have hs : -t ≤ signVal b * t ∧ signVal b * t ≤ t := by
    cases b <;> norm_num [signVal] <;> linarith
  have hpL : |p| ≤ max |p| |q| := le_max_left _ _
  have hqL : |q| ≤ max |p| |q| := le_max_right _ _
  have hpm : -max |p| |q| ≤ p ∧ p ≤ max |p| |q| := abs_le.mp hpL
  have hqm : -max |p| |q| ≤ q ∧ q ≤ max |p| |q| := abs_le.mp hqL
  have hg₀ : θ₁ - θ₀ ≤ L := by unfold θ₀ θ₁; linarith [hs.2, hpm.1]
  have hg₁ : θ₂ - θ₁ ≤ L := by unfold θ₁ θ₂; linarith [hs.1, hqm.2]
  have hg₂ : θ₃ - θ₂ ≤ L := by unfold θ₂ θ₃; linarith [hs.2, hqm.1]
  have hg₃ : θ₀ + 360 - θ₃ ≤ L := by unfold θ₀ θ₃; linarith [hs.1, hpm.2]
  let u := β + 90
  let v := α + 270
  have huv : L < v - u := by unfold u v; linarith
  let k : ℤ := ⌊(u - θ₀) / 360⌋
  have hk_le : θ₀ + 360 * (k : ℝ) ≤ u := by
    have := Int.floor_le ((u - θ₀) / 360); linarith
  have hk_lt : u < θ₀ + 360 * ((k : ℝ) + 1) := by
    have := Int.lt_floor_add_one ((u - θ₀) / 360); linarith
  have hm₀ : unitVecDeg θ₀ ∈ tiltedList a t p q b := by simp [tiltedList, θ₀]
  have hm₁ : unitVecDeg θ₁ ∈ tiltedList a t p q b := by simp [tiltedList, θ₁]
  have hm₂ : unitVecDeg θ₂ ∈ tiltedList a t p q b := by simp [tiltedList, θ₂]
  have hm₃ : unitVecDeg θ₃ ∈ tiltedList a t p q b := by
    have : unitVecDeg θ₃ = -unitVecDeg θ₁ := by
      have : θ₃ = θ₁ + 180 := by unfold θ₁ θ₃; ring
      rw [this, angle_half_turn]
    rw [this]; simp [tiltedList, θ₁]
  by_cases h1 : u < θ₁ + 360 * (k : ℝ)
  · exact ⟨unitVecDeg θ₁, hm₁, hlight θ₁ ⟨k, h1, by linarith⟩⟩
  push Not at h1
  by_cases h2 : u < θ₂ + 360 * (k : ℝ)
  · exact ⟨unitVecDeg θ₂, hm₂, hlight θ₂ ⟨k, h2, by linarith⟩⟩
  push Not at h2
  by_cases h3 : u < θ₃ + 360 * (k : ℝ)
  · exact ⟨unitVecDeg θ₃, hm₃, hlight θ₃ ⟨k, h3, by linarith⟩⟩
  push Not at h3
  exact ⟨unitVecDeg θ₀, hm₀, hlight θ₀ ⟨k + 1, by push_cast; linarith, by push_cast; linarith⟩⟩

private lemma perturb_ray_illuminates {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z₁ z₂ x₀ : Euc 2} (hz₁ : z₁ ∈ frontier C) (hz₂ : z₂ ∈ C) (hx₀ : x₀ ∈ interior C)
    (hne : z₂ - z₁ ≠ 0) {a r : ℝ}
    (ha : unitVecDeg a = ‖z₂ - z₁‖⁻¹ • (z₂ - z₁)) (hr : 0 < r) (hr' : r ≤ 90) :
    ∃ p : ℝ, |p| ≤ r ∧ Illuminates C (unitVecDeg (a + p)) z₁ := by
  let w : ℝ → Euc 2 := fun s => (1 - s) • (z₂ - z₁) + s • (x₀ - z₁)
  have hw0 : w 0 = z₂ - z₁ := by simp [w]
  have hw_cont : Continuous w := by unfold w; fun_prop
  have hcos_lt : Real.cos (degToRad r) < 1 := by
    rw [← Real.cos_zero]
    apply Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl
    · unfold degToRad; nlinarith [Real.pi_pos]
    · unfold degToRad; positivity
  let f : ℝ → ℝ := fun s => inner ℝ (‖w s‖⁻¹ • w s) (unitVecDeg a)
  have hf_cont : ContinuousAt f 0 := by
    have hnorm0 : ‖w 0‖ ≠ 0 := by rw [hw0]; exact norm_ne_zero_iff.mpr hne
    have h1 : ContinuousAt (fun s => ‖w s‖⁻¹ • w s) 0 :=
      ((hw_cont.continuousAt.norm.inv₀ hnorm0).smul hw_cont.continuousAt)
    exact h1.inner continuousAt_const
  have hf0 : f 0 = 1 := by
    simp only [f, hw0, ← ha]
    rw [real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), Real.cos (degToRad r) < f s :=
    hf_cont.eventually (isOpen_Ioi.mem_nhds (by rwa [hf0]))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let s := min (δ / 2) (1 / 2)
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hs_lt : Real.cos (degToRad r) < f s := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hmem_int : z₁ + w s ∈ interior C := by
    have heq : z₁ + w s = s • x₀ + (1 - s) • z₂ := by
      unfold w
      rw [smul_sub, smul_sub]
      module
    rw [heq]
    have hseg : s • x₀ + (1 - s) • z₂ ∈ openSegment ℝ x₀ z₂ :=
      ⟨s, 1 - s, hs0, by linarith, by ring, rfl⟩
    exact hC.convex.openSegment_interior_closure_subset_interior hx₀ (subset_closure hz₂) hseg
  have hws_ne : w s ≠ 0 := by
    intro h0
    rw [h0, add_zero] at hmem_int
    rw [hC.frontier_eq_sdiff] at hz₁
    exact hz₁.2 hmem_int
  have hunit : ‖‖w s‖⁻¹ • w s‖ = 1 := by
    have hpos : 0 < ‖w s‖ := norm_pos_iff.mpr hws_ne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hcap : ‖w s‖⁻¹ • w s ∈ closedArcDeg (a - (2 * r) / 2) (2 * r) := by
    rw [closedArcDeg_eq_inner_cap a (2 * r) (by linarith) (by linarith)]
    refine ⟨hunit, ?_⟩
    simpa [show (2 * r) / 2 = r by ring] using hs_lt.le
  obtain ⟨θ, ⟨hlo, hhi⟩, hθ⟩ := hcap
  refine ⟨θ - a, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · have hadd : a + (θ - a) = θ := by ring
    rw [hadd, ← hθ]
    have hill_ws : Illuminates C (w s) z₁ := ⟨hws_ne, 1, one_pos, by simpa using hmem_int⟩
    exact illuminates_smul_pos (inv_pos.mpr (norm_pos_iff.mpr hws_ne)) hill_ws

private lemma exists_perturb_in_open {L R x r : ℝ} (hLR : L < R) (hr : 0 < r)
    (hxL : L ≤ x) (hxR : x ≤ R) :
    ∃ p : ℝ, |p| ≤ r ∧ L < x + p ∧ x + p < R := by
  by_cases hlt : x < R
  · let p := min r ((R - x) / 2)
    have hp0 : 0 < p := lt_min hr (by linarith)
    refine ⟨p, ?_, by linarith, by linarith [min_le_right r ((R - x) / 2)]⟩
    rw [abs_of_pos hp0]; exact min_le_left _ _
  · have heq : x = R := le_antisymm hxR (not_lt.mp hlt)
    let p := -min r ((R - L) / 2)
    have hm0 : 0 < min r ((R - L) / 2) := lt_min hr (by linarith)
    refine ⟨p, ?_, by unfold p; linarith [min_le_right r ((R - L) / 2)],
      by unfold p; linarith⟩
    rw [show |p| = min r ((R - L) / 2) by unfold p; rw [abs_neg, abs_of_pos hm0]]
    exact min_le_left _ _

private lemma body_case_wide {C : Set (Euc 2)} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 20)
    {α β : Euc 2 → ℝ} (S : Finset (Euc 2)) (hS_card : S.card ≤ 4)
    (hlight : ∀ z ∈ frontier C, ∀ φ : ℝ,
      (∃ k : ℤ, β z + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α z + 270) →
      Illuminates C (unitVecDeg φ) z)
    (hnonsharp : ∀ {a p q : ℝ} {b : Bool}, |p| ≤ η / 4 → |q| ≤ η / 4 →
      ∀ z ∈ frontier C, z ∉ S →
        ∃ u ∈ tiltedList a (2 * η) p q b, Illuminates C u z)
    (hwide_all : ∀ z ∈ S, 90 - 60 * η ≤ 180 - (β z - α z)) :
    ∃ a : ℝ, ∀ b : Bool, ∃ t p q : ℝ,
      t ≤ 60 * η ∧ |p| ≤ t - η ∧ |q| ≤ t - η ∧
      IlluminatesSet C (tiltedList a t p q b) (frontier C) := by
  let hits : Euc 2 → Fin 5 → Prop := fun z j =>
    ∃ k : ℤ, β z + 90 + 3 * η < 18 * (j.val : ℝ) + 90 * (k : ℝ) ∧
      18 * (j.val : ℝ) + 90 * (k : ℝ) < α z + 270 - 3 * η
  let bad : Euc 2 → Finset (Fin 5) := fun z => Finset.univ.filter fun j => ¬ hits z j
  have hbad_le : ∀ z ∈ S, (bad z).card ≤ 1 := by
    intro z hz
    rw [Finset.card_le_one]
    intro j₁ hj₁ j₂ hj₂
    by_contra hne
    have hj₁' : ¬ hits z j₁ := (Finset.mem_filter.mp hj₁).2
    have hj₂' : ¬ hits z j₂ := (Finset.mem_filter.mp hj₂).2
    have haux : ∀ i₁ i₂ : Fin 5, i₁.val < i₂.val → ¬ hits z i₁ → ¬ hits z i₂ → False := by
      intro i₁ i₂ hlt hi₁ hi₂
      let m : ℤ := ⌊(β z + 90 + 3 * η) / 90⌋
      let u := β z + 90 + 3 * η - 90 * (m : ℝ)
      let v := α z + 270 - 3 * η - 90 * (m : ℝ)
      have hu0 : 0 ≤ u := by
        have := Int.floor_le ((β z + 90 + 3 * η) / 90); unfold u; linarith
      have hu90 : u < 90 := by
        have := Int.lt_floor_add_one ((β z + 90 + 3 * η) / 90); unfold u; linarith
      have hvu : 90 - 66 * η ≤ v - u := by
        have hdz := hwide_all z hz; unfold u v; linarith
      let a₁ := 18 * (i₁.val : ℝ)
      let a₂ := 18 * (i₂.val : ℝ)
      have ha₁0 : 0 ≤ a₁ := by unfold a₁; positivity
      have ha₂72 : a₂ ≤ 72 := by
        have : i₂.val ≤ 4 := by omega
        have : (i₂.val : ℝ) ≤ 4 := by exact_mod_cast this
        unfold a₂; linarith
      have hsep : a₁ + 18 ≤ a₂ := by
        have : i₁.val + 1 ≤ i₂.val := hlt
        have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast this
        unfold a₁ a₂; linarith
      have hno₂ : ¬ (u < a₂ ∧ a₂ < v) := by
        rintro ⟨h1, h2⟩
        exact hi₂ ⟨m, by unfold u a₂ at h1; linarith, by unfold v a₂ at h2; linarith⟩
      have hno₁' : ¬ (u < a₁ + 90 ∧ a₁ + 90 < v) := by
        rintro ⟨h1, h2⟩
        exact hi₁ ⟨m + 1, by push_cast; unfold u a₁ at h1; linarith,
          by push_cast; unfold v a₁ at h2; linarith⟩
      have ha₂_le_u : a₂ ≤ u := by
        by_contra! hgt
        have hv_le : v ≤ a₂ := by
          by_contra! hvgt; exact hno₂ ⟨hgt, hvgt⟩
        linarith
      have hv_le_90 : v ≤ a₁ + 90 := by
        by_contra! hvgt
        exact hno₁' ⟨by linarith, hvgt⟩
      linarith
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact haux j₁ j₂ hlt hj₁' hj₂'
    · exact haux j₂ j₁ hlt hj₂' hj₁'
  have hunion : (S.biUnion bad).card < (Finset.univ : Finset (Fin 5)).card := by
    calc (S.biUnion bad).card
        ≤ ∑ z ∈ S, (bad z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ S, 1 := Finset.sum_le_sum hbad_le
      _ = S.card := by simp
      _ < 5 := by omega
      _ = (Finset.univ : Finset (Fin 5)).card := by simp
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨18 * (j.val : ℝ), fun b => ⟨2 * η, 0, 0, by linarith,
    by rw [abs_zero]; linarith, by rw [abs_zero]; linarith, fun z hz => ?_⟩⟩
  by_cases hzS : z ∈ S
  · have hhit : hits z j := by
      by_contra hnh
      exact hj (Finset.mem_biUnion.mpr ⟨z, hzS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnh⟩⟩)
    obtain ⟨k, hk1, hk2⟩ := hhit
    have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    let q : ℤ := k / 4
    have hkq : k = 4 * q + k % 4 := by omega
    have hkqr : (k : ℝ) = 4 * (q : ℝ) + ((k % 4 : ℤ) : ℝ) := by exact_mod_cast hkq
    rcases hmod with hm | hm | hm | hm
    · refine ⟨unitVecDeg (18 * (j.val : ℝ) + 0), by simp [tiltedList],
        hlight z hz _ ⟨q, ?_, ?_⟩⟩ <;> (rw [hkqr, hm] at hk1 hk2; push_cast at hk1 hk2; linarith)
    · refine ⟨unitVecDeg (18 * (j.val : ℝ) + 90 + signVal b * (2 * η)),
        by simp [tiltedList], hlight z hz _ ⟨q, ?_, ?_⟩⟩ <;>
        (rw [hkqr, hm] at hk1 hk2; push_cast at hk1 hk2;
         cases b <;> norm_num [signVal] <;> linarith)
    · refine ⟨unitVecDeg (18 * (j.val : ℝ) + 180 + 0), by simp [tiltedList],
        hlight z hz _ ⟨q, ?_, ?_⟩⟩ <;> (rw [hkqr, hm] at hk1 hk2; push_cast at hk1 hk2; linarith)
    · refine ⟨-unitVecDeg (18 * (j.val : ℝ) + 90 + signVal b * (2 * η)),
        by simp [tiltedList], ?_⟩
      rw [← angle_half_turn]
      refine hlight z hz _ ⟨q, ?_, ?_⟩ <;>
        (rw [hkqr, hm] at hk1 hk2; push_cast at hk1 hk2;
         cases b <;> norm_num [signVal] <;> linarith)
  · exact hnonsharp (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) z hz hzS

private lemma body_case_three_narrow {C : Set (Euc 2)} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1 / 20)
    {α β α' β' : Euc 2 → ℝ} (S : Finset (Euc 2)) (z₁ z₂ z₃ : Euc 2)
    (hS3 : S = {z₁, z₂, z₃})
    (hlight : ∀ z ∈ frontier C, ∀ φ : ℝ,
      (∃ k : ℤ, β z + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α z + 270) →
      Illuminates C (unitVecDeg φ) z)
    (hlight' : ∀ z ∈ S, ∀ φ : ℝ,
      β' z + 90 < φ → φ < α' z + 270 → Illuminates C (unitVecDeg φ) z)
    (hnonsharp : ∀ {a p q : ℝ} {b : Bool}, |p| ≤ η / 4 → |q| ≤ η / 4 →
      ∀ z ∈ frontier C, z ∉ S →
        ∃ u ∈ tiltedList a (2 * η) p q b, Illuminates C u z)
    (hnonsharp_width : ∀ z ∈ frontier C, z ∉ S →
      β z - α z ≤ (α' z₂ - β' z₁) + (α' z₃ - β' z₂) + (α' z₁ + 360 - β' z₃))
    (hd₁_pos : 0 < 180 - (β' z₁ - α' z₁))
    (hd₂_pos : 0 < 180 - (β' z₂ - α' z₂))
    (hd₃_pos : 0 < 180 - (β' z₃ - α' z₃))
    (hd₁_lt : 180 - (β' z₁ - α' z₁) < 90 - 60 * η)
    (hd₂_le : 180 - (β' z₂ - α' z₂) ≤ 90 + 10 * η)
    (hd₃_le : 180 - (β' z₃ - α' z₃) ≤ 90 + 10 * η)
    (h12 : β' z₁ ≤ α' z₂) (h23 : β' z₂ ≤ α' z₃) (h31 : β' z₃ ≤ α' z₁ + 360) :
    ∃ a : ℝ, ∀ b : Bool, ∃ t p q : ℝ,
      t ≤ 60 * η ∧ |p| ≤ t - η ∧ |q| ≤ t - η ∧
      IlluminatesSet C (tiltedList a t p q b) (frontier C) := by
  have hz₁S : z₁ ∈ S := by rw [hS3]; simp
  have hz₂S : z₂ ∈ S := by rw [hS3]; simp
  have hz₃S : z₃ ∈ S := by rw [hS3]; simp
  let d₁ := 180 - (β' z₁ - α' z₁)
  let d₂ := 180 - (β' z₂ - α' z₂)
  let d₃ := 180 - (β' z₃ - α' z₃)
  let g₁ := α' z₂ - β' z₁
  let g₂ := α' z₃ - β' z₂
  let g₃ := α' z₁ + 360 - β' z₃
  have hg₁ : 0 ≤ g₁ := by unfold g₁; linarith
  have hg₂ : 0 ≤ g₂ := by unfold g₂; linarith
  have hg₃ : 0 ≤ g₃ := by unfold g₃; linarith
  have hgsum : g₁ + g₂ + g₃ = d₁ + d₂ + d₃ - 180 := by unfold g₁ g₂ g₃ d₁ d₂ d₃; ring
  let m₁ := (α' z₁ + β' z₁) / 2 + 180
  have hJ₁L : β' z₁ + 90 = m₁ - d₁ / 2 := by unfold m₁ d₁; ring
  have hJ₁R : α' z₁ + 270 = m₁ + d₁ / 2 := by unfold m₁ d₁; ring
  have hJ₂L : β' z₂ + 90 = m₁ + 180 - d₁ / 2 - d₂ + g₁ := by unfold m₁ d₁ d₂ g₁; ring
  have hJ₂R : α' z₂ + 270 = m₁ + 180 - d₁ / 2 + g₁ := by unfold m₁ d₁ g₁; ring
  have hJ₃L : β' z₃ + 90 = m₁ + 180 + d₁ / 2 - g₃ := by unfold m₁ d₁ g₃; ring
  have hJ₃R : α' z₃ + 270 = m₁ + 180 + d₁ / 2 + d₃ - g₃ := by unfold m₁ d₁ d₃ g₃; ring
  -- Subcase 4a
  by_cases h4a : 4 * η ≤ 90 - d₂ + min g₁ d₂ + g₂
  · let a := m₁ - d₁ / 2 + max 0 (g₁ - d₂)
    have ha1L : β' z₁ + 90 ≤ a := by rw [hJ₁L]; unfold a; linarith [le_max_left 0 (g₁ - d₂)]
    have ha1R : a ≤ α' z₁ + 270 := by
      rw [hJ₁R]; unfold a
      have : g₁ - d₂ ≤ d₁ := by linarith
      linarith [max_le hd₁_pos.le this]
    obtain ⟨p, hp, hpL, hpR⟩ := exists_perturb_in_open (by linarith) (by linarith : 0 < η / 4)
      ha1L ha1R
    have ha2L : β' z₂ + 90 ≤ a + 180 := by
      rw [hJ₂L]; unfold a; linarith [le_max_right 0 (g₁ - d₂)]
    have ha2R : a + 180 ≤ α' z₂ + 270 := by
      rw [hJ₂R]; unfold a; linarith [max_le hg₁ (show g₁ - d₂ ≤ g₁ by linarith)]
    obtain ⟨q, hq, hqL, hqR⟩ := exists_perturb_in_open (by linarith) (by linarith : 0 < η / 4)
      ha2L ha2R
    refine ⟨a, fun b => ⟨2 * η, p, q, by linarith, by linarith, by linarith, fun z hz => ?_⟩⟩
    by_cases h1 : z = z₁
    · subst h1; exact ⟨unitVecDeg (a + p), by simp [tiltedList], hlight' z hz₁S _ hpL hpR⟩
    by_cases h2 : z = z₂
    · subst h2; exact ⟨unitVecDeg (a + 180 + q), by simp [tiltedList], hlight' z hz₂S _ hqL hqR⟩
    by_cases h3 : z = z₃
    · subst h3
      refine ⟨-unitVecDeg (a + 90 + signVal b * (2 * η)), by simp [tiltedList], ?_⟩
      rw [← angle_half_turn]
      refine hlight' z hz₃S _ ?_ ?_
      · have hs : -2 * η ≤ signVal b * (2 * η) := by
          cases b
          · simp [signVal]
          · simp [signVal]; linarith
        unfold a; linarith [hJ₃L, le_max_left 0 (g₁ - d₂)]
      · have hs : signVal b * (2 * η) ≤ 2 * η := by
          cases b
          · simp [signVal]; linarith
          · simp [signVal]
        have hmin_eq : g₁ - max 0 (g₁ - d₂) = min g₁ d₂ := by
          rcases le_total g₁ d₂ with h | h
          · rw [max_eq_left (by linarith), min_eq_left h]; ring
          · rw [max_eq_right (by linarith), min_eq_right h]; ring
        unfold a; linarith [hJ₃R]
    have hzn : z ∉ S := by rw [hS3]; simp [h1, h2, h3]
    exact hnonsharp hp hq z hz hzn
  -- Subcase 4b
  by_cases h4b : 4 * η ≤ 90 - d₃ + min g₃ d₃ + g₂
  · let a := m₁ + d₁ / 2 - max 0 (g₃ - d₃)
    have ha1L : β' z₁ + 90 ≤ a := by
      rw [hJ₁L]; unfold a
      have : g₃ - d₃ ≤ d₁ := by linarith
      linarith [max_le hd₁_pos.le this]
    have ha1R : a ≤ α' z₁ + 270 := by rw [hJ₁R]; unfold a; linarith [le_max_left 0 (g₃ - d₃)]
    obtain ⟨p, hp, hpL, hpR⟩ := exists_perturb_in_open (by linarith) (by linarith : 0 < η / 4)
      ha1L ha1R
    have ha3L : β' z₃ + 90 ≤ a + 180 := by
      rw [hJ₃L]; unfold a; linarith [max_le hg₃ (show g₃ - d₃ ≤ g₃ by linarith)]
    have ha3R : a + 180 ≤ α' z₃ + 270 := by
      rw [hJ₃R]; unfold a; linarith [le_max_right 0 (g₃ - d₃)]
    obtain ⟨q, hq, hqL, hqR⟩ := exists_perturb_in_open (by linarith) (by linarith : 0 < η / 4)
      ha3L ha3R
    refine ⟨a, fun b => ⟨2 * η, p, q, by linarith, by linarith, by linarith, fun z hz => ?_⟩⟩
    by_cases h1 : z = z₁
    · subst h1; exact ⟨unitVecDeg (a + p), by simp [tiltedList], hlight' z hz₁S _ hpL hpR⟩
    by_cases h2 : z = z₂
    · subst h2
      refine ⟨unitVecDeg (a + 90 + signVal b * (2 * η)), by simp [tiltedList],
        hlight' z hz₂S _ ?_ ?_⟩
      · have hs : -2 * η ≤ signVal b * (2 * η) := by
          cases b
          · simp [signVal]
          · simp [signVal]; linarith
        have hmin_eq : g₃ - max 0 (g₃ - d₃) = min g₃ d₃ := by
          rcases le_total g₃ d₃ with h | h
          · rw [max_eq_left (by linarith), min_eq_left h]; ring
          · rw [max_eq_right (by linarith), min_eq_right h]; ring
        unfold a; linarith [hJ₂L]
      · have hs : signVal b * (2 * η) ≤ 2 * η := by
          cases b
          · simp [signVal]; linarith
          · simp [signVal]
        unfold a; linarith [hJ₂R, le_max_left 0 (g₃ - d₃)]
    by_cases h3 : z = z₃
    · subst h3; exact ⟨unitVecDeg (a + 180 + q), by simp [tiltedList], hlight' z hz₃S _ hqL hqR⟩
    have hzn : z ∉ S := by rw [hS3]; simp [h1, h2, h3]
    exact hnonsharp hp hq z hz hzn
  -- Subcase 4c: neither 4a nor 4b holds
  push Not at h4a h4b
  have hd₂_gt : 90 - 4 * η < d₂ := by
    have : 0 ≤ min g₁ d₂ := le_min hg₁ hd₂_pos.le
    linarith
  have hd₃_gt : 90 - 4 * η < d₃ := by
    have : 0 ≤ min g₃ d₃ := le_min hg₃ hd₃_pos.le
    linarith
  have hg₁_lt : g₁ < 14 * η := by
    have hmin_lt : min g₁ d₂ < 14 * η := by linarith
    rcases le_total g₁ d₂ with h | h
    · rwa [min_eq_left h] at hmin_lt
    · rw [min_eq_right h] at hmin_lt; linarith
  have hg₃_lt : g₃ < 14 * η := by
    have hmin_lt : min g₃ d₃ < 14 * η := by linarith
    rcases le_total g₃ d₃ with h | h
    · rwa [min_eq_left h] at hmin_lt
    · rw [min_eq_right h] at hmin_lt; linarith
  have hg₂_lt : g₂ < 14 * η := by
    have : 0 ≤ min g₁ d₂ := le_min hg₁ hd₂_pos.le
    linarith
  have hd₁_small : d₁ < 50 * η := by linarith
  refine ⟨m₁, fun b => ?_⟩
  cases b
  · -- b = false: L_-
    let q := -d₁ / 2 + g₁ - η
    have hq_abs : |q| ≤ 26 * η := by
      rw [abs_le]; unfold q; constructor <;> linarith
    refine ⟨60 * η, 0, q, le_rfl, by rw [abs_zero]; linarith, by linarith, fun z hz => ?_⟩
    by_cases h1 : z = z₁
    · subst h1
      refine ⟨unitVecDeg (m₁ + 0), by simp [tiltedList], hlight' z hz₁S _ ?_ ?_⟩ <;>
        linarith [hJ₁L, hJ₁R]
    by_cases h2 : z = z₂
    · subst h2
      refine ⟨unitVecDeg (m₁ + 180 + q), by simp [tiltedList], hlight' z hz₂S _ ?_ ?_⟩ <;>
        (unfold q; linarith [hJ₂L, hJ₂R])
    by_cases h3 : z = z₃
    · subst h3
      refine ⟨-unitVecDeg (m₁ + 90 + signVal false * (60 * η)), by simp [tiltedList], ?_⟩
      rw [← angle_half_turn]
      refine hlight' z hz₃S _ ?_ ?_ <;> (norm_num [signVal]; linarith [hJ₃L, hJ₃R])
    have hzn : z ∉ S := by rw [hS3]; simp [h1, h2, h3]
    have hwid : β z - α z ≤ g₁ + g₂ + g₃ := hnonsharp_width z hz hzn
    exact tilted_illuminates_of_large_light (t := 60 * η) (L := 90 + 86 * η)
      (by linarith) (by rw [abs_zero]; linarith) (by linarith)
      (by linarith [max_le (show |(0 : ℝ)| ≤ 26 * η by rw [abs_zero]; linarith) hq_abs])
      (hlight z hz) (by linarith)
  · -- b = true: L_+
    let q := d₁ / 2 - g₃ + η
    have hq_abs : |q| ≤ 26 * η := by
      rw [abs_le]; unfold q; constructor <;> linarith
    refine ⟨60 * η, 0, q, le_rfl, by rw [abs_zero]; linarith, by linarith, fun z hz => ?_⟩
    by_cases h1 : z = z₁
    · subst h1
      refine ⟨unitVecDeg (m₁ + 0), by simp [tiltedList], hlight' z hz₁S _ ?_ ?_⟩ <;>
        linarith [hJ₁L, hJ₁R]
    by_cases h2 : z = z₂
    · subst h2
      refine ⟨unitVecDeg (m₁ + 90 + signVal true * (60 * η)), by simp [tiltedList],
        hlight' z hz₂S _ ?_ ?_⟩ <;> (norm_num [signVal]; linarith [hJ₂L, hJ₂R])
    by_cases h3 : z = z₃
    · subst h3
      refine ⟨unitVecDeg (m₁ + 180 + q), by simp [tiltedList], hlight' z hz₃S _ ?_ ?_⟩ <;>
        (unfold q; linarith [hJ₃L, hJ₃R])
    have hzn : z ∉ S := by rw [hS3]; simp [h1, h2, h3]
    have hwid : β z - α z ≤ g₁ + g₂ + g₃ := hnonsharp_width z hz hzn
    exact tilted_illuminates_of_large_light (t := 60 * η) (L := 90 + 86 * η)
      (by linarith) (by rw [abs_zero]; linarith) (by linarith)
      (by linarith [max_le (show |(0 : ℝ)| ≤ 26 * η by rw [abs_zero]; linarith) hq_abs])
      (hlight z hz) (by linarith)

private lemma body_tilted_illumination {C : Set (Euc 2)} (hC : IsConvexBody C)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 20) :
    ∃ a : ℝ, ∀ b : Bool, ∃ t p q : ℝ,
      t ≤ 60 * η ∧ |p| ≤ t - η ∧ |q| ≤ t - η ∧
      IlluminatesSet C (tiltedList a t p q b) (frontier C) := by
  have harc : ∀ z : Euc 2, z ∈ frontier C →
      ∃ α β : ℝ, α ≤ β ∧ β < α + 180 ∧
        (∀ θ ∈ Icc α β, IsOutwardNormal C z (angleForm θ)) ∧
        (∀ φ : ℝ, (∃ k : ℤ, β + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α + 270) →
          Illuminates C (unitVecDeg φ) z) :=
    fun z hz => normal_arc_exists hC hz
  let α : Euc 2 → ℝ := fun z => if hz : z ∈ frontier C then (harc z hz).choose else 0
  let β : Euc 2 → ℝ := fun z => if hz : z ∈ frontier C then (harc z hz).choose_spec.choose else 0
  have hαβ : ∀ z ∈ frontier C, α z ≤ β z ∧ β z < α z + 180 := by
    intro z hz
    simp only [α, β, hz, ↓reduceDIte]
    exact ⟨(harc z hz).choose_spec.choose_spec.1, (harc z hz).choose_spec.choose_spec.2.1⟩
  have hnorm : ∀ z ∈ frontier C, ∀ θ ∈ Icc (α z) (β z), IsOutwardNormal C z (angleForm θ) := by
    intro z hz
    simp only [α, β, hz, ↓reduceDIte]
    exact (harc z hz).choose_spec.choose_spec.2.2.1
  have hlight : ∀ z ∈ frontier C, ∀ φ : ℝ,
      (∃ k : ℤ, β z + 90 < φ + 360 * (k : ℝ) ∧ φ + 360 * (k : ℝ) < α z + 270) →
      Illuminates C (unitVecDeg φ) z := by
    intro z hz
    simp only [α, β, hz, ↓reduceDIte]
    exact (harc z hz).choose_spec.choose_spec.2.2.2
  let d : Euc 2 → ℝ := fun z => 180 - (β z - α z)
  let Sharp : Set (Euc 2) := {z ∈ frontier C | d z ≤ 90 + 10 * η}
  have hdisj_front : ∀ z₁ ∈ frontier C, ∀ z₂ ∈ frontier C, z₁ ≠ z₂ → ∀ k : ℤ,
      Disjoint (Ioo (α z₁) (β z₁)) (Ioo (α z₂ + 360 * (k : ℝ)) (β z₂ + 360 * (k : ℝ))) :=
    fun z₁ hz₁ z₂ hz₂ hne k => normal_arcs_disjoint hne (hnorm z₁ hz₁) (hnorm z₂ hz₂) k
  have hsharp_card_le : ∀ F : Finset (Euc 2), (↑F : Set (Euc 2)) ⊆ Sharp → F.card ≤ 4 := by
    intro F hF
    by_contra! hgt
    have hsum := sum_disjoint_arcs_le_360 F α β
      (fun z hz => by
        have hzs := hF hz
        have hdz : d z ≤ 90 + 10 * η := hzs.2
        have hsp := (hαβ z hzs.1).2
        unfold d at hdz
        exact ⟨by linarith, hsp⟩)
      (fun z₁ hz₁ z₂ hz₂ hne k => hdisj_front z₁ (hF hz₁).1 z₂ (hF hz₂).1 hne k)
    have hlow : (F.card : ℝ) * (90 - 10 * η) ≤ ∑ z ∈ F, (β z - α z) := by
      calc (F.card : ℝ) * (90 - 10 * η)
          = ∑ _z ∈ F, (90 - 10 * η) := by simp; ring
        _ ≤ ∑ z ∈ F, (β z - α z) := Finset.sum_le_sum fun z hz => by
            have hdz : d z ≤ 90 + 10 * η := (hF hz).2
            unfold d at hdz; linarith
    have hcard5 : (5 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
    nlinarith
  have hSharp_fin : Sharp.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 5
    have hle := hsharp_card_le F hFsub
    omega
  let S : Finset (Euc 2) := hSharp_fin.toFinset
  have hS_mem : ∀ z, z ∈ S ↔ z ∈ Sharp := fun z => by simp [S]
  have hS_card : S.card ≤ 4 := hsharp_card_le S (fun z hz => (hS_mem z).mp hz)
  have hnonsharp : ∀ {a p q : ℝ} {b : Bool}, |p| ≤ η / 4 → |q| ≤ η / 4 →
      ∀ z ∈ frontier C, z ∉ S →
        ∃ u ∈ tiltedList a (2 * η) p q b, Illuminates C u z := by
    intro a p q b hp hq z hz hzn
    have hdz : 90 + 10 * η < d z := by
      by_contra! hle
      exact hzn ((hS_mem z).mpr ⟨hz, hle⟩)
    apply tilted_illuminates_of_large_light (t := 2 * η) (L := 90 + 10 * η)
      (by linarith) (by linarith) (by linarith)
      (by linarith [max_le hp hq]) (hlight z hz) hdz
  -- Case split on S.card ∈ {0, 1, 2, 3, 4}
  by_cases hc0 : S.card = 0
  · refine ⟨0, fun b => ⟨2 * η, 0, 0, by linarith, by rw [abs_zero]; linarith,
      by rw [abs_zero]; linarith, fun z hz => ?_⟩⟩
    have hzn : z ∉ S := by rw [Finset.card_eq_zero.mp hc0]; exact Finset.notMem_empty z
    exact hnonsharp (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) z hz hzn
  by_cases hc1 : S.card = 1
  · obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hc1
    have hz₁S : z₁ ∈ S := by rw [hz₁_eq]; simp
    let a := (β z₁ + 90 + (α z₁ + 270)) / 2
    refine ⟨a, fun b => ⟨2 * η, 0, 0, by linarith, by rw [abs_zero]; linarith,
      by rw [abs_zero]; linarith, fun z hz => ?_⟩⟩
    by_cases he : z = z₁
    · subst he
      refine ⟨unitVecDeg (a + 0), by simp [tiltedList], hlight z hz _ ⟨0, ?_, ?_⟩⟩
      · unfold a; push_cast; linarith [(hαβ z hz).2]
      · unfold a; push_cast; linarith [(hαβ z hz).2]
    · have hzn : z ∉ S := by rw [hz₁_eq]; simpa using he
      exact hnonsharp (by rw [abs_zero]; linarith) (by rw [abs_zero]; linarith) z hz hzn
  by_cases hc2 : S.card = 2
  · obtain ⟨z₁, z₂, hne12, hS2⟩ := Finset.card_eq_two.mp hc2
    have hz₁F : z₁ ∈ frontier C := ((hS_mem z₁).mp (by rw [hS2]; simp)).1
    have hz₂F : z₂ ∈ frontier C := ((hS_mem z₂).mp (by rw [hS2]; simp)).1
    obtain ⟨x₀, hx₀⟩ := hC.interior_nonempty
    have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne12.symm
    have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr hsub_ne
    have hunit_v : ‖‖z₂ - z₁‖⁻¹ • (z₂ - z₁)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
        inv_mul_cancel₀ hnorm_pos.ne']
    obtain ⟨a, _, ha⟩ := exists_angle_unitVecDeg hunit_v
    obtain ⟨p, hp, hill₁⟩ := perturb_ray_illuminates hC hz₁F (hC.frontier_subset hz₂F) hx₀
      hsub_ne ha.symm (by linarith : 0 < η / 4) (by linarith)
    have hsub_ne' : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne12
    have ha' : unitVecDeg (a + 180) = ‖z₁ - z₂‖⁻¹ • (z₁ - z₂) := by
      rw [angle_half_turn, ← ha, show z₁ - z₂ = -(z₂ - z₁) by abel, norm_neg, smul_neg]
    obtain ⟨q, hq, hill₂⟩ := perturb_ray_illuminates hC hz₂F (hC.frontier_subset hz₁F) hx₀
      hsub_ne' ha' (by linarith : 0 < η / 4) (by linarith)
    refine ⟨a, fun b => ⟨2 * η, p, q, by linarith, by linarith, by linarith, fun z hz => ?_⟩⟩
    by_cases h1 : z = z₁
    · subst h1; exact ⟨unitVecDeg (a + p), by simp [tiltedList], hill₁⟩
    by_cases h2 : z = z₂
    · subst h2; exact ⟨unitVecDeg (a + 180 + q), by simp [tiltedList], hill₂⟩
    have hzn : z ∉ S := by rw [hS2]; simp [h1, h2]
    exact hnonsharp hp hq z hz hzn
  by_cases hall_wide : ∀ z ∈ S, 90 - 60 * η ≤ d z
  · exact body_case_wide hη hη' S hS_card hlight hnonsharp hall_wide
  push Not at hall_wide
  obtain ⟨z₁, hz₁S, hd₁_lt⟩ := hall_wide
  have hc3 : S.card = 3 := by
    have hne4 : S.card ≠ 4 := by
      intro hc4
      have hsum := sum_disjoint_arcs_le_360 S α β
        (fun z hz => by
          have hzs := (hS_mem z).mp hz
          have hdz : d z ≤ 90 + 10 * η := hzs.2
          unfold d at hdz
          exact ⟨by linarith, (hαβ z hzs.1).2⟩)
        (fun z₁ hz₁ z₂ hz₂ hne k =>
          hdisj_front z₁ ((hS_mem z₁).mp hz₁).1 z₂ ((hS_mem z₂).mp hz₂).1 hne k)
      have hsum_er : (3 : ℝ) * (90 - 10 * η) ≤ ∑ z ∈ S.erase z₁, (β z - α z) := by
        have hce : (S.erase z₁).card = 3 := by rw [Finset.card_erase_of_mem hz₁S, hc4]
        calc (3 : ℝ) * (90 - 10 * η)
            = ∑ _z ∈ S.erase z₁, (90 - 10 * η) := by simp [hce]; ring
          _ ≤ ∑ z ∈ S.erase z₁, (β z - α z) := Finset.sum_le_sum fun z hz => by
              have hdz : d z ≤ 90 + 10 * η := ((hS_mem z).mp (Finset.mem_of_mem_erase hz)).2
              unfold d at hdz; linarith
      rw [← Finset.add_sum_erase S (fun z => β z - α z) hz₁S] at hsum
      unfold d at hd₁_lt
      linarith
    omega
  have her2 : (S.erase z₁).card = 2 := by rw [Finset.card_erase_of_mem hz₁S, hc3]
  obtain ⟨y₂, y₃, hne23, hy23⟩ := Finset.card_eq_two.mp her2
  have hS3 : S = {z₁, y₂, y₃} := by
    ext x
    constructor
    · intro hx
      by_cases h1 : x = z₁
      · simp [h1]
      · have hx' : x ∈ S.erase z₁ := Finset.mem_erase.mpr ⟨h1, hx⟩
        rw [hy23] at hx'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' ⊢
        tauto
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hz₁S
      · exact Finset.mem_of_mem_erase (by rw [hy23]; simp)
      · exact Finset.mem_of_mem_erase (by rw [hy23]; simp)
  have hne12' : z₁ ≠ y₂ := (Finset.ne_of_mem_erase (by rw [hy23]; simp)).symm
  have hne13' : z₁ ≠ y₃ := (Finset.ne_of_mem_erase (by rw [hy23]; simp)).symm
  let sh : Euc 2 → ℤ := fun z => -⌊(α z - α z₁) / 360⌋
  let α' : Euc 2 → ℝ := fun z => α z + 360 * (sh z : ℝ)
  let β' : Euc 2 → ℝ := fun z => β z + 360 * (sh z : ℝ)
  have hsh_prop : ∀ z ∈ S, α z₁ ≤ α' z ∧ α' z < α z₁ + 360 ∧ β' z - α' z = β z - α z ∧
      β' z ≤ α z₁ + 360 := by
    intro z hz
    have hfl := Int.floor_le ((α z - α z₁) / 360)
    have hlt := Int.lt_floor_add_one ((α z - α z₁) / 360)
    have h1 : α z₁ ≤ α' z := by unfold α' sh; push_cast; linarith
    have h2 : α' z < α z₁ + 360 := by unfold α' sh; push_cast; linarith
    have h3 : β' z - α' z = β z - α z := by unfold α' β'; ring
    have hdz : d z ≤ 90 + 10 * η := ((hS_mem z).mp hz).2
    have hpos_z : α' z < β' z := by unfold d at hdz; linarith
    have h4 : β' z ≤ α z₁ + 360 := by
      by_cases he : z = z₁
      · subst he
        have hsh0 : sh z = 0 := by simp [sh]
        have : β' z = β z := by simp [β', hsh0]
        rw [this]; linarith [(hαβ z ((hS_mem z).mp hz).1).2]
      · by_contra! hgt
        have hd := hdisj_front z₁ ((hS_mem z₁).mp hz₁S).1 z ((hS_mem z).mp hz).1 (Ne.symm he)
          (sh z - 1)
        have hd' : Disjoint (Ioo (α z₁ + 360) (β z₁ + 360)) (Ioo (α' z) (β' z)) := by
          rw [Set.disjoint_left]
          intro x hx₁ hx₂
          have hm1 : x - 360 ∈ Ioo (α z₁) (β z₁) :=
            ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
          have hm2 : x - 360 ∈ Ioo (α z + 360 * ((sh z - 1 : ℤ) : ℝ))
              (β z + 360 * ((sh z - 1 : ℤ) : ℝ)) := by
            unfold α' β' at hx₂; push_cast
            exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
          exact Set.disjoint_left.mp hd hm1 hm2
        have hpos1 : α z₁ < β z₁ := by unfold d at hd₁_lt; linarith
        rcases disjoint_Ioo_imp_sep (by linarith) hpos_z hd' with h | h <;> linarith
    exact ⟨h1, h2, h3, h4⟩
  have hsh_disj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → β' u ≤ α' v ∨ β' v ≤ α' u := by
    intro u hu v hv hne
    have hd := hdisj_front u ((hS_mem u).mp hu).1 v ((hS_mem v).mp hv).1 hne (sh v - sh u)
    have hd' : Disjoint (Ioo (α' u) (β' u)) (Ioo (α' v) (β' v)) := by
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hm1 : x - 360 * (sh u : ℝ) ∈ Ioo (α u) (β u) := by
        unfold α' β' at hx₁; exact ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
      have hm2 : x - 360 * (sh u : ℝ) ∈ Ioo (α v + 360 * ((sh v - sh u : ℤ) : ℝ))
          (β v + 360 * ((sh v - sh u : ℤ) : ℝ)) := by
        unfold α' β' at hx₂; push_cast; exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
      exact Set.disjoint_left.mp hd hm1 hm2
    have hpu : α' u < β' u := by
      have := ((hS_mem u).mp hu).2; unfold d at this; linarith [(hsh_prop u hu).2.2.1]
    have hpv : α' v < β' v := by
      have := ((hS_mem v).mp hv).2; unfold d at this; linarith [(hsh_prop v hv).2.2.1]
    exact disjoint_Ioo_imp_sep hpu hpv hd'
  have hsh1 : α' z₁ = α z₁ ∧ β' z₁ = β z₁ := by
    have : sh z₁ = 0 := by simp [sh]
    simp [α', β', this]
  have horder_ex : ∃ z₂ z₃ : Euc 2, S = {z₁, z₂, z₃} ∧
      α' z₁ < β' z₁ ∧ β' z₁ ≤ α' z₂ ∧ α' z₂ < β' z₂ ∧ β' z₂ ≤ α' z₃ ∧ α' z₃ < β' z₃ ∧
      β' z₃ ≤ α' z₁ + 360 := by
    have hy₂S : y₂ ∈ S := by rw [hS3]; simp
    have hy₃S : y₃ ∈ S := by rw [hS3]; simp
    have hp1 : α' z₁ < β' z₁ := by
      rw [hsh1.1, hsh1.2]; unfold d at hd₁_lt; linarith
    have hp2 : α' y₂ < β' y₂ := by
      have := ((hS_mem y₂).mp hy₂S).2; unfold d at this; linarith [(hsh_prop y₂ hy₂S).2.2.1]
    have hp3 : α' y₃ < β' y₃ := by
      have := ((hS_mem y₃).mp hy₃S).2; unfold d at this; linarith [(hsh_prop y₃ hy₃S).2.2.1]
    have h12 : β' z₁ ≤ α' y₂ := by
      rcases hsh_disj z₁ hz₁S y₂ hy₂S hne12' with h | h
      · exact h
      · exfalso; linarith [(hsh_prop y₂ hy₂S).1, hsh1.1]
    have h13 : β' z₁ ≤ α' y₃ := by
      rcases hsh_disj z₁ hz₁S y₃ hy₃S hne13' with h | h
      · exact h
      · exfalso; linarith [(hsh_prop y₃ hy₃S).1, hsh1.1]
    rcases hsh_disj y₂ hy₂S y₃ hy₃S hne23 with h23 | h32
    · exact ⟨y₂, y₃, hS3, hp1, h12, hp2, h23, hp3,
        by rw [hsh1.1]; exact (hsh_prop y₃ hy₃S).2.2.2⟩
    · refine ⟨y₃, y₂, ?_, hp1, h13, hp3, h32, hp2,
        by rw [hsh1.1]; exact (hsh_prop y₂ hy₂S).2.2.2⟩
      rw [hS3]; ext x; simp; tauto
  obtain ⟨z₂, z₃, hS3', h1lt, h12, h2lt, h23, h3lt, h31⟩ := horder_ex
  have hz₁F : z₁ ∈ frontier C := ((hS_mem z₁).mp hz₁S).1
  have hz₂S : z₂ ∈ S := by rw [hS3']; simp
  have hz₃S : z₃ ∈ S := by rw [hS3']; simp
  have hz₂F : z₂ ∈ frontier C := ((hS_mem z₂).mp hz₂S).1
  have hz₃F : z₃ ∈ frontier C := ((hS_mem z₃).mp hz₃S).1
  have hlight' : ∀ z ∈ S, ∀ φ : ℝ,
      β' z + 90 < φ → φ < α' z + 270 → Illuminates C (unitVecDeg φ) z := by
    intro z hz φ h1 h2
    refine hlight z ((hS_mem z).mp hz).1 φ ⟨-sh z, ?_, ?_⟩
    · unfold β' at h1; push_cast; linarith
    · unfold α' at h2; push_cast; linarith
  have hnonsharp_width : ∀ z ∈ frontier C, z ∉ S →
      β z - α z ≤ (α' z₂ - β' z₁) + (α' z₃ - β' z₂) + (α' z₁ + 360 - β' z₃) := by
    intro z hz hzn
    rcases eq_or_lt_of_le (hαβ z hz).1 with heq | hpos_z
    · linarith
    have hnz1 : z ≠ z₁ := fun h => hzn (h ▸ hz₁S)
    have hnz2 : z ≠ z₂ := fun h => hzn (h ▸ hz₂S)
    have hnz3 : z ≠ z₃ := fun h => hzn (h ▸ hz₃S)
    let k : ℤ := -⌊(α z - α' z₁) / 360⌋
    let az := α z + 360 * (k : ℝ)
    let bz := β z + 360 * (k : ℝ)
    have hfl := Int.floor_le ((α z - α' z₁) / 360)
    have hlt := Int.lt_floor_add_one ((α z - α' z₁) / 360)
    have haz_lo : α' z₁ ≤ az := by unfold az k; push_cast; linarith
    have haz_hi : az < α' z₁ + 360 := by unfold az k; push_cast; linarith
    have habz : az < bz := by unfold az bz; linarith
    have hsep : ∀ w ∈ S, z ≠ w → bz ≤ α' w ∨ β' w ≤ az := by
      intro w hw hzw
      have hd := hdisj_front z hz w ((hS_mem w).mp hw).1 hzw (sh w - k)
      have hd' : Disjoint (Ioo az bz) (Ioo (α' w) (β' w)) := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hm1 : x - 360 * (k : ℝ) ∈ Ioo (α z) (β z) := by
          unfold az bz at hx₁; exact ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
        have hm2 : x - 360 * (k : ℝ) ∈ Ioo (α w + 360 * ((sh w - k : ℤ) : ℝ))
            (β w + 360 * ((sh w - k : ℤ) : ℝ)) := by
          unfold α' β' at hx₂; push_cast; exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
        exact Set.disjoint_left.mp hd hm1 hm2
      have hpw : α' w < β' w := by
        have := ((hS_mem w).mp hw).2; unfold d at this; linarith [(hsh_prop w hw).2.2.1]
      exact disjoint_Ioo_imp_sep habz hpw hd'
    have hbz_le : bz ≤ α' z₁ + 360 := by
      by_contra! hgt
      have hd := hdisj_front z₁ hz₁F z hz hnz1.symm (k - 1)
      have hd' : Disjoint (Ioo (α' z₁ + 360) (β' z₁ + 360)) (Ioo az bz) := by
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hm1 : x - 360 ∈ Ioo (α z₁) (β z₁) :=
          ⟨by rw [← hsh1.1]; linarith [hx₁.1], by rw [← hsh1.2]; linarith [hx₁.2]⟩
        have hm2 : x - 360 ∈ Ioo (α z + 360 * ((k - 1 : ℤ) : ℝ))
            (β z + 360 * ((k - 1 : ℤ) : ℝ)) := by
          unfold az bz at hx₂; push_cast
          exact ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
        exact Set.disjoint_left.mp hd hm1 hm2
      rcases disjoint_Ioo_imp_sep (by linarith) habz hd' with h | h <;> linarith
    have hge1 : β' z₁ ≤ az := by
      rcases hsep z₁ hz₁S hnz1 with h | h
      · exfalso; linarith
      · exact h
    have hw_eq : β z - α z = bz - az := by unfold az bz; ring
    rw [hw_eq]
    rcases hsep z₂ hz₂S hnz2 with hle2 | hge2
    · linarith
    · rcases hsep z₃ hz₃S hnz3 with hle3 | hge3
      · linarith
      · linarith
  refine body_case_three_narrow hη hη' S z₁ z₂ z₃ hS3' hlight hlight' hnonsharp hnonsharp_width
    ?_ ?_ ?_ ?_ ?_ ?_ h12 h23 h31
  · linarith [(hsh_prop z₁ hz₁S).2.2.1, (hαβ z₁ hz₁F).2]
  · linarith [(hsh_prop z₂ hz₂S).2.2.1, (hαβ z₂ hz₂F).2]
  · linarith [(hsh_prop z₃ hz₃S).2.2.1, (hαβ z₃ hz₃F).2]
  · unfold d at hd₁_lt; linarith [(hsh_prop z₁ hz₁S).2.2.1]
  · have := ((hS_mem z₂).mp hz₂S).2; unfold d at this; linarith [(hsh_prop z₂ hz₂S).2.2.1]
  · have := ((hS_mem z₃).mp hz₃S).2; unfold d at this; linarith [(hsh_prop z₃ hz₃S).2.2.1]

private lemma body_local_lists {C : Set (Euc 2)} (hC : IsConvexBody C)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 20) :
    ∃ a : ℝ, ∃ L : Bool → Finset (Euc 2),
      (∀ b, (L b).card = 4 ∧ IsFourUnitIllum C (L b)) ∧
      ∀ b, Localized (L b) η a (100 * η) 0 b := by
  obtain ⟨a, ha⟩ := body_tilted_illumination hC hη hη'
  choose t p q ht hp hq hill using ha
  refine ⟨a, fun b => tiltedList a (t b) (p b) (q b) b, ?_, ?_⟩
  · intro b
    exact tilted_four b hη hη' (ht b) (hp b) (hq b) (hill b)
  · intro b
    exact tilted_localized b hη (ht b) (hp b) (hq b)

private lemma body_lists_bipartite {V : Type} [Fintype V]
    {G : SimpleGraph V} (hb : IsBipartite G)
    (C : V → Set (Euc 2)) (hC : ∀ u, IsConvexBody (C u)) :
    ∃ L : V → Finset (Euc 2), (∀ u, (L u).card = 4 ∧ IsFourUnitIllum (C u) (L u)) ∧
      ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤
        90 - 1 / (10 * (longestCycleParam G : ℝ)) := by
  let η := 1 / (10 * (longestCycleParam G : ℝ))
  obtain ⟨hη, hη', heq⟩ := body_gain_bounds G
  have hex := fun u => body_local_lists (hC u) hη hη'
  choose a L hL hm using hex
  have hbudget : (longestCycleParam G : ℝ) * (2 * (100 * η) + 0) - 0 ≤ 90 := by
    unfold η
    linarith
  obtain ⟨b, hsign⟩ := signed_assignment hb a
    (show 0 ≤ 2 * (100 * η) + 0 by unfold η; linarith)
    (le_refl 0) hbudget
  refine ⟨fun u => L u (b u), fun u => hL u (b u), ?_⟩
  exact localized_disjoint (L := fun u => L u (b u))
    (le_refl 0) hsign (fun u => hm u (b u))

private lemma body_bipartite_upper {V : Type} [Fintype V]
    {G : SimpleGraph V} (he : HasEdge G) (hb : IsBipartite G) :
    bodyGap G ≤ 90 - 1 / (10 * (longestCycleParam G : ℝ)) := by
  refine body_upper_of_lists he (by linarith [(body_gain_bounds G).2.1]) fun C hC => ?_
  obtain ⟨L, hL, hgap⟩ := body_lists_bipartite hb C hC
  exact ⟨L, fun u => (hL u).2, hgap⟩

end BodyLists

section FiberLists

variable {n : ℕ} {π : Euc (n + 2) →ₗ[ℝ] Euc n}
    {K : Set (Euc (n + 2))} {p : Euc n}

private lemma kernel_isometry (hπ : Function.Surjective π) :
    Nonempty (Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) := by
  have h := π.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hπ, finrank_top,
    finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  have hd : Module.finrank ℝ (LinearMap.ker π) = 2 := by omega
  let b : OrthonormalBasis (Fin 2) ℝ (LinearMap.ker π) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker π)).reindex (finCongr hd)
  exact ⟨b.repr.symm⟩

private lemma full_in_coordinates
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (h : HasFullFiber π K p) :
    ∃ z₀ ∈ fiber π K p, IsConvexBody (ι ⁻¹' fiberInKer π K z₀) := by
  obtain ⟨z₀, hz₀, hC⟩ := h
  refine ⟨z₀, hz₀, ?_⟩
  let e := ι.symm.toLinearEquiv.toAffineEquiv
  have he : e '' fiberInKer π K z₀ = ι ⁻¹' fiberInKer π K z₀ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ι (ι.symm y) ∈ fiberInKer π K z₀
      simpa using hy
    · intro hx
      exact ⟨ι x, hx, ι.symm_apply_apply x⟩
  rw [← he]
  exact hC.affine_image e

private lemma relative_of_coordinate_interior
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {z₀ : Euc (n + 2)} (hz₀ : z₀ ∈ fiber π K p)
    {x : Euc 2} (hx : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)) :
    z₀ + (ι x : Euc (n + 2)) ∈ intrinsicInterior ℝ (fiber π K p) := by
  let F := fiber π K p
  let A : AffineSubspace ℝ (Euc (n + 2)) :=
    { carrier := {y | π y = p}
      smul_vsub_vadd_mem' := by
        intro c y₁ y₂ y₃ h₁ h₂ h₃
        change π y₁ = p at h₁
        change π y₂ = p at h₂
        change π y₃ = p at h₃
        change π (c • (y₁ - y₂) + y₃) = p
        simp [h₁, h₂, h₃] }
  have hA : affineSpan ℝ F ≤ A := by
    apply affineSpan_le.mpr
    intro y hy
    exact hy.2
  have hz : π z₀ = p := hz₀.2
  have hker : ∀ y : affineSpan ℝ F, (y : Euc (n + 2)) - z₀ ∈ LinearMap.ker π := by
    intro y
    have hy : π (y : Euc (n + 2)) = p := hA y.2
    rw [LinearMap.mem_ker, map_sub, hy, hz, sub_self]
  let φ : affineSpan ℝ F → Euc 2 :=
    fun y => ι.symm ⟨(y : Euc (n + 2)) - z₀, hker y⟩
  have hφ : Continuous φ := by
    unfold φ
    exact ι.symm.continuous.comp
      ((continuous_subtype_val.sub continuous_const).subtype_mk hker)
  let w := z₀ + (ι x : Euc (n + 2))
  have hw : w ∈ F := by
    have hx' : x ∈ ι ⁻¹' fiberInKer π K z₀ := interior_subset hx
    refine ⟨hx', ?_⟩
    change π (z₀ + (ι x : Euc (n + 2))) = p
    rw [map_add, hz, show π (ι x : Euc (n + 2)) = 0 from (ι x).2, add_zero]
  let w' : affineSpan ℝ F := ⟨w, subset_affineSpan ℝ F hw⟩
  have hφw : φ w' = x := by
    have he : (⟨(w' : Euc (n + 2)) - z₀, hker w'⟩ : LinearMap.ker π) = ι x := by
      apply Subtype.ext
      change z₀ + (ι x : Euc (n + 2)) - z₀ = _
      abel
    unfold φ
    rw [he, LinearIsometryEquiv.symm_apply_apply]
  let U := φ ⁻¹' interior (ι ⁻¹' fiberInKer π K z₀)
  have hU : IsOpen U := isOpen_interior.preimage hφ
  have hsub : U ⊆ (Subtype.val ⁻¹' F : Set (affineSpan ℝ F)) := by
    intro y hy
    have hy' : φ y ∈ ι ⁻¹' fiberInKer π K z₀ :=
      interior_subset (show φ y ∈ interior (ι ⁻¹' fiberInKer π K z₀) from hy)
    change ι (φ y) ∈ fiberInKer π K z₀ at hy'
    have he : ι (φ y) = ⟨(y : Euc (n + 2)) - z₀, hker y⟩ :=
      ι.apply_symm_apply _
    rw [he] at hy'
    change z₀ + ((y : Euc (n + 2)) - z₀) ∈ K at hy'
    have hyK : (y : Euc (n + 2)) ∈ K := by
      rwa [show z₀ + ((y : Euc (n + 2)) - z₀) = (y : Euc (n + 2)) by abel] at hy'
    exact ⟨hyK, hA y.2⟩
  have hwU : w' ∈ U := by
    change φ w' ∈ interior (ι ⁻¹' fiberInKer π K z₀)
    rwa [hφw]
  exact ⟨w', interior_maximal hsub hU hwU, rfl⟩

private lemma four_to_relative
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {z₀ : Euc (n + 2)} (hz₀ : z₀ ∈ fiber π K p)
    (hC : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {L : Finset (Euc 2)}
    (hcard : L.card = 4)
    (hL : IsFourUnitIllum (ι ⁻¹' fiberInKer π K z₀) L) :
    HasRelUnitIllum π ι K p L := by
  refine ⟨by simpa using hcard, hL.2.1, ?_⟩
  intro z hz
  have hzker : z - z₀ ∈ LinearMap.ker π := by
    have hp : π z = p := hz.2
    have hp₀ : π z₀ = p := hz₀.2
    rw [LinearMap.mem_ker, map_sub, hp, hp₀, sub_self]
  let x := ι.symm ⟨z - z₀, hzker⟩
  have hx : z₀ + (ι x : Euc (n + 2)) = z := by
    unfold x
    rw [LinearIsometryEquiv.apply_symm_apply]
    change z₀ + (z - z₀) = z
    abel
  have hxC : x ∈ ι ⁻¹' fiberInKer π K z₀ := by
    change z₀ + (ι x : Euc (n + 2)) ∈ K
    rw [hx]
    exact hz.1
  have hall := illuminates_of_illuminates_extremePoints hC
    (U := L) (fun y hy => hL.2.2 y (hC.extremePoints_subset_frontier hy))
  obtain ⟨d, hd, hd0, s, hs, hsd⟩ := hall x hxC
  refine ⟨d, hd, ?_, s, hs, ?_⟩
  · intro he
    apply hd0
    apply ι.injective
    rw [map_zero]
    exact Subtype.ext he
  · have h := relative_of_coordinate_interior ι hz₀ hsd
    rw [map_add, map_smul] at h
    change z₀ + ((ι x : Euc (n + 2)) + s • (ι d : Euc (n + 2))) ∈
      intrinsicInterior ℝ (fiber π K p) at h
    rwa [← add_assoc, hx] at h

private lemma independent_precomp {f : Forms} (hf : LinearIndependent ℝ f)
    (e : Euc 2 ≃ₗᵢ[ℝ] Euc 2) :
    LinearIndependent ℝ (fun i => (f i).comp e.toLinearEquiv.toLinearMap) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  apply hf c
  apply LinearMap.ext
  intro y
  have h := DFunLike.congr_fun hc (e.symm y)
  simpa [LinearMap.sum_apply] using h

private lemma orthant_in_common_coordinates
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    (h : HasFiberOrthantTransversal π K p) :
    ∃ f : Forms, LinearIndependent ℝ f ∧
      ∀ T : Rays, IsOrthantTransversal f T →
        HasRelUnitIllum π ι K p (transversalSet T) := by
  obtain ⟨j, f, z₀, hz₀, hC⟩ := h
  let e := ι.trans j.symm
  let g : Forms := fun i => (f i).comp e.toLinearEquiv.toLinearMap
  refine ⟨g, independent_precomp hC.1 e, ?_⟩
  intro T hT
  let T' : Rays := fun σ => e (T σ)
  have hT' : IsOrthantTransversal f T' := by
    intro σ
    refine ⟨?_, ?_⟩
    · simpa [T'] using (hT σ).1
    · exact (hT σ).2
  have hrel := four_to_relative j hz₀ hC.2.1 (trans_card hT') (trans_four hC hT')
  refine ⟨by simpa using trans_card hT, trans_unit hT, ?_⟩
  intro z hz
  obtain ⟨d, hd, hdz⟩ := hrel.2.2 z hz
  obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd
  refine ⟨T σ, Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, rfl⟩, ?_⟩
  have he : j (T' σ) = ι (T σ) := by simp [T', e]
  rwa [he] at hdz

private lemma projection_lists
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    (hB_poly : IsPolytope (π '' K))
    (hb : IsBipartite (polytopeGraph (π '' K)))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (α : ℝ)
    (hbound :
      α < 90 + 1 / (10 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ)) ∨
      ((∀ p ∈ vertSet (π '' K), HasFiberOrthantTransversal π K p) ∧
        α < 90 + 90 / (3 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ) - 1))) :
    ∃ g : ℝ, 0 ≤ g ∧ g < 180 ∧ g + α < 180 ∧
      ∃ L : vertSet (π '' K) → Finset (Euc 2),
        (∀ p, HasRelUnitIllum π ι K p.1 (L p)) ∧
        ∀ p q, (polytopeGraph (π '' K)).Adj p q →
          circularGapDeg (L p ∪ L q) ≤ g := by
  let G := polytopeGraph (π '' K)
  haveI : Fintype (vertSet (π '' K)) := hB_poly.extremePoints_finite.fintype
  rcases hbound with h | ⟨horth, h⟩
  · let η := 1 / (10 * (longestCycleParam G : ℝ))
    have hη : 0 < η ∧ η ≤ 1 / 20 :=
      ⟨(body_gain_bounds G).1, (body_gain_bounds G).2.1⟩
    change α < 90 + η at h
    have hex : ∀ p : vertSet (π '' K), ∃ z₀ ∈ fiber π K p.1,
        IsConvexBody (ι ⁻¹' fiberInKer π K z₀) :=
      fun p => full_in_coordinates ι (hfull p.1 p.2)
    choose z hz hC using hex
    let C : vertSet (π '' K) → Set (Euc 2) :=
      fun p => ι ⁻¹' fiberInKer π K (z p)
    obtain ⟨L, hL, hgap⟩ := body_lists_bipartite hb C hC
    refine ⟨90 - η, by linarith [hη.2], by linarith [hη.1],
      by linarith, L, ?_, hgap⟩
    intro p
    exact four_to_relative ι (hz p) (hC p) (hL p).1 (hL p).2
  · let δ := 90 / (3 * (longestCycleParam G : ℝ) - 1)
    have hδ : 0 < δ ∧ δ ≤ 18 :=
      ⟨(orth_gain_bounds G).1, (orth_gain_bounds G).2.1⟩
    change α < 90 + δ at h
    have hex := fun p : vertSet (π '' K) =>
      orthant_in_common_coordinates ι (horth p.1 p.2)
    choose f hf hrel using hex
    obtain ⟨T, hT, hgap⟩ := orthant_lists_bipartite hb f hf
    refine ⟨90 - δ, by linarith [hδ.2], by linarith [hδ.1],
      by linarith, fun p => transversalSet (T p), ?_, hgap⟩
    intro p
    exact hrel p (T p) (hT p).1

end FiberLists

section Projection

private lemma degree_margin {g α : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ α)
    (hs : g + α < 180) :
    0 ≤ degToRad (α / 2) ∧ degToRad (α / 2) < Real.pi / 2 ∧
    Real.sin (degToRad (α / 2)) < Real.cos (degToRad (g / 2)) ∧
    0 < Real.cos (Real.arccos (Real.cos (degToRad (g / 2))) + degToRad (α / 2)) := by
  have hp := Real.pi_pos
  have ha0 : 0 ≤ degToRad (α / 2) := by
    unfold degToRad
    positivity
  have hg0 : 0 ≤ degToRad (g / 2) := by
    unfold degToRad
    positivity
  have hsum : degToRad (g / 2) + degToRad (α / 2) < Real.pi / 2 := by
    unfold degToRad
    nlinarith
  have ha' : degToRad (α / 2) < Real.pi / 2 := by linarith
  have hg' : degToRad (g / 2) ≤ Real.pi := by linarith
  refine ⟨ha0, ha', ?_, ?_⟩
  · rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hg0 (by linarith) (by linarith)
  · rw [Real.arccos_cos hg0 hg']
    exact circ_cos_pos (by linarith) hsum

private lemma projection_using_lists {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    {α g : ℝ} (hα0 : 0 ≤ α) (hg0 : 0 ≤ g) (hg180 : g < 180)
    (hs : g + α < 180)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (L : vertSet (π '' K) → Finset (Euc 2))
    (hL : ∀ p, HasRelUnitIllum π ι K p.1 (L p))
    (hgap : ∀ p q, (polytopeGraph (π '' K)).Adj p q →
      circularGapDeg (L p ∪ L q) ≤ g) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨hβ0, hβlt, hγ, hc⟩ := degree_margin hg0 hα0 hs
  let pM : Fin 0 → Euc n := Fin.elim0
  let qM : Fin 0 → Euc n := Fin.elim0
  let LM : Fin 0 → Finset (Euc 2) := Fin.elim0
  have hm : IsCompatibleMatching (π '' K) pM qM := by
    constructor
    · intro i
      exact Fin.elim0 i
    · rintro (i | i) <;> exact Fin.elim0 i
  let U := unmatchedVerts (π '' K) pM qM
  have hU : U = vertSet (π '' K) := by
    ext x
    simp [U, unmatchedVerts, Set.mem_range]
  let Lu : Euc n → Finset (Euc 2) :=
    fun x => if hx : x ∈ vertSet (π '' K) then L ⟨x, hx⟩ else ∅
  let Wu : Euc n → Finset (Euc (n + 2)) := fun _ => ∅
  have hLu : ∀ p : vertSet (π '' K), Lu p.1 = L p := by
    intro p
    simp [Lu, p.2]
  have hLu' : ∀ x ∈ U, HasRelUnitIllum π ι K x (Lu x) := by
    intro x hx
    have hx' : x ∈ vertSet (π '' K) := hU ▸ hx
    rw [show Lu x = L ⟨x, hx'⟩ from hLu ⟨x, hx'⟩]
    exact hL _
  have hunit : ∀ x ∈ U, ∀ d ∈ Lu x, ‖d‖ = 1 :=
    fun x hx => (hLu' x hx).2.1
  have hrel : ∀ x ∈ U, ∀ z ∈ fiber π K x,
      (∃ w ∈ Wu x, Illuminates K w z) ∨
      (∃ d ∈ Lu x, RelIlluminates (fiber π K x) (ι d) z) :=
    fun x hx z hz => Or.inr ((hLu' x hx).2.2 z hz)
  have hLMunit : ∀ i, ∀ d ∈ LM i, ‖d‖ = 1 := fun i => Fin.elim0 i
  have hLMrel : ∀ i,
      (∀ z ∈ fiber π K (pM i), ∃ d ∈ LM i, RelIlluminates (fiber π K (pM i)) (ι d) z) ∧
      (∀ z ∈ fiber π K (qM i), ∃ d ∈ LM i, RelIlluminates (fiber π K (qM i)) (ι d) z) :=
    fun i => Fin.elim0 i
  let c := Real.cos (Real.arccos (Real.cos (degToRad (g / 2))) + degToRad (α / 2))
  have hmargin : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      ∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        p.1 ∈ minExposedFace (π '' K) (π z) →
        q.1 ∈ minExposedFace (π '' K) (π z) →
        ∃ v ∈ ({p.1, q.1} : Set (Euc n)),
          (∃ i : Fin 0, (v = pM i ∨ v = qM i) ∧
            ∃ d ∈ LM i, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) ∨
          (v ∈ U ∧ ∃ d ∈ Lu v, ∀ u ∈ restrictedNormals π K z,
            inner ℝ u (ι d) ≤ -c) := by
    intro z hz hz' p q hpq _ _
    have hne : (L p ∪ L q).Nonempty := by
      have hp : (L p).Nonempty := Finset.card_pos.mp (by
        rw [(hL p).1]
        norm_num)
      obtain ⟨d, hd⟩ := hp
      exact ⟨d, Finset.mem_union.mpr (Or.inl hd)⟩
    have hunit' : ∀ d ∈ L p ∪ L q, ‖d‖ = 1 := by
      intro d hd
      rcases Finset.mem_union.mp hd with h | h
      · exact (hL p).2.1 d h
      · exact (hL q).2.1 d h
    have hr := cos_half_gap_le_centeredInradius hne hg0 hg180 (hgap p q hpq)
    obtain ⟨d, hd, hmarg⟩ := cap_margin_test π ι hβ0 hβlt
      (harc z hz hz') hne hunit' hγ hr
    rcases Finset.mem_union.mp hd with hd | hd
    · refine ⟨p.1, by simp, Or.inr ⟨?_, d, ?_, hmarg⟩⟩
      · rw [hU]
        exact p.2
      · rwa [hLu]
    · refine ⟨q.1, by simp, Or.inr ⟨?_, d, ?_, hmarg⟩⟩
      · rw [hU]
        exact q.2
      · rwa [hLu]
  have hglobal := inward_tilt_global_matching hn (by norm_num : 1 ≤ 2)
    π hπ ι hK hB_body hB_poly hfull pM qM hm LM hLMunit hLMrel
    Lu Wu hunit hrel hc hmargin
  let hfin : U.Finite := hB_poly.extremePoints_finite.subset
    (Set.sdiff_subset : U ⊆ vertSet (π '' K))
  let S := hfin.toFinset
  have hS : (S : Set (Euc n)) = vertSet (π '' K) := by
    simpa [S] using hU
  have hcard : S.card = (vertSet (π '' K)).ncard := by
    rw [← hS]
    simp
  have hsum : (∑ p ∈ S, ((Lu p).card + (Wu p).card)) =
      4 * (vertSet (π '' K)).ncard := by
    calc
      _ = ∑ _p ∈ S, (4 : ℕ) := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ∈ U := by simpa [S] using hx
        simp [Wu, (hLu' x hx').1]
      _ = _ := by simp [hcard, Nat.mul_comm]
  change illuminationNumber K ≤ (∑ i : Fin 0, (LM i).card) +
    ∑ p ∈ S, ((Lu p).card + (Wu p).card) at hglobal
  simpa [hsum] using hglobal

private lemma projection_conclusion {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hB_bip : IsBipartite (polytopeGraph (π '' K)))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (α : ℝ) (hα0 : 0 ≤ α)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hbound :
      α < 90 + 1 / (10 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ)) ∨
      ((∀ p ∈ vertSet (π '' K), HasFiberOrthantTransversal π K p) ∧
        α < 90 + 90 / (3 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ) - 1))) :
    illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
    ((vertSet (π '' K)).ncard ≤ 2 ^ n → illuminationNumber K ≤ 2 ^ (n + 2)) ∧
    ((vertSet (π '' K)).ncard < 2 ^ n → illuminationNumber K < 2 ^ (n + 2)) := by
  obtain ⟨ι⟩ := kernel_isometry hπ
  obtain ⟨g, hg0, hg180, hs, L, hL, hgap⟩ :=
    projection_lists ι hB_poly hB_bip hfull α hbound
  have h := projection_using_lists hn π hπ ι hK hB_body hB_poly hfull
    hα0 hg0 hg180 hs harc L hL hgap
  have he : (2 : ℕ) ^ (n + 2) = 4 * 2 ^ n := by
    rw [pow_add]
    ring
  refine ⟨h, ?_, ?_⟩
  · intro hv
    rw [he]
    exact h.trans (Nat.mul_le_mul_left 4 hv)
  · intro hv
    rw [he]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left hv (by norm_num))

end Projection

/-- **Theorem 3.1 (`thm:circumference`):** Exact circumference law on bipartite graphs. -/
theorem thm_circumference_proof :
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
      (¬ IsBipartite G → orthantGap G = 90 ∧ orthantGapAntipodal G = 90) ∧
      (IsBipartite G →
        orthantGap G ≤ 90 - 90 / (3 * (longestCycleParam G : ℝ) - 1) ∧
        orthantGapAntipodal G ≤ 90 - 90 / (3 * (longestCycleParam G : ℝ) - 1))) ∧
    (∀ ℓ : ℕ, Even ℓ → 2 ≤ ℓ →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
        HasEdge G ∧ IsBipartite G ∧ longestCycleParam G = ℓ ∧
        orthantGap G = 90 - 90 / (3 * (ℓ : ℝ) - 1) ∧
        orthantGapAntipodal G = 90 - 90 / (3 * (ℓ : ℝ) - 1)) ∧
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
      orthantGap G ≤ bodyGap G ∧
      (IsBipartite G → bodyGap G ≤ 90 - 1 / (10 * (longestCycleParam G : ℝ)))) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (hB_bip : IsBipartite (polytopeGraph (π '' K)))
      (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
      (α : ℝ) (hα0 : 0 ≤ α)
      (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        HasRestrictedNormalArcBound π K z α)
      (hbound :
        α < 90 + 1 / (10 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ)) ∨
        ((∀ p ∈ vertSet (π '' K), HasFiberOrthantTransversal π K p) ∧
          α < 90 + 90 / (3 * (longestCycleParam (polytopeGraph (π '' K)) : ℝ) - 1))),
      illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
      ((vertSet (π '' K)).ncard ≤ 2 ^ n → illuminationNumber K ≤ 2 ^ (n + 2)) ∧
      ((vertSet (π '' K)).ncard < 2 ^ n → illuminationNumber K < 2 ^ (n + 2))) := by
  refine ⟨?_, sharp_family, ?_, ?_⟩
  · intro V _ G he
    exact ⟨nonbipartite_equalities he, bipartite_upper he⟩
  · intro V _ G he
    exact ⟨orthant_le_body he, body_bipartite_upper he⟩
  · intro n hn π hπ K hK hB_body hB_poly hB_bip hfull α hα0 harc hbound
    exact projection_conclusion hn π hπ K hK hB_body hB_poly hB_bip hfull
      α hα0 harc hbound

end HadwigerChromatic.Planar
