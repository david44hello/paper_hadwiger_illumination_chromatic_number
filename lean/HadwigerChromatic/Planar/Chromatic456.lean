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
public import HadwigerChromatic.Planar.Sixty
public import Mathlib.Tactic

/-!
# Theorem 3.5(c)–(e): Chromatic Phase Transitions for `q = 4, 5, 6` Colors

Proves parts (c), (d), and (e) of Theorem 3.5 (`thm:chromatic`, Section 9 of the paper, version 1).
-/

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.Planar

private lemma angle_period (x : ℝ) (k : ℤ) :
    unitVecDeg (x + 360 * (k : ℝ)) = unitVecDeg x := by
  have h : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul, mul_comm] using h.zsmul k x

private lemma angle_ne_short {x y : ℝ} (hxy : x < y) (hy : y ≤ x + 180) :
    unitVecDeg x ≠ unitVecDeg y := by
  intro he
  have hpos : 0 < degToRad (y - x) := by
    unfold degToRad
    exact mul_pos (sub_pos.mpr hxy) (by positivity)
  have hle : degToRad (y - x) ≤ Real.pi := by
    rw [← degToRad_180]
    unfold degToRad
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hle hpos
  have heq : Real.cos (degToRad (y - x)) = 1 := by
    calc
      _ = inner ℝ (unitVecDeg y) (unitVecDeg x) := (unitVecDeg_inner y x).symm
      _ = inner ℝ (unitVecDeg x) (unitVecDeg x) := by rw [he]
      _ = 1 := by rw [unitVecDeg_inner, sub_self]; simp [degToRad]
  rw [Real.cos_zero, heq] at hlt
  exact lt_irrefl _ hlt

private lemma angle_ne_turn {x y : ℝ} (hxy : x < y) (hy : y < x + 360) :
    unitVecDeg x ≠ unitVecDeg y := by
  by_cases h : y ≤ x + 180
  · exact angle_ne_short hxy h
  · intro he
    apply angle_ne_short hy (show x + 360 ≤ y + 180 by linarith)
    rw [unitVecDeg_periodic, he]

private lemma angle_eq_of_close {x y : ℝ}
    (h₁ : x < y + 360) (h₂ : y < x + 360)
    (he : unitVecDeg x = unitVecDeg y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact (angle_ne_turn h h₂ he).elim
  · exact h
  · exact (angle_ne_turn h h₁ he.symm).elim

private lemma arc_mono {a b g h : ℝ} (hab : a ≤ b) (hend : b + h ≤ a + g) :
    openArcDeg b h ⊆ openArcDeg a g := by
  rintro v ⟨x, ⟨hx, hy⟩, rfl⟩
  exact ⟨x, ⟨hab.trans_lt hx, hy.trans_le hend⟩, rfl⟩

private lemma arc_shift (a g : ℝ) :
    openArcDeg a g ⊆ openArcDeg (a + 360) g := by
  rintro v ⟨x, ⟨hx, hy⟩, rfl⟩
  exact ⟨x + 360, ⟨by linarith, by linarith⟩, (unitVecDeg_periodic x).symm⟩

private lemma gap_set_nonempty (L : Finset (Euc 2)) :
    {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧
      ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)}.Nonempty := by
  refine ⟨0, le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
  rintro v _ ⟨x, ⟨hx, hy⟩, _⟩
  linarith

private lemma gap_nonneg (L : Finset (Euc 2)) : 0 ≤ circularGapDeg L := by
  unfold circularGapDeg
  apply le_csSup (show BddAbove {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧
    ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)} from
      ⟨360, fun _ h => h.2.1⟩)
  refine ⟨le_rfl, by norm_num, 0, Set.disjoint_left.mpr ?_⟩
  rintro v _ ⟨x, ⟨hx, hy⟩, _⟩
  linarith

private lemma gap_le_turn (L : Finset (Euc 2)) : circularGapDeg L ≤ 360 := by
  exact csSup_le (gap_set_nonempty L) (fun _ h => h.2.1)

private lemma missed_le_gap {L : Finset (Euc 2)} {a g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 360)
    (h : Disjoint (L : Set (Euc 2)) (openArcDeg a g)) :
    g ≤ circularGapDeg L := by
  unfold circularGapDeg
  exact le_csSup ⟨360, fun _ h' => h'.2.1⟩ ⟨hg, hg', a, h⟩

private lemma gap_le_of_hit {L : Finset (Euc 2)} {b : ℝ}
    (hhit : ∀ a g : ℝ, b < g → g ≤ 360 →
      ∃ v ∈ L, v ∈ openArcDeg a g) :
    circularGapDeg L ≤ b := by
  apply csSup_le (gap_set_nonempty L)
  rintro g ⟨_, hg, a, ha⟩
  by_contra! h
  obtain ⟨v, hv, hv'⟩ := hhit a g h hg
  exact Set.disjoint_left.mp ha hv hv'

private lemma edge_le_max {V : Type} {G : SimpleGraph V}
    (L : V → Finset (Euc 2)) {u v : V} (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  have hbdd : BddAbove {g : ℝ | ∃ x y : V, G.Adj x y ∧ g = circularGapDeg (L x ∪ L y)} := by
    refine ⟨360, ?_⟩
    rintro _ ⟨x, y, _, rfl⟩
    exact gap_le_turn _
  exact le_csSup hbdd ⟨u, v, huv, rfl⟩

private lemma max_nonneg {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (L : V → Finset (Euc 2)) :
    0 ≤ maxEdgeGap G L := by
  obtain ⟨u, v, huv⟩ := he
  exact (gap_nonneg _).trans (edge_le_max L huv)

private lemma max_le_of_edges {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (L : V → Finset (Euc 2)) {b : ℝ}
    (h : ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ b) :
    maxEdgeGap G L ≤ b := by
  obtain ⟨u, v, huv⟩ := he
  unfold maxEdgeGap
  have hne : {g : ℝ | ∃ x y : V, G.Adj x y ∧ g = circularGapDeg (L x ∪ L y)}.Nonempty :=
    ⟨circularGapDeg (L u ∪ L v), u, v, huv, rfl⟩
  apply csSup_le hne
  rintro _ ⟨x, y, hxy, rfl⟩
  exact h x y hxy

private lemma cross_grid (a θ : ℝ) :
    ∃ (j : Fin 4) (k : ℤ),
      a ≤ θ + 90 * (j : ℝ) + 360 * (k : ℝ) ∧
      θ + 90 * (j : ℝ) + 360 * (k : ℝ) ≤ a + 90 := by
  let k := ⌊(a - θ) / 360⌋
  have h₁ : (k : ℝ) ≤ (a - θ) / 360 := Int.floor_le _
  have h₂ : (a - θ) / 360 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  by_cases h : a ≤ θ + 90 + 360 * (k : ℝ)
  · refine ⟨1, k, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases h' : a ≤ θ + 180 + 360 * (k : ℝ)
  · refine ⟨2, k, ?_, ?_⟩ <;> norm_num <;> linarith
  by_cases h'' : a ≤ θ + 270 + 360 * (k : ℝ)
  · refine ⟨3, k, ?_, ?_⟩ <;> norm_num <;> linarith
  · refine ⟨0, k + 1, ?_, ?_⟩ <;> norm_num <;> linarith

private lemma four_near_cross {C : Set (Euc 2)} (hC : IsConvexBody C)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
      ∀ a g : ℝ, 90 + 2 * ε < g → ∃ v ∈ L, v ∈ openArcDeg a g := by
  obtain ⟨θ, hθ⟩ := planar_orthogonal_cross hC
  obtain ⟨ψ, δ, hδ, hψ, hill⟩ := hθ ε hε
  let f : Fin 4 → Euc 2 := fun j => unitVecDeg (ψ j)
  have hinj : Function.Injective f := by
    have hlt : ∀ i j : Fin 4, i < j → f i ≠ f j := by
      intro i j hij
      have hi := abs_lt.mp (hψ i)
      have hj := abs_lt.mp (hψ j)
      have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      have hi0 : 0 ≤ (i : ℝ) := by positivity
      have hj3 : (j : ℝ) ≤ 3 := by
        exact_mod_cast (show j.val ≤ 3 by omega)
      exact angle_ne_turn (x := ψ i) (y := ψ j) (by linarith) (by linarith)
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h he).elim
    · exact h
    · exact (hlt j i h he.symm).elim
  refine ⟨Finset.univ.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    simp
  · intro v hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact unitVecDeg_norm _
  · exact hill ψ (fun j => by simpa using hδ)
  · intro a g hg
    obtain ⟨j, k, hj₁, hj₂⟩ := cross_grid (a + ε) θ
    have hj := abs_lt.mp (hψ j)
    refine ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
      ψ j + 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    exact (angle_period (ψ j) k).symm

private noncomputable def costs {V : Type} (G : SimpleGraph V)
    (C : V → Set (Euc 2)) : Set ℝ :=
  {m : ℝ | ∃ L : V → Finset (Euc 2),
    (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L}

private noncomputable def worst {V : Type} (φ : ℝ) (G : SimpleGraph V) : Set ℝ :=
  {t : ℝ | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
    t = sInf (costs G C)}

private noncomputable def chromValues (q : ℕ) (φ : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    HasEdge G ∧ finChromaticNumber G = q ∧ t = deltaBodyAngle φ G}

private lemma costs_bdd {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (C : V → Set (Euc 2)) :
    BddBelow (costs G C) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨L, _, rfl⟩
  exact max_nonneg he L

private lemma costs_nonempty {V : Type} (G : SimpleGraph V)
    {C : V → Set (Euc 2)} (hC : ∀ u, IsConvexBody (C u)) :
    (costs G C).Nonempty := by
  have h : ∀ u, ∃ L, IsFourUnitIllum (C u) L := by
    intro u
    obtain ⟨L, hL, _⟩ := four_near_cross (hC u) (ε := 1) (by norm_num) le_rfl
    exact ⟨L, hL⟩
  choose L hL using h
  exact ⟨_, L, hL, rfl⟩

private lemma costs_le_ninety {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) {C : V → Set (Euc 2)}
    (hC : ∀ u, IsConvexBody (C u)) :
    sInf (costs G C) ≤ 90 := by
  by_contra! h
  let ε := min 1 ((sInf (costs G C) - 90) / 3)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε' : ε ≤ 1 := min_le_left _ _
  have hε'' : ε ≤ (sInf (costs G C) - 90) / 3 := min_le_right _ _
  choose L hL hhit using fun u => four_near_cross (hC u) hε hε'
  have hm : sInf (costs G C) ≤ maxEdgeGap G L :=
    csInf_le (costs_bdd he C) ⟨L, hL, rfl⟩
  have hm' : maxEdgeGap G L ≤ 90 + 2 * ε := by
    apply max_le_of_edges he
    intro u v _
    apply gap_le_of_hit
    intro a g hg _
    obtain ⟨w, hw, hw'⟩ := hhit u a g hg
    exact ⟨w, Finset.mem_union_left _ hw, hw'⟩
  linarith

private lemma worst_bdd {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (φ : ℝ) : BddAbove (worst φ G) := by
  refine ⟨90, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact costs_le_ninety he (fun u => (hC u).1)

private lemma delta_nonneg {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (φ : ℝ) : 0 ≤ deltaBodyAngle φ G := by
  change 0 ≤ 90 - sSup (worst φ G)
  apply sub_nonneg.mpr
  by_cases h : (worst φ G).Nonempty
  · apply csSup_le h
    rintro _ ⟨C, hC, rfl⟩
    exact costs_le_ninety he (fun u => (hC u).1)
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]
    norm_num

private lemma delta_le_ninety {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) (φ : ℝ) : deltaBodyAngle φ G ≤ 90 := by
  change 90 - sSup (worst φ G) ≤ 90
  suffices 0 ≤ sSup (worst φ G) by linarith
  by_cases h : (worst φ G).Nonempty
  · obtain ⟨t, ht⟩ := h
    apply le_trans _ (le_csSup (worst_bdd he φ) ht)
    obtain ⟨C, hC, rfl⟩ := ht
    apply le_csInf (costs_nonempty G (fun u => (hC u).1))
    rintro _ ⟨L, _, rfl⟩
    exact max_nonneg he L
  · rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sSup_empty]

private lemma delta_upper_of_family {V : Type} {G : SimpleGraph V}
    (he : HasEdge G) {φ b : ℝ} (C : V → Set (Euc 2))
    (hC : ∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ)
    (h : ∀ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) →
      90 - b ≤ maxEdgeGap G L) :
    deltaBodyAngle φ G ≤ b := by
  have hi : 90 - b ≤ sInf (costs G C) := by
    apply le_csInf (costs_nonempty G (fun u => (hC u).1))
    rintro _ ⟨L, hL, rfl⟩
    exact h L hL
  have hs : sInf (costs G C) ≤ sSup (worst φ G) :=
    le_csSup (worst_bdd he φ) ⟨C, hC, rfl⟩
  change 90 - sSup (worst φ G) ≤ b
  linarith

private lemma colorable_of_finChromatic {m q : ℕ} {G : SimpleGraph (Fin m)}
    (hq : finChromaticNumber G = q) : G.Colorable q := by
  have hne : {k : ℕ | G.Colorable k}.Nonempty := by
    refine ⟨m, ⟨⟨id, ?_⟩⟩⟩
    intro x y hxy
    exact hxy.ne
  rw [← hq]
  exact Nat.sInf_mem hne

private lemma multipartite_on_fin {q : ℕ} (hq : 2 ≤ q)
    (A : Type) [Fintype A] [Nonempty A] :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (f : Fin m → Fin q × A),
      HasEdge G ∧ finChromaticNumber G = q ∧ Function.Surjective f ∧
      ∀ u v, G.Adj u v ↔ (f u).1 ≠ (f v).1 := by
  let m := Fintype.card (Fin q × A)
  let e : Fin m ≃ Fin q × A := (Fintype.equivFin (Fin q × A)).symm
  let G : SimpleGraph (Fin m) :=
    { Adj := fun u v => (e u).1 ≠ (e v).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  let a := Classical.choice (inferInstance : Nonempty A)
  let v : Fin q → Fin m := fun i => e.symm (i, a)
  have hv : ∀ i, (e (v i)).1 = i := by
    intro i
    simp [v]
  have hadj : ∀ i j, i ≠ j → G.Adj (v i) (v j) := by
    intro i j hij
    change (e (v i)).1 ≠ (e (v j)).1
    rwa [hv, hv]
  have hcol : G.Colorable q := by
    refine ⟨⟨fun x => (e x).1, ?_⟩⟩
    intro x y hxy
    exact hxy
  have hmin : finChromaticNumber G = q := by
    unfold finChromaticNumber
    apply le_antisymm (Nat.sInf_le (show q ∈ {k : ℕ | G.Colorable k} from hcol))
    have hc := Nat.sInf_mem (show {k : ℕ | G.Colorable k}.Nonempty from ⟨q, hcol⟩)
    obtain ⟨c⟩ := hc
    have hinj : Function.Injective (fun i => c (v i)) := by
      intro i j he
      by_contra hij
      exact (c.valid (hadj i j hij)) he
    simpa using Fintype.card_le_of_injective _ hinj
  refine ⟨m, G, e, ?_, hmin, e.surjective, fun _ _ => Iff.rfl⟩
  let i : Fin q := ⟨0, by omega⟩
  let j : Fin q := ⟨1, by omega⟩
  exact ⟨v i, v j, hadj i j (by simp [i, j])⟩

private lemma chrom_nonempty {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    (chromValues q φ).Nonempty := by
  obtain ⟨m, G, _, he, hc, _, _⟩ := multipartite_on_fin hq Unit
  exact ⟨_, m, G, he, hc, rfl⟩

private lemma chrom_bdd (q : ℕ) (φ : ℝ) : BddBelow (chromValues q φ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, he, _, rfl⟩
  exact delta_nonneg he φ

private lemma chrom_le_graph {m q : ℕ} {G : SimpleGraph (Fin m)}
    (he : HasEdge G) (hc : finChromaticNumber G = q) (φ : ℝ) :
    deltaChromatic q φ ≤ deltaBodyAngle φ G := by
  change sInf (chromValues q φ) ≤ _
  exact csInf_le (chrom_bdd q φ) ⟨m, G, he, hc, rfl⟩

private lemma le_chrom {q : ℕ} (hq : 2 ≤ q) {φ b : ℝ}
    (h : ∀ {m : ℕ} (G : SimpleGraph (Fin m)),
      HasEdge G → G.Colorable q → b ≤ deltaBodyAngle φ G) :
    b ≤ deltaChromatic q φ := by
  change b ≤ sInf (chromValues q φ)
  apply le_csInf (chrom_nonempty hq φ)
  rintro _ ⟨_, G, he, hc, rfl⟩
  exact h G he (colorable_of_finChromatic hc)

private lemma chrom_nonneg {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    0 ≤ deltaChromatic q φ := by
  apply le_chrom hq
  exact fun _ he _ => delta_nonneg he φ

private lemma chrom_le_ninety {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    deltaChromatic q φ ≤ 90 := by
  obtain ⟨_, G, _, he, hc, _, _⟩ := multipartite_on_fin hq Unit
  exact (chrom_le_graph he hc φ).trans (delta_le_ninety he φ)

private lemma six_lower (φ : ℝ) (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    (φ - 60) / 18 ≤ deltaChromatic 6 φ := by
  apply le_chrom (by decide)
  intro m G he hc
  have h := (thm_sixty_proof.2.2.1 φ hφ hφ').1 6 (by decide) G he hc
  have hl := h.1.trans h.2
  norm_num at hl
  linarith

private def Bands (q : ℕ) (φ η : ℝ) : Prop :=
  ∃ U : Fin q → Set ℝ,
    (∀ i, IsWorkingSetGain φ η (U i)) ∧
    ∀ i j, i ≠ j → Disjoint (U i) (U j)

private lemma bands_edge_gap {q : ℕ} {φ η : ℝ}
    {U : Fin q → Set ℝ}
    (hU : ∀ i, IsWorkingSetGain φ η (U i))
    (hd : ∀ i j, i ≠ j → Disjoint (U i) (U j))
    {i j : Fin q} (hij : i ≠ j)
    {L M : Finset (Euc 2)}
    (hL : ∀ s, IsMissedStartGain L η s → s ∈ U i)
    (hM : ∀ s, IsMissedStartGain M η s → s ∈ U j) :
    circularGapDeg (L ∪ M) ≤ 90 - η := by
  have hη := (hU i).2.1
  apply gap_le_of_hit
  intro a g hg _
  by_contra h
  have hempty : Disjoint ((L ∪ M : Finset (Euc 2)) : Set (Euc 2))
      (openArcDeg a g) := by
    apply Set.disjoint_left.mpr
    exact fun v hv hv' => h ⟨v, hv, hv'⟩
  have h₁ : IsMissedStartGain L η a := by
    refine ⟨g - (90 - η), by linarith, ?_⟩
    rw [show 90 - η + (g - (90 - η)) = g by ring]
    apply Set.disjoint_left.mpr
    intro v hv hv'
    exact Set.disjoint_left.mp hempty (Finset.mem_union_left _ hv) hv'
  have h₂ : IsMissedStartGain M η a := by
    refine ⟨g - (90 - η), by linarith, ?_⟩
    rw [show 90 - η + (g - (90 - η)) = g by ring]
    apply Set.disjoint_left.mpr
    intro v hv hv'
    exact Set.disjoint_left.mp hempty (Finset.mem_union_right _ hv) hv'
  exact Set.disjoint_left.mp (hd i j hij) (hL a h₁) (hM a h₂)

private lemma bands_lower {q : ℕ} (hq : 2 ≤ q) {φ η : ℝ}
    (hb : Bands q φ η) : η ≤ deltaChromatic q φ := by
  obtain ⟨U, hU, hd⟩ := hb
  apply le_chrom hq
  intro m G he hc
  obtain ⟨c⟩ := hc
  change η ≤ 90 - sSup (worst φ G)
  have hη : η < 90 := (hU ⟨0, by omega⟩).2.1
  suffices sSup (worst φ G) ≤ 90 - η by linarith
  by_cases hne : (worst φ G).Nonempty
  · apply csSup_le hne
    rintro _ ⟨C, hC, rfl⟩
    have hchoose : ∀ u, ∃ L : Finset (Euc 2), IsFourUnitIllum (C u) L ∧
        ∀ s, IsMissedStartGain L η s → s ∈ U (c u) := by
      intro u
      exact (hU (c u)).2.2.2 (C u) (hC u).1 (hC u).2
    choose L hL hmiss using hchoose
    apply le_trans (csInf_le (costs_bdd he C)
      (show maxEdgeGap G L ∈ costs G C from ⟨L, hL, rfl⟩))
    apply max_le_of_edges he
    intro u v huv
    exact bands_edge_gap hU hd (c.valid huv) (hmiss u) (hmiss v)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    linarith

private lemma min_angle_mono {C : Set (Euc 2)} {φ ψ : ℝ}
    (h : HasMinLightAngle C φ) (hle : ψ ≤ φ) : HasMinLightAngle C ψ := by
  intro z hz
  obtain ⟨a, ha⟩ := h z hz
  exact ⟨a, (arc_mono le_rfl (show a + ψ ≤ a + φ by linarith)).trans ha⟩

private lemma bands_mono {q : ℕ} {φ ψ η : ℝ}
    (h : Bands q φ η) (hle : φ ≤ ψ) : Bands q ψ η := by
  obtain ⟨U, hU, hd⟩ := h
  refine ⟨U, ?_, hd⟩
  intro i
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hU i
  exact ⟨h₁, h₂, h₃, fun C hC hψ => h₄ C hC (min_angle_mono hψ hle)⟩

private lemma extend_bands {q : ℕ} {a b : ℝ} (hab : a < b) (hb : b ≤ 90)
    (h : ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, a < φ → φ ≤ b →
      ∃ η : ℝ, k * (φ - a) ≤ η ∧ Bands q φ η) :
    ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, a < φ → φ ≤ 90 →
      ∃ η : ℝ, k * (φ - a) ≤ η ∧ Bands q φ η := by
  obtain ⟨k, hk, h⟩ := h
  have hden : 0 < 90 - a := by linarith
  let k' := k * (b - a) / (90 - a)
  have hk' : 0 < k' := div_pos (mul_pos hk (sub_pos.mpr hab)) hden
  have hle : k' ≤ k := by
    apply (div_le_iff₀ hden).mpr
    exact mul_le_mul_of_nonneg_left (by linarith) hk.le
  refine ⟨k', hk', ?_⟩
  intro φ hφ hφ'
  by_cases hφb : φ ≤ b
  · obtain ⟨η, hη, hbands⟩ := h φ hφ hφb
    exact ⟨η, (mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hφ.le)).trans hη,
      hbands⟩
  · obtain ⟨η, hη, hbands⟩ := h b hab le_rfl
    refine ⟨η, ?_, bands_mono hbands (le_of_not_ge hφb)⟩
    calc
      k' * (φ - a) ≤ k' * (90 - a) :=
        mul_le_mul_of_nonneg_left (by linarith) hk'.le
      _ = k * (b - a) := div_mul_cancel₀ _ hden.ne'
      _ ≤ η := hη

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
          inner_smul_left, inner_smul_right, unitVecDeg_inner]
        have hcos_eq : Real.cos (degToRad (θ₁ - θ₃)) = Real.cos (degToRad (θ₃ - θ₁)) := by
          rw [show degToRad (θ₁ - θ₃) = -degToRad (θ₃ - θ₁) by unfold degToRad; ring, Real.cos_neg]
        simp only [conj_trivial, hcos_eq]
        ring
      rw [← h1, ← hvec, h2]
    have hcos : Real.cos (degToRad (θ₃ - θ₁)) < 1 := by
      have hpos : 0 < degToRad (θ₃ - θ₁) := mul_pos (by linarith) (by positivity)
      have hle : degToRad (θ₃ - θ₁) ≤ Real.pi := by unfold degToRad; nlinarith [Real.pi_pos]
      have hlt' := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hpos
      rwa [Real.cos_zero] at hlt'
    have hsq_lt : c ^ 2 < (a + b) ^ 2 := by nlinarith [mul_pos ha hb]
    nlinarith
  exact ⟨ha, hb, hc, hlt, hvec⟩

private lemma openArcDeg_disjoint_of_len {a l₁ c l₂ : ℝ}
    (h1 : a + l₁ ≤ c) (h2 : c + l₂ ≤ a + 360) :
    Disjoint (openArcDeg a l₁) (openArcDeg c l₂) := by
  rw [Set.disjoint_left]
  rintro v ⟨x, ⟨hx1, hx2⟩, rfl⟩ ⟨y, ⟨hy1, hy2⟩, hxy⟩
  exact angle_ne_turn (by linarith) (by linarith) hxy

private lemma openArcDeg_shift (a g : ℝ) (k : ℤ) :
    openArcDeg (a + 360 * (k : ℝ)) g = openArcDeg a g := by
  ext v; constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x - 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := angle_period (x - 360 * (k : ℝ)) k
    simpa [sub_add_cancel] using this
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact ⟨x + 360 * (k : ℝ), ⟨by linarith, by linarith⟩, (angle_period x k).symm⟩

/-! ### Normal-arc decomposition of planar convex bodies -/

private def IsUnitNormal (C : Set (Euc 2)) (z : Euc 2) (θ : ℝ) : Prop :=
  ∀ y ∈ C, inner ℝ (unitVecDeg θ) y ≤ inner ℝ (unitVecDeg θ) z

private lemma isUnitNormal_period {C : Set (Euc 2)} {z : Euc 2} {θ : ℝ} (k : ℤ) :
    IsUnitNormal C z (θ + 360 * (k : ℝ)) ↔ IsUnitNormal C z θ := by
  simp [IsUnitNormal, angle_period]

private lemma exists_unitNormal_of_outward {C : Set (Euc 2)} {z : Euc 2}
    {N : Euc 2 →ₗ[ℝ] ℝ} (hN : IsOutwardNormal C z N) :
    ∃ (θ : ℝ) (c : ℝ), 0 < c ∧ IsUnitNormal C z θ ∧
      ∀ x : Euc 2, N x = c * inner ℝ (unitVecDeg θ) x := by
  let g : Euc 2 := (InnerProductSpace.toDual ℝ (Euc 2)).symm N.toContinuousLinearMap
  have hg_eq : ∀ x, inner ℝ g x = N x := fun x => by
    simp [g]
  have hg_ne : g ≠ 0 := by
    intro h0; apply hN.2.1; ext x; rw [← hg_eq, h0, inner_zero_left]; rfl
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hu_norm : ‖‖g‖⁻¹ • g‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
  obtain ⟨θ, _, hθ⟩ := exists_angle_unitVecDeg hu_norm
  have hgx : ∀ x, N x = ‖g‖ * inner ℝ (unitVecDeg θ) x := by
    intro x
    rw [← hg_eq, ← hθ, inner_smul_left]
    simp only [conj_trivial]
    field_simp [hg_pos.ne']
  refine ⟨θ, ‖g‖, hg_pos, ?_, hgx⟩
  intro y hy
  have hle := hN.2.2 y hy
  rw [hgx y, hgx z] at hle
  exact le_of_mul_le_mul_left hle hg_pos

private lemma exists_unitNormal_at_frontier {C : Set (Euc 2)} (hC : IsConvexBody C)
    {z : Euc 2} (hz : z ∈ frontier C) {u : Euc 2} (hu : Illuminates C u z) :
    ∃ θ : ℝ, IsUnitNormal C z θ := by
  have hnot_neg : ¬ Illuminates C (-u) z := by
    rintro ⟨_, s₂, hs₂, h2⟩
    obtain ⟨_, s₁, hs₁, h1⟩ := hu
    have hz_int : z ∈ interior C := by
      have hconv := hC.convex.interior
      have hs : 0 < s₁ + s₂ := by linarith
      have hmem := hconv h1 h2 (div_nonneg hs₂.le hs.le) (div_nonneg hs₁.le hs.le)
        (by field_simp [hs.ne']; ring)
      have heq : (s₂ / (s₁ + s₂)) • (z + s₁ • u) + (s₁ / (s₁ + s₂)) • (z + s₂ • (-u)) = z := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg]
        have hcoeff : s₂ / (s₁ + s₂) * s₁ = s₁ / (s₁ + s₂) * s₂ := by ring
        rw [hcoeff, add_add_add_comm, add_neg_cancel, add_zero, ← add_smul,
          show s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 by field_simp [hs.ne']; ring, one_smul]
      rwa [heq] at hmem
    exact hz.2 hz_int
  have hnot_all := mt (illuminates_iff_forall_outwardNormal_neg hC hz (neg_ne_zero.mpr hu.1)).mpr hnot_neg
  push Not at hnot_all
  obtain ⟨N, hN, _⟩ := hnot_all
  obtain ⟨θ, _, _, hθ, _⟩ := exists_unitNormal_of_outward hN
  exact ⟨θ, hθ⟩

private lemma exists_normal_arc_of_minLightAngle {C : Set (Euc 2)} (hC : IsConvexBody C)
    {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) (hmin : HasMinLightAngle C φ)
    {z : Euc 2} (hz : z ∈ frontier C) :
    ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 180 - φ ∧
      IsUnitNormal C z a ∧ IsUnitNormal C z b ∧
      (∀ θ ∈ Set.Icc a b, IsUnitNormal C z θ) ∧
      openArcDeg (b + 90) (180 - (b - a)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z} := by
  obtain ⟨α, hα⟩ := hmin z hz
  have hα_mid : Illuminates C (unitVecDeg (α + φ / 2)) z :=
    (hα ⟨α + φ / 2, ⟨by linarith, by linarith⟩, rfl⟩).2
  have hnot_in_bad : ∀ θ : ℝ, IsUnitNormal C z θ → α - 90 < θ → θ < α + φ + 90 → False := by
    intro θ hθ h1 h2
    have hψ_ex : ∃ ψ : ℝ, α < ψ ∧ ψ < α + φ ∧ -90 < ψ - θ ∧ ψ - θ < 90 := by
      by_cases hc1 : θ ≤ α
      · refine ⟨min (α + φ / 2) ((α + (θ + 90)) / 2), lt_min (by linarith) (by linarith),
          (min_le_left _ _).trans_lt (by linarith), ?_, ?_⟩
        · have : α < min (α + φ / 2) ((α + (θ + 90)) / 2) := lt_min (by linarith) (by linarith)
          linarith
        · have : min (α + φ / 2) ((α + (θ + 90)) / 2) ≤ (α + (θ + 90)) / 2 := min_le_right _ _
          linarith
      · by_cases hc2 : θ < α + φ
        · exact ⟨θ, lt_of_not_ge hc1, hc2, by linarith, by linarith⟩
        · refine ⟨max (α + φ / 2) ((α + φ + (θ - 90)) / 2),
            (by linarith : α < α + φ / 2).trans_le (le_max_left _ _),
            max_lt (by linarith) (by linarith), ?_, ?_⟩
          · have : (α + φ + (θ - 90)) / 2 ≤ max (α + φ / 2) ((α + φ + (θ - 90)) / 2) :=
              le_max_right _ _
            linarith
          · have : max (α + φ / 2) ((α + φ + (θ - 90)) / 2) < α + φ :=
              max_lt (by linarith) (by linarith)
            linarith
    obtain ⟨ψ, hψ1, hψ2, hd1, hd2⟩ := hψ_ex
    have hill : Illuminates C (unitVecDeg ψ) z := (hα ⟨ψ, ⟨hψ1, hψ2⟩, rfl⟩).2
    let N : Euc 2 →ₗ[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc 2) (unitVecDeg θ)).toLinearMap
    have hN : IsOutwardNormal C z N := by
      refine ⟨hC.frontier_subset hz, ?_, fun y hy => hθ y hy⟩
      intro h0
      have := congrArg (fun f : Euc 2 →ₗ[ℝ] ℝ => f (unitVecDeg θ)) h0
      simp only [N, ContinuousLinearMap.coe_coe, InnerProductSpace.toDual_apply_apply,
        real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow, LinearMap.zero_apply] at this
      norm_num at this
    have hneg := (illuminates_iff_forall_outwardNormal_neg hC hz hill.1).mp hill N hN
    change inner ℝ (unitVecDeg θ) (unitVecDeg ψ) < 0 at hneg
    rw [unitVecDeg_inner] at hneg
    have hpos := cos_deg_pos_of_Ioo (x := θ - ψ) (by linarith) (by linarith)
    linarith
  have hshift_in : ∀ θ : ℝ, IsUnitNormal C z θ →
      ∃ θ' ∈ Set.Icc (α + φ + 90) (α + 270),
        IsUnitNormal C z θ' ∧ unitVecDeg θ' = unitVecDeg θ := by
    intro θ hθ
    -- Shift `θ` into `(α - 90, α + 270]`
    let q : ℤ := ⌈(θ - (α + 270)) / 360⌉
    let θ' : ℝ := θ - 360 * (q : ℝ)
    have hq1 : (θ - (α + 270)) / 360 ≤ (q : ℝ) := Int.le_ceil _
    have hq2 : (q : ℝ) - 1 < (θ - (α + 270)) / 360 := by
      have := Int.ceil_lt_add_one ((θ - (α + 270)) / 360); linarith
    have hθ'1 : α - 90 < θ' := by dsimp [θ', q]; linarith
    have hθ'2 : θ' ≤ α + 270 := by dsimp [θ', q]; linarith
    have hvec : unitVecDeg θ' = unitVecDeg θ := by
      have := angle_period θ' q; simpa [θ', sub_add_cancel] using this.symm
    have hθ'n : IsUnitNormal C z θ' := by
      intro y hy; rw [hvec]; exact hθ y hy
    have hθ'lo : α + φ + 90 ≤ θ' := by
      by_contra! hlt
      exact hnot_in_bad θ' hθ'n hθ'1 hlt
    exact ⟨θ', ⟨hθ'lo, hθ'2⟩, hθ'n, hvec⟩
  let S : Set ℝ := {θ ∈ Set.Icc (α + φ + 90) (α + 270) | IsUnitNormal C z θ}
  have hSne : S.Nonempty := by
    obtain ⟨θ₀, hθ₀⟩ := exists_unitNormal_at_frontier hC hz hα_mid
    obtain ⟨θ', hmem, hθ'n, _⟩ := hshift_in θ₀ hθ₀
    exact ⟨θ', hmem, hθ'n⟩
  have hSclosed : IsClosed S := by
    have hcont : Continuous unitVecDeg := by
      unfold unitVecDeg
      apply (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.continuous.comp
      rw [continuous_pi_iff]
      intro i; fin_cases i
      · exact Real.continuous_cos.comp (continuous_id.mul continuous_const)
      · exact Real.continuous_sin.comp (continuous_id.mul continuous_const)
    have : S = Set.Icc (α + φ + 90) (α + 270) ∩
        ⋂ y ∈ C, {θ : ℝ | inner ℝ (unitVecDeg θ) y ≤ inner ℝ (unitVecDeg θ) z} := by
      ext θ; simp [S, IsUnitNormal]
    rw [this]
    exact isClosed_Icc.inter (isClosed_biInter fun y _ =>
      isClosed_le (hcont.inner continuous_const) (hcont.inner continuous_const))
  have hSbdd_lo : BddBelow S := ⟨α + φ + 90, fun _ h => h.1.1⟩
  have hSbdd_hi : BddAbove S := ⟨α + 270, fun _ h => h.1.2⟩
  let a := sInf S
  let b := sSup S
  have haS : a ∈ S := hSclosed.csInf_mem hSne hSbdd_lo
  have hbS : b ∈ S := hSclosed.csSup_mem hSne hSbdd_hi
  have hab : a ≤ b := (csInf_le hSbdd_lo haS).trans (le_csSup hSbdd_hi haS)
  have hlen : b - a ≤ 180 - φ := by linarith [haS.1.1, hbS.1.2]
  have hbetween : ∀ θ ∈ Set.Icc a b, IsUnitNormal C z θ := by
    intro θ ⟨h1, h2⟩
    rcases h1.eq_or_lt with rfl | h1'
    · exact haS.2
    rcases h2.eq_or_lt with rfl | h2'
    · exact hbS.2
    obtain ⟨ha_pos, hb_pos, hc_pos, _, hcomb⟩ := unitVecDeg_between_comb h1' h2' (by linarith)
    intro y hy
    have hy1 := haS.2 y hy
    have hy2 := hbS.2 y hy
    have hmul : Real.sin (degToRad (b - a)) * inner ℝ (unitVecDeg θ) y ≤
        Real.sin (degToRad (b - a)) * inner ℝ (unitVecDeg θ) z := by
      have hL : inner ℝ (Real.sin (degToRad (b - a)) • unitVecDeg θ) y =
          Real.sin (degToRad (b - a)) * inner ℝ (unitVecDeg θ) y := by
        rw [inner_smul_left]; simp
      have hR : inner ℝ (Real.sin (degToRad (b - a)) • unitVecDeg θ) z =
          Real.sin (degToRad (b - a)) * inner ℝ (unitVecDeg θ) z := by
        rw [inner_smul_left]; simp
      rw [← hL, ← hR, ← hcomb, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      nlinarith
    exact le_of_mul_le_mul_left hmul hc_pos
  refine ⟨a, b, hab, hlen, haS.2, hbS.2, hbetween, ?_⟩
  rintro v ⟨ψ, ⟨hψ1, hψ2⟩, rfl⟩
  have hv_ne : unitVecDeg ψ ≠ 0 := by
    intro h0; have := unitVecDeg_norm ψ; rw [h0, norm_zero] at this; norm_num at this
  refine ⟨unitVecDeg_norm ψ, (illuminates_iff_forall_outwardNormal_neg hC hz hv_ne).mpr ?_⟩
  intro N hN
  obtain ⟨θ₀, c, hcpos, hθ₀, hNx⟩ := exists_unitNormal_of_outward hN
  obtain ⟨θ', hθ'mem, hθ'n, hθ'vec⟩ := hshift_in θ₀ hθ₀
  have hθ'S : θ' ∈ S := ⟨hθ'mem, hθ'n⟩
  have hlo : a ≤ θ' := csInf_le hSbdd_lo hθ'S
  have hhi : θ' ≤ b := le_csSup hSbdd_hi hθ'S
  rw [hNx, ← hθ'vec, unitVecDeg_inner]
  have hcos : Real.cos (degToRad (θ' - ψ)) < 0 := by
    rw [show Real.cos (degToRad (θ' - ψ)) = Real.cos (degToRad (ψ - θ')) by
      rw [show degToRad (θ' - ψ) = -degToRad (ψ - θ') by unfold degToRad; ring, Real.cos_neg]]
    exact cos_deg_neg_of_Ioo (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg hcpos hcos

private lemma open_normal_arcs_disjoint {C : Set (Euc 2)} {z₁ z₂ : Euc 2}
    (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (hne : z₁ ≠ z₂)
    {a₁ b₁ a₂ b₂ : ℝ} (_hab₁ : a₁ < b₁) (hspan₁ : b₁ < a₁ + 180)
    (_hab₂ : a₂ < b₂) (hspan₂ : b₂ < a₂ + 180)
    (ha₁ : IsUnitNormal C z₁ a₁) (hb₁ : IsUnitNormal C z₁ b₁)
    (ha₂ : IsUnitNormal C z₂ a₂) (hb₂ : IsUnitNormal C z₂ b₂) :
    Disjoint (openArcDeg a₁ (b₁ - a₁)) (openArcDeg a₂ (b₂ - a₂)) := by
  rw [Set.disjoint_left]
  rintro v ⟨θ₁, ⟨h11, h12⟩, rfl⟩ ⟨θ₂, ⟨h21, h22⟩, heq⟩
  rw [add_sub_cancel] at h12 h22
  obtain ⟨la, lb, lc, _, hcomb₁⟩ := unitVecDeg_between_comb h11 h12 hspan₁
  obtain ⟨la2, lb2, lc2, _, hcomb₂⟩ := unitVecDeg_between_comb h21 h22 hspan₂
  have hθ₁_n : IsUnitNormal C z₁ θ₁ := by
    intro y hy
    have hmul : Real.sin (degToRad (b₁ - a₁)) * inner ℝ (unitVecDeg θ₁) y ≤
        Real.sin (degToRad (b₁ - a₁)) * inner ℝ (unitVecDeg θ₁) z₁ := by
      have hL : inner ℝ (Real.sin (degToRad (b₁ - a₁)) • unitVecDeg θ₁) y =
          Real.sin (degToRad (b₁ - a₁)) * inner ℝ (unitVecDeg θ₁) y := by
        rw [inner_smul_left]; simp
      have hR : inner ℝ (Real.sin (degToRad (b₁ - a₁)) • unitVecDeg θ₁) z₁ =
          Real.sin (degToRad (b₁ - a₁)) * inner ℝ (unitVecDeg θ₁) z₁ := by
        rw [inner_smul_left]; simp
      rw [← hL, ← hR, ← hcomb₁, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      nlinarith [ha₁ y hy, hb₁ y hy]
    exact le_of_mul_le_mul_left hmul lc
  have hθ₂_n : IsUnitNormal C z₂ θ₂ := by
    intro y hy
    have hmul : Real.sin (degToRad (b₂ - a₂)) * inner ℝ (unitVecDeg θ₂) y ≤
        Real.sin (degToRad (b₂ - a₂)) * inner ℝ (unitVecDeg θ₂) z₂ := by
      have hL : inner ℝ (Real.sin (degToRad (b₂ - a₂)) • unitVecDeg θ₂) y =
          Real.sin (degToRad (b₂ - a₂)) * inner ℝ (unitVecDeg θ₂) y := by
        rw [inner_smul_left]; simp
      have hR : inner ℝ (Real.sin (degToRad (b₂ - a₂)) • unitVecDeg θ₂) z₂ =
          Real.sin (degToRad (b₂ - a₂)) * inner ℝ (unitVecDeg θ₂) z₂ := by
        rw [inner_smul_left]; simp
      rw [← hL, ← hR, ← hcomb₂, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
        inner_smul_left, inner_smul_left]
      simp only [conj_trivial]
      nlinarith [ha₂ y hy, hb₂ y hy]
    exact le_of_mul_le_mul_left hmul lc2
  have hin0 : inner ℝ (unitVecDeg θ₁) (z₂ - z₁) = 0 := by
    rw [inner_sub_right]
    have h1 := hθ₁_n z₂ hz₂
    have h2 := hθ₂_n z₁ hz₁
    rw [← heq] at h2
    linarith
  have ha_le : inner ℝ (unitVecDeg a₁) (z₂ - z₁) ≤ 0 := by
    rw [inner_sub_right]; linarith [ha₁ z₂ hz₂]
  have hb_le : inner ℝ (unitVecDeg b₁) (z₂ - z₁) ≤ 0 := by
    rw [inner_sub_right]; linarith [hb₁ z₂ hz₂]
  have hlin : Real.sin (degToRad (b₁ - θ₁)) * inner ℝ (unitVecDeg a₁) (z₂ - z₁) +
      Real.sin (degToRad (θ₁ - a₁)) * inner ℝ (unitVecDeg b₁) (z₂ - z₁) = 0 := by
    have := congrArg (fun u : Euc 2 => inner ℝ u (z₂ - z₁)) hcomb₁
    simp only [inner_add_left, inner_smul_left, conj_trivial, hin0, mul_zero] at this
    exact this
  have ha0 : inner ℝ (unitVecDeg a₁) (z₂ - z₁) = 0 := by nlinarith
  have hb0 : inner ℝ (unitVecDeg b₁) (z₂ - z₁) = 0 := by nlinarith
  have hdet : Real.sin (degToRad (b₁ - a₁)) ≠ 0 := lc.ne'
  let d := z₂ - z₁
  have hda : Real.cos (degToRad a₁) * d 0 + Real.sin (degToRad a₁) * d 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at ha0
    simpa [unitVecDeg, dotProduct, Fin.sum_univ_two, d, mul_comm] using ha0
  have hdb : Real.cos (degToRad b₁) * d 0 + Real.sin (degToRad b₁) * d 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hb0
    simpa [unitVecDeg, dotProduct, Fin.sum_univ_two, d, mul_comm] using hb0
  have hsin_sub : Real.sin (degToRad (b₁ - a₁)) =
      Real.sin (degToRad b₁) * Real.cos (degToRad a₁) -
      Real.cos (degToRad b₁) * Real.sin (degToRad a₁) := by
    rw [degToRad_sub, Real.sin_sub]
  have hd0 : d 0 = 0 := by
    have : Real.sin (degToRad (b₁ - a₁)) * d 0 = 0 := by
      rw [hsin_sub]
      linear_combination Real.sin (degToRad b₁) * hda - Real.sin (degToRad a₁) * hdb
    exact (mul_eq_zero.mp this).resolve_left hdet
  have hd1 : d 1 = 0 := by
    have : Real.sin (degToRad (b₁ - a₁)) * d 1 = 0 := by
      rw [hsin_sub]
      linear_combination Real.cos (degToRad a₁) * hdb - Real.cos (degToRad b₁) * hda
    exact (mul_eq_zero.mp this).resolve_left hdet
  apply hne
  apply Eq.symm
  apply sub_eq_zero.mp
  ext i; fin_cases i
  · exact hd0
  · exact hd1

private lemma disjoint_openArcDeg_ordered {k : ℕ} (hk : 1 ≤ k)
    (a l : Fin k → ℝ) (hl : ∀ i, 0 < l i) (hl' : ∀ i, l i < 360)
    (ha_lo : ∀ i, 0 ≤ a i) (ha_hi : ∀ i, a i < 360)
    (hmono : ∀ i j : Fin k, i < j → a i ≤ a j)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (openArcDeg (a i) (l i)) (openArcDeg (a j) (l j))) :
    (∀ i : Fin k, (h : i.val + 1 < k) → a i + l i ≤ a ⟨i.val + 1, h⟩) ∧
    a ⟨k - 1, by omega⟩ + l ⟨k - 1, by omega⟩ ≤ a ⟨0, by omega⟩ + 360 ∧
    (∑ i : Fin k, l i) ≤ 360 := by
  have hstep : ∀ i : Fin k, (h : i.val + 1 < k) → a i + l i ≤ a ⟨i.val + 1, h⟩ := by
    intro i hi
    by_contra! hlt
    let j : Fin k := ⟨i.val + 1, hi⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [j] at this; omega
    have hle : a i ≤ a j := hmono i j (Nat.lt_succ_self i.val)
    let x := (a j + min (a i + l i) (a j + l j)) / 2
    have hx1 : a i < x ∧ x < a i + l i := by
      have hm1 : a j < min (a i + l i) (a j + l j) := lt_min hlt (by linarith [hl j])
      have hm2 : min (a i + l i) (a j + l j) ≤ a i + l i := min_le_left _ _
      constructor <;> dsimp [x] <;> linarith
    have hx2 : a j < x ∧ x < a j + l j := by
      have hm1 : a j < min (a i + l i) (a j + l j) := lt_min hlt (by linarith [hl j])
      have hm2 : min (a i + l i) (a j + l j) ≤ a j + l j := min_le_right _ _
      constructor <;> dsimp [x] <;> linarith
    exact Set.disjoint_left.mp (hdisj i j hij) ⟨x, hx1, rfl⟩ ⟨x, hx2, rfl⟩
  have hwrap : a ⟨k - 1, by omega⟩ + l ⟨k - 1, by omega⟩ ≤ a ⟨0, by omega⟩ + 360 := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
    · exact (by linarith [hl' ⟨0, by omega⟩])
    by_contra! hlt
    let i : Fin k := ⟨k - 1, by omega⟩
    let j : Fin k := ⟨0, by omega⟩
    have hij : i ≠ j := fun h => by have := congrArg Fin.val h; dsimp [i, j] at this; omega
    let x := (a j + 360 + min (a i + l i) (a j + 360 + l j)) / 2
    have hm1 : a j + 360 < min (a i + l i) (a j + 360 + l j) := lt_min hlt (by linarith [hl j])
    have hx1 : a i < x ∧ x < a i + l i := by
      have hm2 : min (a i + l i) (a j + 360 + l j) ≤ a i + l i := min_le_left _ _
      constructor <;> dsimp [x] <;> linarith [ha_lo j, ha_hi i]
    have hx2 : a j < x - 360 ∧ x - 360 < a j + l j := by
      have hm2 : min (a i + l i) (a j + 360 + l j) ≤ a j + 360 + l j := min_le_right _ _
      constructor <;> dsimp [x] <;> linarith
    have hv : unitVecDeg (x - 360) = unitVecDeg x := by
      have := unitVecDeg_periodic (x - 360); simpa [sub_add_cancel] using this.symm
    exact Set.disjoint_left.mp (hdisj i j hij) ⟨x, hx1, rfl⟩ ⟨x - 360, hx2, hv.symm⟩
  have hsum : (∑ i : Fin k, l i) ≤ 360 := by
    have htele : ∀ m : ℕ, (hm : m < k) →
        ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val ≤ m), l i ≤ a ⟨m, hm⟩ - a ⟨0, by omega⟩ + l ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hfilt : Finset.univ.filter (fun j : Fin k => j.val ≤ 0) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext; dsimp; omega
          · intro h; rw [h]
        rw [hfilt, Finset.sum_singleton]; linarith
      | succ m ih =>
        intro hm
        have hfilt : Finset.univ.filter (fun j : Fin k => j.val ≤ m + 1) =
            insert ⟨m + 1, hm⟩ (Finset.univ.filter (fun j : Fin k => j.val ≤ m)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases Nat.eq_or_lt_of_le h with h' | h'
            · left; ext; exact h'
            · right; omega
          · rintro (rfl | h)
            · exact le_rfl
            · omega
        have hnotmem : (⟨m + 1, hm⟩ : Fin k) ∉ Finset.univ.filter (fun j : Fin k => j.val ≤ m) := by
          simp
        rw [hfilt, Finset.sum_insert hnotmem]
        have hprev := ih (by omega)
        have hst := hstep ⟨m, by omega⟩ hm
        linarith
    have hall : Finset.univ.filter (fun j : Fin k => j.val ≤ k - 1) = Finset.univ := by
      ext j; simp; have := j.isLt; omega
    have h1 := htele (k - 1) (by omega)
    rw [hall] at h1
    linarith
  exact ⟨hstep, hwrap, hsum⟩

private lemma sort_disjoint_openArcs {ι : Type*} (F : Finset ι)
    (a l : ι → ℝ) (hl : ∀ x ∈ F, 0 < l x ∧ l x < 360)
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (openArcDeg (a x) (l x)) (openArcDeg (a y) (l y))) :
    ∃ (e : Fin F.card ≃ ↥F) (a' : Fin F.card → ℝ),
      (∀ i, 0 ≤ a' i ∧ a' i < 360 ∧ openArcDeg (a' i) (l (e i)) = openArcDeg (a (e i)) (l (e i))) ∧
      (∀ i j : Fin F.card, i < j → a' i ≤ a' j) ∧
      (∀ i, ∃ q : ℤ, a' i = a (e i) + 360 * (q : ℝ)) := by
  let shift : ι → ℝ := fun x => a x - 360 * ((⌊a x / 360⌋ : ℤ) : ℝ)
  have hshift_lo : ∀ x, 0 ≤ shift x := fun x => by
    have := Int.floor_le (a x / 360); dsimp [shift]; linarith
  have hshift_hi : ∀ x, shift x < 360 := fun x => by
    have := Int.lt_floor_add_one (a x / 360); dsimp [shift]; linarith
  have hshift_inj : Set.InjOn shift (F : Set ι) := by
    intro x hx y hy heq
    by_contra hne
    have hdx : openArcDeg (shift x) (l x) = openArcDeg (a x) (l x) := by
      have := openArcDeg_shift (a x) (l x) (-⌊a x / 360⌋)
      convert this using 1; dsimp [shift]; push_cast; ring
    have hdy : openArcDeg (shift y) (l y) = openArcDeg (a y) (l y) := by
      have := openArcDeg_shift (a y) (l y) (-⌊a y / 360⌋)
      convert this using 1; dsimp [shift]; push_cast; ring
    have hd := hdisj x hx y hy hne
    rw [← hdx, ← hdy, heq] at hd
    let mid := shift y + min (l x) (l y) / 2
    have hpos : 0 < min (l x) (l y) := lt_min (hl x hx).1 (hl y hy).1
    exact Set.disjoint_left.mp hd
      ⟨mid, ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [min_le_left (l x) (l y)]⟩, rfl⟩
      ⟨mid, ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith [min_le_right (l x) (l y)]⟩, rfl⟩
  let img := F.image shift
  have hcard : img.card = F.card := Finset.card_image_of_injOn hshift_inj
  let emb : Fin F.card ↪o ℝ := img.orderEmbOfFin hcard
  have hex : ∀ i : Fin F.card, ∃ x : ↥F, shift x.1 = emb i := by
    intro i
    have hmem : emb i ∈ img := img.orderEmbOfFin_mem hcard i
    obtain ⟨x, hxF, hxe⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨x, hxF⟩, hxe⟩
  choose f hf using hex
  have hf_inj : Function.Injective f := by
    intro i j he
    apply emb.injective
    rw [← hf i, ← hf j, he]
  have hf_bij : Function.Bijective f :=
    ⟨hf_inj, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩ |>.2⟩
  let e : Fin F.card ≃ ↥F := Equiv.ofBijective f hf_bij
  refine ⟨e, fun i => shift (e i).1, ?_, ?_, ?_⟩
  · intro i
    refine ⟨hshift_lo _, hshift_hi _, ?_⟩
    have := openArcDeg_shift (a (e i).1) (l (e i).1) (-⌊a (e i).1 / 360⌋)
    convert this using 1; dsimp [shift]; push_cast; ring
  · intro i j hij
    change shift (f i).1 ≤ shift (f j).1
    rw [hf i, hf j]
    exact (emb.strictMono hij).le
  · intro i
    exact ⟨-⌊a (e i).1 / 360⌋, by dsimp [shift]; push_cast; ring⟩

private lemma card_le_of_disjoint_openArcs {ι : Type*} (F : Finset ι)
    (a l : ι → ℝ) {L : ℝ} (hL : 0 < L)
    (hl : ∀ x ∈ F, L ≤ l x ∧ l x < 360)
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (openArcDeg (a x) (l x)) (openArcDeg (a y) (l y))) :
    (F.card : ℝ) * L ≤ 360 := by
  by_cases hF : F.card = 0
  · simp [hF]
  obtain ⟨e, a', ha', hmono, _⟩ := sort_disjoint_openArcs F a l
    (fun x hx => ⟨lt_of_lt_of_le hL (hl x hx).1, (hl x hx).2⟩) hdisj
  have hord := disjoint_openArcDeg_ordered (Nat.pos_of_ne_zero hF) a' (fun i => l (e i).1)
    (fun i => lt_of_lt_of_le hL (hl _ (e i).2).1)
    (fun i => (hl _ (e i).2).2)
    (fun i => (ha' i).1) (fun i => (ha' i).2.1) hmono
    (fun i j hij => by
      rw [(ha' i).2.2, (ha' j).2.2]
      exact hdisj _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h))))
  calc (F.card : ℝ) * L
      = ∑ _i : Fin F.card, L := by simp
    _ ≤ ∑ i : Fin F.card, l (e i).1 := Finset.sum_le_sum fun i _ => (hl _ (e i).2).1
    _ ≤ 360 := hord.2.2

/-! ### Quantitative Cross-or-Junction Working-Set Lemma -/

private lemma four_ray_gap_and_missed {ψ₀ ψ₁ ψ₂ ψ₃ : ℝ}
    (_h01 : ψ₀ < ψ₁) (_h12 : ψ₁ < ψ₂) (_h23 : ψ₂ < ψ₃) (_h30 : ψ₃ < ψ₀ + 360) :
    let L : Finset (Euc 2) :=
      {unitVecDeg ψ₀, unitVecDeg ψ₁, unitVecDeg ψ₂, unitVecDeg ψ₃}
    L.card ≤ 4 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
    (∀ G : ℝ, ψ₁ - ψ₀ < G → ψ₂ - ψ₁ < G → ψ₃ - ψ₂ < G → (ψ₀ + 360) - ψ₃ < G →
      ∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x G) ∧
    (∀ η : ℝ, ψ₂ - ψ₁ ≤ 90 - η → ψ₃ - ψ₂ ≤ 90 - η → (ψ₀ + 360) - ψ₃ ≤ 90 - η →
      ∀ s : ℝ, IsMissedStartGain L η s →
        ∃ k : ℤ, ψ₀ ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) + (90 - η) < ψ₁) := by
  intro L
  have hcard : L.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  have hunit : ∀ v ∈ L, ‖v‖ = 1 := by
    intro v hv; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> exact unitVecDeg_norm _
  have hmem0 : unitVecDeg ψ₀ ∈ L := by simp [L]
  have hmem1 : unitVecDeg ψ₁ ∈ L := by simp [L]
  have hmem2 : unitVecDeg ψ₂ ∈ L := by simp [L]
  have hmem3 : unitVecDeg ψ₃ ∈ L := by simp [L]
  have hhit : ∀ G : ℝ, ψ₁ - ψ₀ < G → ψ₂ - ψ₁ < G → ψ₃ - ψ₂ < G → (ψ₀ + 360) - ψ₃ < G →
      ∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x G := by
    intro G hg0 hg1 hg2 hg3 x
    let q : ℤ := ⌊(x - ψ₀) / 360⌋
    let x' := x - 360 * (q : ℝ)
    have hx'lo : ψ₀ ≤ x' := by have := Int.floor_le ((x - ψ₀) / 360); dsimp [x', q]; linarith
    have hx'hi : x' < ψ₀ + 360 := by
      have := Int.lt_floor_add_one ((x - ψ₀) / 360); dsimp [x', q]; linarith
    have hsh : openArcDeg x' G = openArcDeg x G := by
      have := openArcDeg_shift x G (-q); convert this using 1; dsimp [x']; push_cast; ring
    rw [← hsh]
    by_cases c1 : x' < ψ₁
    · exact ⟨unitVecDeg ψ₁, hmem1, ψ₁, ⟨c1, by linarith⟩, rfl⟩
    by_cases c2 : x' < ψ₂
    · exact ⟨unitVecDeg ψ₂, hmem2, ψ₂, ⟨c2, by linarith⟩, rfl⟩
    by_cases c3 : x' < ψ₃
    · exact ⟨unitVecDeg ψ₃, hmem3, ψ₃, ⟨c3, by linarith⟩, rfl⟩
    · exact ⟨unitVecDeg ψ₀, hmem0, ψ₀ + 360, ⟨hx'hi, by linarith⟩, (unitVecDeg_periodic ψ₀).symm⟩
  have hmiss : ∀ η : ℝ, ψ₂ - ψ₁ ≤ 90 - η → ψ₃ - ψ₂ ≤ 90 - η → (ψ₀ + 360) - ψ₃ ≤ 90 - η →
      ∀ s : ℝ, IsMissedStartGain L η s →
        ∃ k : ℤ, ψ₀ ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) + (90 - η) < ψ₁ := by
    intro η hg1 hg2 hg3 s ⟨δ, hδ, hdisj⟩
    let q : ℤ := ⌊(s - ψ₀) / 360⌋
    let s' := s - 360 * (q : ℝ)
    have hs'lo : ψ₀ ≤ s' := by have := Int.floor_le ((s - ψ₀) / 360); dsimp [s', q]; linarith
    have hs'hi : s' < ψ₀ + 360 := by
      have := Int.lt_floor_add_one ((s - ψ₀) / 360); dsimp [s', q]; linarith
    have hsh : openArcDeg s' (90 - η + δ) = openArcDeg s (90 - η + δ) := by
      have := openArcDeg_shift s (90 - η + δ) (-q); convert this using 1; dsimp [s']; push_cast; ring
    rw [← hsh] at hdisj
    have hlt1 : s' < ψ₁ := by
      by_contra! hge1
      by_cases c2 : s' < ψ₂
      · exact Set.disjoint_left.mp hdisj hmem2 ⟨ψ₂, ⟨c2, by linarith⟩, rfl⟩
      by_cases c3 : s' < ψ₃
      · exact Set.disjoint_left.mp hdisj hmem3 ⟨ψ₃, ⟨c3, by linarith⟩, rfl⟩
      · exact Set.disjoint_left.mp hdisj hmem0 ⟨ψ₀ + 360, ⟨hs'hi, by linarith⟩, (unitVecDeg_periodic ψ₀).symm⟩
    have hlt2 : s' + (90 - η) < ψ₁ := by
      by_contra! hge2
      exact Set.disjoint_left.mp hdisj hmem1 ⟨ψ₁, ⟨hlt1, by linarith⟩, rfl⟩
    exact ⟨-q, by dsimp [s'] at hs'lo; push_cast; linarith, by dsimp [s'] at hlt2; push_cast; linarith⟩
  exact ⟨hcard, hunit, hhit, hmiss⟩

private lemma periodic_mod_180_mem {U : Set ℝ} (hper : ∀ θ : ℝ, θ + 180 ∈ U ↔ θ ∈ U)
    {x : ℝ} (m : ℤ) : x + 180 * (m : ℝ) ∈ U ↔ x ∈ U := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show x + 180 * ((k : ℝ) + 1) = (x + 180 * (k : ℝ)) + 180 by ring, hper, ih]
  | pred k ih =>
    push_cast at ih ⊢
    have h := (hper (x + 180 * (-(k : ℝ) - 1))).symm
    rw [show x + 180 * (-(k : ℝ) - 1) + 180 = x + 180 * (-(k : ℝ)) by ring] at h
    exact h.trans ih

private lemma cross_hits_recorded_of_avoids {a a_i b_i β : ℝ}
    (_hlen : b_i - a_i ≤ 180) (_hβ : 0 < β)
    (hav : ∀ m : ℤ, ¬ (a_i - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ b_i - 90 + β))
    {δ : Fin 4 → ℝ} (hδ : ∀ j, |δ j| < β) :
    ∃ j : Fin 4, unitVecDeg (a + 90 * (j : ℝ) + δ j) ∈ openArcDeg (b_i + 90) (180 - (b_i - a_i)) := by
  let q : ℤ := ⌊(b_i - 90 + β - a) / 90⌋ + 1
  have hq1 : b_i - 90 + β < a + 90 * (q : ℝ) := by
    have := Int.lt_floor_add_one ((b_i - 90 + β - a) / 90)
    dsimp [q]; push_cast; linarith
  have hq2 : a + 90 * ((q - 1 : ℤ) : ℝ) ≤ b_i - 90 + β := by
    have := Int.floor_le ((b_i - 90 + β - a) / 90)
    dsimp [q]; push_cast; linarith
  have hq3 : a + 90 * (q : ℝ) < a_i + 90 - β := by
    by_contra! hge
    have hprev : a_i - β ≤ a + 90 * ((q - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact hav (q - 1) ⟨hprev, hq2⟩
  let r : ℤ := (q + 2) % 4
  have hr0 : 0 ≤ r := Int.emod_nonneg (q + 2) (by decide)
  have hr4 : r < 4 := Int.emod_lt_of_pos (q + 2) (by decide)
  let j : Fin 4 := ⟨r.toNat, by omega⟩
  have hj_cast : ((j : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
  let t : ℤ := (q + 2) / 4
  have hdiv : (q + 2 : ℤ) = 4 * t + ((j : ℕ) : ℤ) := by
    rw [hj_cast]; dsimp [t, r]; omega
  have hdivR : (q : ℝ) + 2 = 4 * (t : ℝ) + (j : ℝ) := by exact_mod_cast hdiv
  have hδj := abs_lt.mp (hδ j)
  refine ⟨j, a + 90 * (q : ℝ) + 180 + δ j, ⟨by linarith, by linarith⟩, ?_⟩
  have heq : a + 90 * (q : ℝ) + 180 + δ j = (a + 90 * (j : ℝ) + δ j) + 360 * (t : ℝ) := by
    linarith
  rw [heq, angle_period]

private lemma junction_three_arcs_works
    {C : Set (Euc 2)} {φ γ Δ β : ℝ}
    (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90)
    (hγ : 0 < γ) (hγ1 : γ < 1) (hΔ : 0 < Δ) (hΔ10 : Δ < 10)
    (hβ_eq : β = min (γ / 4) (Δ / 20))
    {U U_s : Set ℝ}
    (hU_per : ∀ θ : ℝ, θ + 180 ∈ U ↔ θ ∈ U)
    (hUs_buf : ∀ x ∈ U_s, ∀ t : ℝ, |t| < γ → x + t ∈ U)
    {a₁ w₁ g₁ a₂ w₂ g₂ a₃ w₃ g₃ : ℝ}
    (ha₂ : a₂ = a₁ + 90 + w₁ + g₁)
    (ha₃ : a₃ = a₂ + 90 + w₂ + g₂)
    (hsum : (w₁ + g₁) + (w₂ + g₂) + (w₃ + g₃) = 90)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃)
    (hw₁ : w₁ ≤ 90 - φ) (hw₂ : w₂ ≤ 90 - φ)
    (hgap_31 : Δ - 10 * β < g₃ + w₁ + g₁)
    (hgap_12 : Δ - 10 * β < g₁ + w₂ + g₂)
    (hgap_23 : Δ - 10 * β < g₂ + w₃ + g₃)
    {p : ℝ} (hpUs : p ∈ U_s)
    (hp₁ : ∃ m₁ : ℤ, a₁ - β ≤ p + 90 * (m₁ : ℝ) ∧ p + 90 * (m₁ : ℝ) ≤ a₁ + w₁ + β)
    (hp₂ : ∃ m₂ : ℤ, a₂ - β ≤ p + 90 * (m₂ : ℝ) ∧ p + 90 * (m₂ : ℝ) ≤ a₂ + w₂ + β) :
    ∃ L : Finset (Euc 2),
      L.card ≤ 4 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₁ + 90 + w₁ + 90) (90 - w₁)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₂ + 90 + w₂ + 90) (90 - w₂)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₃ + 90 + w₃ + 90) (90 - w₃)) ∧
      (∀ s : ℝ, IsMissedStartGain L (β / 4) s → s ∈ U) := by
  have hβpos : 0 < β := by rw [hβ_eq]; exact lt_min (by linarith) (by linarith)
  have hβγ : 4 * β ≤ γ := by rw [hβ_eq]; linarith [min_le_left (γ / 4) (Δ / 20)]
  have hβΔ : 20 * β ≤ Δ := by rw [hβ_eq]; linarith [min_le_right (γ / 4) (Δ / 20)]
  obtain ⟨m₁, hm₁lo, hm₁hi⟩ := hp₁
  obtain ⟨m₂, hm₂lo, hm₂hi⟩ := hp₂
  let p₁ := p + 90 * (m₁ : ℝ)
  let p₂ := p + 90 * (m₂ : ℝ)
  have hdiff_eq : p₂ - p₁ = 90 * ((m₂ - m₁ : ℤ) : ℝ) := by
    dsimp [p₁, p₂]; push_cast; ring
  have hdiff_lo : 0 < p₂ - p₁ := by dsimp [p₁, p₂]; linarith
  have hdiff_hi : p₂ - p₁ < 180 := by dsimp [p₁, p₂]; linarith
  have hmdiff : m₂ - m₁ = 1 := by
    have h1 : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by linarith
    have h2 : ((m₂ - m₁ : ℤ) : ℝ) < 2 := by linarith
    have h1' : (0 : ℤ) < m₂ - m₁ := by exact_mod_cast h1
    have h2' : m₂ - m₁ < (2 : ℤ) := by exact_mod_cast h2
    omega
  have hp2_eq : p₂ = p₁ + 90 := by
    rw [hmdiff] at hdiff_eq; push_cast at hdiff_eq; linarith
  have hg₁_le : g₁ ≤ 2 * β := by dsimp [p₁, p₂] at *; linarith
  have hp2_close : |p₂ - a₂| ≤ β := by
    rw [abs_le]; dsimp [p₁, p₂] at *; constructor <;> linarith
  let σ := β / 2
  let η := β / 4
  have hσpos : 0 < σ := by dsimp [σ]; linarith
  have hr_lt : 90 - φ < 39 := by linarith
  have hcl_left : 2 * σ < g₃ + w₁ + g₁ := by dsimp [σ]; linarith
  have hcl_right : 2 * σ < w₂ + g₂ := by dsimp [σ]; linarith
  -- Parity of `m₂` determines whether `p₂ ≡ p (mod 180)` or `p₂ + 270 ≡ p (mod 180)`
  rcases Int.even_or_odd m₂ with ⟨t, ht⟩ | ⟨t, ht⟩
  · -- Even `m₂ = 2 * t`: `p₂ = p + 180 * t`, use List Minus around `a₂`
    have hfour := four_ray_gap_and_missed
      (ψ₀ := a₂ - 2 * σ) (ψ₁ := a₂ + 90 + σ) (ψ₂ := a₂ + 180) (ψ₃ := a₂ + 270 - σ)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith)
    refine ⟨_, hfour.1, hfour.2.1,
      hfour.2.2.1 (90 + 2 * β) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
        (by dsimp [σ]; linarith) (by dsimp [σ]; linarith),
      ?_, ?_, ?_, ?_⟩
    · refine ⟨unitVecDeg (a₂ + 90 + σ), by simp, a₂ + 90 + σ, ⟨by linarith, by dsimp [σ]; linarith⟩, rfl⟩
    · refine ⟨unitVecDeg (a₂ + 270 - σ), by simp, a₂ + 270 - σ, ⟨by dsimp [σ]; linarith, by linarith⟩, rfl⟩
    · refine ⟨unitVecDeg (a₂ - 2 * σ), by simp, a₂ + 360 - 2 * σ,
        ⟨by linarith, by linarith⟩, ?_⟩
      have := unitVecDeg_periodic (a₂ - 2 * σ)
      convert this.symm using 1; ring
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 η (by dsimp [σ, η]; linarith) (by dsimp [σ, η]; linarith)
        (by dsimp [σ, η]; linarith) s hs
      have hdist : |(s + 360 * (k : ℝ)) - p₂| < γ := by
        have ha2_dist : |(s + 360 * (k : ℝ)) - a₂| ≤ 2 * σ := by
          rw [abs_le]; dsimp [σ, η] at *; constructor <;> linarith
        have htri : |(s + 360 * (k : ℝ)) - p₂| ≤ |(s + 360 * (k : ℝ)) - a₂| + |a₂ - p₂| := by
          simpa [sub_add_sub_cancel] using abs_add_le ((s + 360 * (k : ℝ)) - a₂) (a₂ - p₂)
        rw [abs_sub_comm a₂ p₂] at htri
        dsimp [σ] at ha2_dist; linarith
      have hmem : p + ((s + 360 * (k : ℝ)) - p₂) ∈ U := hUs_buf p hpUs _ hdist
      have hshift : p + ((s + 360 * (k : ℝ)) - p₂) = s + 180 * ((2 * k - t : ℤ) : ℝ) := by
        have hm2R : (m₂ : ℝ) = 2 * (t : ℝ) := by rw [ht]; push_cast; ring
        dsimp [p₂]; push_cast; rw [hm2R]; ring
      rw [hshift] at hmem
      exact (periodic_mod_180_mem hU_per (2 * k - t)).mp hmem
  · -- Odd `m₂ = 2 * t + 1`: `p₂ + 270 = p + 180 * (t + 2)`, use List Plus around `a₂ + 270`
    have hfour := four_ray_gap_and_missed
      (ψ₀ := a₂ + 270 - σ) (ψ₁ := a₂ + 360 + 2 * σ) (ψ₂ := a₂ + 450 + σ) (ψ₃ := a₂ + 540)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith)
    refine ⟨_, hfour.1, hfour.2.1,
      hfour.2.2.1 (90 + 2 * β) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
        (by dsimp [σ]; linarith) (by dsimp [σ]; linarith),
      ?_, ?_, ?_, ?_⟩
    · refine ⟨unitVecDeg (a₂ + 450 + σ), by simp, a₂ + 90 + σ,
        ⟨by linarith, by dsimp [σ]; linarith⟩, ?_⟩
      have := unitVecDeg_periodic (a₂ + 90 + σ)
      convert this using 1; ring
    · refine ⟨unitVecDeg (a₂ + 270 - σ), by simp, a₂ + 270 - σ, ⟨by dsimp [σ]; linarith, by linarith⟩, rfl⟩
    · refine ⟨unitVecDeg (a₂ + 360 + 2 * σ), by simp, a₂ + 360 + 2 * σ,
        ⟨by linarith, by linarith⟩, rfl⟩
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 η (by dsimp [σ, η]; linarith) (by dsimp [σ, η]; linarith)
        (by dsimp [σ, η]; linarith) s hs
      have hdist : |(s + 360 * (k : ℝ)) - (p₂ + 270)| < γ := by
        have ha2_dist : |(s + 360 * (k : ℝ)) - (a₂ + 270)| ≤ 5 * σ / 2 := by
          rw [abs_le]; dsimp [σ, η] at *; constructor <;> linarith
        have htri : |(s + 360 * (k : ℝ)) - (p₂ + 270)| ≤
            |(s + 360 * (k : ℝ)) - (a₂ + 270)| + |(a₂ + 270) - (p₂ + 270)| :=
          abs_sub_le _ _ _
        have hsub : |(a₂ + 270) - (p₂ + 270)| = |p₂ - a₂| := by
          rw [show (a₂ + 270) - (p₂ + 270) = -(p₂ - a₂) by ring, abs_neg]
        rw [hsub] at htri
        dsimp [σ] at ha2_dist; linarith
      have hmem : p + ((s + 360 * (k : ℝ)) - (p₂ + 270)) ∈ U := hUs_buf p hpUs _ hdist
      have hshift : p + ((s + 360 * (k : ℝ)) - (p₂ + 270)) = s + 180 * ((2 * k - t - 2 : ℤ) : ℝ) := by
        have hm2R : (m₂ : ℝ) = 2 * (t : ℝ) + 1 := by rw [ht]; push_cast; ring
        dsimp [p₂]; push_cast; rw [hm2R]; ring
      rw [hshift] at hmem
      exact (periodic_mod_180_mem hU_per (2 * k - t - 2)).mp hmem

set_option maxHeartbeats 800000 in
private lemma working_set_of_C1_C2
    {φ : ℝ} (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90)
    {U U_s : Set ℝ} {γ Δ β : ℝ}
    (hγ : 0 < γ) (hγ1 : γ < 1) (hΔ : 0 < Δ) (hΔ10 : Δ < 10)
    (hβ_eq : β = min (γ / 4) (Δ / 20))
    (hU_open : IsOpen U)
    (hU_per : ∀ θ : ℝ, θ + 180 ∈ U ↔ θ ∈ U)
    (hUs_buf : ∀ x ∈ U_s, ∀ t : ℝ, |t| < γ → x + t ∈ U)
    (hC1 : ∀ x : ℝ, ∃ a ∈ U_s, ∀ m : ℤ, ¬ (x ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ x + 2 * (90 - φ) + Δ))
    (hC2 : ∀ (c₁ c₂ c₃ l₁ l₂ l₃ : ℝ),
      l₁ ≤ (90 - φ) + 2 * β → l₂ ≤ (90 - φ) + 2 * β → l₃ ≤ (90 - φ) + 2 * β →
      (∀ a ∈ U_s,
        (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∨
        (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∨
        (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) →
      ∃ a ∈ U_s,
        ((∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∧
         (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂)) ∨
        ((∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∧
         (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) ∨
        ((∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃) ∧
         (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁)))
    (hC4 : ∀ (c₁ c₂ c₃ c₄ : ℝ),
      ∃ a ∈ U_s,
        (∀ m : ℤ, ¬ (c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + 8 * β)) ∧
        (∀ m : ℤ, ¬ (c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + 8 * β)) ∧
        (∀ m : ℤ, ¬ (c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + 8 * β)) ∧
        (∀ m : ℤ, ¬ (c₄ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₄ + 8 * β))) :
    IsWorkingSetGain φ (β / 4) U := by
  have hβpos : 0 < β := by rw [hβ_eq]; exact lt_min (by linarith) (by linarith)
  have hβγ : 4 * β ≤ γ := by rw [hβ_eq]; linarith [min_le_left (γ / 4) (Δ / 20)]
  have hβΔ : 20 * β ≤ Δ := by rw [hβ_eq]; linarith [min_le_right (γ / 4) (Δ / 20)]
  have hU_per360 : ∀ θ : ℝ, θ + 360 ∈ U ↔ θ ∈ U := fun θ => by
    have h := periodic_mod_180_mem hU_per (x := θ) 2
    have heq : θ + 180 * ((2 : ℤ) : ℝ) = θ + 360 := by norm_num
    rwa [heq] at h
  refine ⟨by linarith, by linarith, ⟨hU_open, hU_per360⟩, ?_⟩
  intro C hC hmin
  have harc : ∀ z : ↥(frontier C), ∃ ab : ℝ × ℝ,
      ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ 180 - φ ∧
      IsUnitNormal C z.1 ab.1 ∧ IsUnitNormal C z.1 ab.2 ∧
      openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1} := by
    intro z
    obtain ⟨a, b, hab, hlen, ha, hb, _, hill⟩ :=
      exists_normal_arc_of_minLightAngle hC (by linarith) hφ' hmin z.2
    exact ⟨(a, b), hab, hlen, ha, hb, hill⟩
  choose ab hab_le hab_len hab_a hab_b hab_ill using harc
  let aZ : ↥(frontier C) → ℝ := fun z => (ab z).1
  let bZ : ↥(frontier C) → ℝ := fun z => (ab z).2
  let lZ : ↥(frontier C) → ℝ := fun z => bZ z - aZ z
  let recSet : Set ↥(frontier C) := {z | 90 - 2 * β ≤ lZ z}
  have hrec_card : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ recSet → F.card ≤ 4 := by
    intro F hF
    have hsum := card_le_of_disjoint_openArcs F aZ lZ (L := 90 - 2 * β) (by linarith)
      (fun z hz => ⟨hF hz, by have := hab_len z; dsimp [lZ, aZ, bZ]; linarith⟩)
      (fun z₁ hz₁ z₂ hz₂ hne => by
        have h1 : 90 - 2 * β ≤ lZ z₁ := hF hz₁
        have h2 : 90 - 2 * β ≤ lZ z₂ := hF hz₂
        exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
          (fun h => hne (Subtype.ext h))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len z₁; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len z₂; dsimp [aZ, bZ]; linarith)
          (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
    by_contra! hgt
    have h5 : (5 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
    nlinarith
  have hrec_fin : recSet.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 5
    have := hrec_card F hFsub
    omega
  let recFin : Finset ↥(frontier C) := hrec_fin.toFinset
  have hrec_mem : ∀ z, z ∈ recFin ↔ 90 - 2 * β ≤ lZ z := fun z => hrec_fin.mem_toFinset
  have hrec_le4 : recFin.card ≤ 4 := hrec_card recFin (fun z hz => (hrec_mem z).mp hz)
  -- Helper: Case 1 (free cross at `a ∈ U_s` avoiding all `z ∈ recFin`)
  have hfree_cross : ∀ a ∈ U_s,
      (∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β)) →
      ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ ∀ s : ℝ, IsMissedStartGain L (β / 4) s → s ∈ U := by
    intro a haUs hav
    have hfour := four_ray_gap_and_missed
      (ψ₀ := a - 3 * β / 4) (ψ₁ := a + 90 + 3 * β / 4) (ψ₂ := a + 180 + β / 4) (ψ₃ := a + 270 - β / 4)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨_, ⟨hfour.1, hfour.2.1, ?_⟩, ?_⟩
    · intro x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ recFin
      · let δ : Fin 4 → ℝ := ![-3 * β / 4, 3 * β / 4, β / 4, -β / 4]
        have hδ : ∀ j : Fin 4, |δ j| < β := by
          intro j; fin_cases j <;> simp [δ, abs_lt] <;> constructor <;> linarith
        obtain ⟨j, hj⟩ := cross_hits_recorded_of_avoids (by have := hab_len z; dsimp [aZ, bZ]; linarith)
          hβpos (hav z hz) hδ
        have hmem : unitVecDeg (a + 90 * (j : ℝ) + δ j) ∈
            ({unitVecDeg (a - 3 * β / 4), unitVecDeg (a + 90 + 3 * β / 4),
              unitVecDeg (a + 180 + β / 4), unitVecDeg (a + 270 - β / 4)} : Finset (Euc 2)) := by
          fin_cases j <;> simp [δ] <;> ring_nf <;> simp
        exact ⟨_, hmem, (hab_ill z hj).2⟩
      · have hlt : lZ z < 90 - 2 * β := by
          have := mt (hrec_mem z).mpr hz; push Not at this; exact this
        obtain ⟨v, hvL, hvarc⟩ := hfour.2.2.1 (90 + 2 * β)
          (by linarith) (by linarith) (by linarith) (by linarith) (bZ z + 90)
        exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 (β / 4) (by linarith) (by linarith) (by linarith) s hs
      have hdist : |(s + 360 * (k : ℝ)) - a| < γ := by
        rw [abs_lt]; constructor <;> linarith
      have hmem : a + ((s + 360 * (k : ℝ)) - a) ∈ U := hUs_buf a haUs _ hdist
      rw [add_sub_cancel] at hmem
      have hmem' : s + 180 * ((2 * k : ℤ) : ℝ) ∈ U := by
        convert hmem using 1; push_cast; ring
      exact (periodic_mod_180_mem hU_per (2 * k)).mp hmem'
  -- Check if a free cross exists; otherwise `recFin` covers `U_s`
  by_cases hfree : ∃ a ∈ U_s, ∀ z ∈ recFin, ∀ m : ℤ,
      ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β)
  · obtain ⟨a, haUs, hav⟩ := hfree
    exact hfree_cross a haUs hav
  push Not at hfree
  -- Sort `recFin` into `Fin recFin.card`
  obtain ⟨e, a', ha', hmono, hq_ex⟩ := sort_disjoint_openArcs recFin aZ lZ
    (fun z hz => ⟨by have := (hrec_mem z).mp hz; linarith,
      by have := hab_len z; dsimp [lZ, aZ, bZ]; linarith⟩)
    (fun z₁ hz₁ z₂ hz₂ hne => by
      have h1 := (hrec_mem z₁).mp hz₁
      have h2 := (hrec_mem z₂).mp hz₂
      exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
        (fun h => hne (Subtype.ext h))
        (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len z₁; dsimp [aZ, bZ]; linarith)
        (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len z₂; dsimp [aZ, bZ]; linarith)
        (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
  -- Translate `hfree` to `a' i` and `w' i = lZ (e i) - 90`
  let w' : Fin recFin.card → ℝ := fun i => lZ (e i).1 - 90
  have hw'_lo : ∀ i, -2 * β ≤ w' i := fun i => by
    have := (hrec_mem (e i).1).mp (e i).2; dsimp [w']; linarith
  have hw'_hi : ∀ i, w' i ≤ 90 - φ := fun i => by
    have := hab_len (e i).1; dsimp [w', lZ, aZ, bZ]; linarith
  have hcov : ∀ a ∈ U_s, ∃ i : Fin recFin.card, ∃ m : ℤ,
      a' i - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ a' i + w' i + β := by
    intro a haUs
    obtain ⟨z, hz, m, hm1, hm2⟩ := hfree a haUs
    let i := e.symm ⟨z, hz⟩
    have hei : (e i).1 = z := by simp [i]
    obtain ⟨q, hq⟩ := hq_ex i
    refine ⟨i, m + 4 * q, ?_, ?_⟩
    · rw [hq, hei]; push_cast; linarith
    · rw [hq]; dsimp [w', lZ, aZ, bZ]; rw [hei]; push_cast; linarith
  -- Case split on `recFin.card ∈ {0, 1, 2, 3, 4}`
  rcases (show recFin.card = 0 ∨ recFin.card = 1 ∨ recFin.card = 2 ∨ recFin.card = 3 ∨ recFin.card = 4
      by omega) with hc0 | hc1 | hc2 | hc3 | hc4
  · obtain ⟨a, haUs, _⟩ := hC1 0
    obtain ⟨i, _⟩ := hcov a haUs
    have := i.isLt; omega
  · -- `k = 1`: single interval of length `w' 0 + 2β ≤ (90 - φ) + 2β ≤ 2(90 - φ) + Δ`, contradicts `hC1`
    let i0 : Fin recFin.card := ⟨0, by omega⟩
    obtain ⟨a, haUs, hav⟩ := hC1 (a' i0 - β)
    obtain ⟨i, m, hm1, hm2⟩ := hcov a haUs
    have hi : i = i0 := by ext; have := i.isLt; dsimp [i0]; omega
    rw [hi] at hm1 hm2
    exact (hav m ⟨hm1, by linarith [hw'_hi i0]⟩).elim
  · -- `k = 2`: use `hC2` with dummy empty 3rd interval to force overlap, then contradicts `hC1`
    let i0 : Fin recFin.card := ⟨0, by omega⟩
    let i1 : Fin recFin.card := ⟨1, by omega⟩
    have hcov2 : ∀ a ∈ U_s,
        (∃ m : ℤ, a' i0 - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ (a' i0 - β) + (w' i0 + 2 * β)) ∨
        (∃ m : ℤ, a' i1 - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ (a' i1 - β) + (w' i1 + 2 * β)) ∨
        (∃ m : ℤ, 0 ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ 0 + (-1)) := by
      intro a haUs
      obtain ⟨i, m, hm1, hm2⟩ := hcov a haUs
      have hi : i = i0 ∨ i = i1 := by
        have := i.isLt; rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
        · left; ext; exact h
        · right; ext; exact h
      rcases hi with rfl | rfl
      · left; exact ⟨m, hm1, by linarith⟩
      · right; left; exact ⟨m, hm1, by linarith⟩
    obtain ⟨p, hpUs, hinter⟩ := hC2 (a' i0 - β) (a' i1 - β) 0 (w' i0 + 2 * β) (w' i1 + 2 * β) (-1)
      (by linarith [hw'_hi i0]) (by linarith [hw'_hi i1]) (by linarith) hcov2
    have h01 : (∃ m : ℤ, a' i0 - β ≤ p + 90 * (m : ℝ) ∧ p + 90 * (m : ℝ) ≤ a' i0 + w' i0 + β) ∧
        (∃ m : ℤ, a' i1 - β ≤ p + 90 * (m : ℝ) ∧ p + 90 * (m : ℝ) ≤ a' i1 + w' i1 + β) := by
      rcases hinter with ⟨⟨m1, h11, h12⟩, ⟨m2, h21, h22⟩⟩ | ⟨_, ⟨m3, h31, h32⟩⟩ | ⟨⟨m3, h31, h32⟩, _⟩
      · exact ⟨⟨m1, h11, by linarith⟩, ⟨m2, h21, by linarith⟩⟩
      · linarith
      · linarith
    obtain ⟨⟨m1, h11, h12⟩, ⟨m2, h21, h22⟩⟩ := h01
    let c := min (a' i0 - β) (a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ))
    obtain ⟨a, haUs, hav⟩ := hC1 c
    obtain ⟨i, m, hm1, hm2⟩ := hcov a haUs
    have hi : i = i0 ∨ i = i1 := by
      have := i.isLt; rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · left; ext; exact h
      · right; ext; exact h
    have hp_eq : p + 90 * (m1 : ℝ) = (p + 90 * (m2 : ℝ)) + 90 * ((m1 - m2 : ℤ) : ℝ) := by
      push_cast; ring
    have hmax_le : max (a' i0 + w' i0 + β) (a' i1 + w' i1 + β + 90 * ((m1 - m2 : ℤ) : ℝ)) ≤
        c + 2 * (90 - φ) + Δ := by
      apply max_le
      · by_cases hc : a' i0 - β ≤ a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ)
        · rw [show c = a' i0 - β from min_eq_left hc]; linarith [hw'_hi i0]
        · rw [show c = a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ) from min_eq_right (le_of_not_ge hc)]
          linarith [hw'_hi i0, hw'_hi i1]
      · by_cases hc : a' i0 - β ≤ a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ)
        · rw [show c = a' i0 - β from min_eq_left hc]; linarith [hw'_hi i0, hw'_hi i1]
        · rw [show c = a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ) from min_eq_right (le_of_not_ge hc)]
          linarith [hw'_hi i1]
    rcases hi with rfl | rfl
    · exact (hav m ⟨(min_le_left _ _).trans hm1,
        hm2.trans ((le_max_left _ _).trans hmax_le)⟩).elim
    · refine (hav (m + (m1 - m2)) ⟨?_, ?_⟩).elim
      · have h1 : c ≤ a' i1 - β + 90 * ((m1 - m2 : ℤ) : ℝ) := min_le_right _ _
        push_cast; linarith
      · have h2 : a' i1 + w' i1 + β + 90 * ((m1 - m2 : ℤ) : ℝ) ≤ c + 2 * (90 - φ) + Δ :=
          (le_max_right _ _).trans hmax_le
        push_cast; linarith
  · -- `k = 3`: cyclic 3-arc configuration!
    have hord := disjoint_openArcDeg_ordered (by omega : 1 ≤ recFin.card) a' (fun i => lZ (e i).1)
      (fun i => by have := (hrec_mem (e i).1).mp (e i).2; linarith)
      (fun i => by have := hab_len (e i).1; dsimp [lZ, aZ, bZ]; linarith)
      (fun i => (ha' i).1) (fun i => (ha' i).2.1) hmono
      (fun i j hij => by
        rw [(ha' i).2.2, (ha' j).2.2]
        have h1 := (hrec_mem (e i).1).mp (e i).2
        have h2 := (hrec_mem (e j).1).mp (e j).2
        exact open_normal_arcs_disjoint (hC.frontier_subset (e i).1.2) (hC.frontier_subset (e j).1.2)
          (fun h => hij (e.injective (Subtype.ext (Subtype.ext h))))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len (e i).1; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len (e j).1; dsimp [aZ, bZ]; linarith)
          (hab_a (e i).1) (hab_b (e i).1) (hab_a (e j).1) (hab_b (e j).1))
    let i0 : Fin recFin.card := ⟨0, by omega⟩
    let i1 : Fin recFin.card := ⟨1, by omega⟩
    let i2 : Fin recFin.card := ⟨2, by omega⟩
    let A0 := a' i0; let A1 := a' i1; let A2 := a' i2
    let W0 := w' i0; let W1 := w' i1; let W2 := w' i2
    let G0 := A1 - (A0 + 90 + W0)
    let G1 := A2 - (A1 + 90 + W1)
    let G2 := (A0 + 360) - (A2 + 90 + W2)
    have hG0 : 0 ≤ G0 := by
      have := hord.1 i0 (by dsimp [i0]; omega); dsimp [G0, A0, A1, W0, i0, i1] at *; linarith
    have hG1 : 0 ≤ G1 := by
      have := hord.1 i1 (by dsimp [i1]; omega); dsimp [G1, A1, A2, W1, i1, i2] at *; linarith
    have hG2 : 0 ≤ G2 := by
      have := hord.2.1; dsimp [G2, A2, A0, W2]
      have hi2 : (⟨recFin.card - 1, by omega⟩ : Fin recFin.card) = i2 := by ext; dsimp [i2]; omega
      have hi0 : (⟨0, by omega⟩ : Fin recFin.card) = i0 := rfl
      rw [hi2, hi0] at this; linarith
    have hA1 : A1 = A0 + 90 + W0 + G0 := by dsimp [G0]; ring
    have hA2 : A2 = A1 + 90 + W1 + G1 := by dsimp [G1]; ring
    have hA0_360 : A0 + 360 = A2 + 90 + W2 + G2 := by dsimp [G2]; ring
    have hWG_sum : (W0 + G0) + (W1 + G1) + (W2 + G2) = 90 := by dsimp [G0, G1, G2]; ring
    have h3_idx : ∀ i : Fin recFin.card, i = i0 ∨ i = i1 ∨ i = i2 := by
      intro i; have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
      · left; ext; exact h
      · right; left; ext; exact h
      · right; right; ext; exact h
    -- Gap lower bounds from `hC1`
    have hgap_bound : ∀ (X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ : ℝ),
        X₁ = X₀ + 90 + Y₀ + Z₀ → X₂ = X₁ + 90 + Y₁ + Z₁ →
        (Y₀ + Z₀) + (Y₁ + Z₁) + (Y₂ + Z₂) = 90 →
        0 ≤ Z₀ → 0 ≤ Z₁ → 0 ≤ Z₂ →
        -2 * β ≤ Y₀ → -2 * β ≤ Y₁ → -2 * β ≤ Y₂ →
        Y₀ ≤ 90 - φ → Y₁ ≤ 90 - φ → Y₂ ≤ 90 - φ →
        (∀ a ∈ U_s,
          (∃ m : ℤ, X₀ - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ X₀ + Y₀ + β) ∨
          (∃ m : ℤ, X₁ - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ X₁ + Y₁ + β) ∨
          (∃ m : ℤ, X₂ - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ X₂ + Y₂ + β)) →
        Δ - 10 * β < Z₁ + Y₂ + Z₂ := by
      intro X₀ X₁ X₂ Y₀ Y₁ Y₂ Z₀ Z₁ Z₂ hX₁ hX₂ hS hZ0 hZ1 hZ2 hY0l hY1l hY2l hY0h hY1h hY2h hc
      by_contra! hle
      obtain ⟨a, haUs, hav⟩ := hC1 (X₁ - 5 * β)
      rcases hc a haUs with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
      · -- `X₀ + 180 = X₁ + Y₁ + Z₁ + Y₂ + Z₂`
        refine (hav (m + 2) ⟨?_, ?_⟩).elim <;> push_cast <;> linarith
      · refine (hav m ⟨?_, ?_⟩).elim <;> linarith
      · refine (hav (m - 1) ⟨?_, ?_⟩).elim <;> push_cast <;> linarith
    have hcov3 : ∀ a ∈ U_s,
        (∃ m : ℤ, A0 - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ A0 + W0 + β) ∨
        (∃ m : ℤ, A1 - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ A1 + W1 + β) ∨
        (∃ m : ℤ, A2 - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ A2 + W2 + β) := by
      intro a haUs
      obtain ⟨i, m, hm1, hm2⟩ := hcov a haUs
      rcases h3_idx i with rfl | rfl | rfl
      · exact Or.inl ⟨m, hm1, hm2⟩
      · exact Or.inr (Or.inl ⟨m, hm1, hm2⟩)
      · exact Or.inr (Or.inr ⟨m, hm1, hm2⟩)
    have hgap12 : Δ - 10 * β < G1 + W2 + G2 :=
      hgap_bound A0 A1 A2 W0 W1 W2 G0 G1 G2 hA1 hA2 hWG_sum hG0 hG1 hG2
        (hw'_lo i0) (hw'_lo i1) (hw'_lo i2) (hw'_hi i0) (hw'_hi i1) (hw'_hi i2) hcov3
    have hgap20 : Δ - 10 * β < G2 + W0 + G0 :=
      hgap_bound A1 A2 (A0 + 360) W1 W2 W0 G1 G2 G0 hA2 hA0_360 (by linarith) hG1 hG2 hG0
        (hw'_lo i1) (hw'_lo i2) (hw'_lo i0) (hw'_hi i1) (hw'_hi i2) (hw'_hi i0)
        (fun a haUs => by
          rcases hcov3 a haUs with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
          · exact Or.inr (Or.inr ⟨m + 4, by push_cast; linarith, by push_cast; linarith⟩)
          · exact Or.inl ⟨m, hm1, hm2⟩
          · exact Or.inr (Or.inl ⟨m, hm1, hm2⟩))
    have hgap01 : Δ - 10 * β < G0 + W1 + G1 :=
      hgap_bound A2 (A0 + 360) (A1 + 360) W2 W0 W1 G2 G0 G1 hA0_360 (by linarith) (by linarith) hG2 hG0 hG1
        (hw'_lo i2) (hw'_lo i0) (hw'_lo i1) (hw'_hi i2) (hw'_hi i0) (hw'_hi i1)
        (fun a haUs => by
          rcases hcov3 a haUs with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
          · exact Or.inr (Or.inl ⟨m + 4, by push_cast; linarith, by push_cast; linarith⟩)
          · exact Or.inr (Or.inr ⟨m + 4, by push_cast; linarith, by push_cast; linarith⟩)
          · exact Or.inl ⟨m, hm1, hm2⟩)
    obtain ⟨p, hpUs, hp_inter⟩ := hC2 (A0 - β) (A1 - β) (A2 - β) (W0 + 2 * β) (W1 + 2 * β) (W2 + 2 * β)
      (by linarith [hw'_hi i0]) (by linarith [hw'_hi i1]) (by linarith [hw'_hi i2])
      (fun a haUs => by
        rcases hcov3 a haUs with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
        · exact Or.inl ⟨m, hm1, by linarith⟩
        · exact Or.inr (Or.inl ⟨m, hm1, by linarith⟩)
        · exact Or.inr (Or.inr ⟨m, hm1, by linarith⟩))
    -- Helper to turn the 3-arc illumination certificate into full illumination of `C`
    have hfinish : ∀ (L : Finset (Euc 2)),
        L.card ≤ 4 → (∀ v ∈ L, ‖v‖ = 1) →
        (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) →
        (∃ v ∈ L, v ∈ openArcDeg (A0 + 90 + W0 + 90) (90 - W0)) →
        (∃ v ∈ L, v ∈ openArcDeg (A1 + 90 + W1 + 90) (90 - W1)) →
        (∃ v ∈ L, v ∈ openArcDeg (A2 + 90 + W2 + 90) (90 - W2)) →
        (∀ s : ℝ, IsMissedStartGain L (β / 4) s → s ∈ U) →
        ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ ∀ s : ℝ, IsMissedStartGain L (β / 4) s → s ∈ U := by
      intro L hLc hLu hLgap hL0 hL1 hL2 hLmiss
      have hill_i : ∀ i : Fin recFin.card,
          (∃ v ∈ L, v ∈ openArcDeg (a' i + 90 + w' i + 90) (90 - w' i)) →
          ∃ v ∈ L, Illuminates C v (e i).1.1 := by
        intro i ⟨v, hvL, hvarc⟩
        obtain ⟨q, hq⟩ := hq_ex i
        have harc_eq : openArcDeg (a' i + 90 + w' i + 90) (90 - w' i) =
            openArcDeg (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) := by
          have := openArcDeg_shift (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) q
          have h1 : a' i + 90 + w' i + 90 = bZ (e i).1 + 90 + 360 * (q : ℝ) := by
            rw [hq]; dsimp [w', lZ, aZ, bZ]; ring
          have h2 : 90 - w' i = 180 - (bZ (e i).1 - aZ (e i).1) := by
            dsimp [w', lZ, aZ, bZ]; ring
          rw [h1, h2]; exact this
        rw [harc_eq] at hvarc
        exact ⟨v, hvL, (hab_ill (e i).1 hvarc).2⟩
      refine ⟨L, ⟨hLc, hLu, ?_⟩, hLmiss⟩
      intro x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ recFin
      · let i := e.symm ⟨z, hz⟩
        have hei : (e i).1 = z := by simp [i]
        rw [show x = (e i).1.1 by rw [hei]]
        rcases h3_idx i with hi | hi | hi
        · rw [hi]; exact hill_i i0 hL0
        · rw [hi]; exact hill_i i1 hL1
        · rw [hi]; exact hill_i i2 hL2
      · have hlt : lZ z < 90 - 2 * β := by
          have := mt (hrec_mem z).mpr hz; push Not at this; exact this
        obtain ⟨v, hvL, hvarc⟩ := hLgap (bZ z + 90)
        exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
    rcases hp_inter with ⟨⟨m0, h01, h02⟩, ⟨m1, h11, h12⟩⟩ |
        ⟨⟨m1, h11, h12⟩, ⟨m2, h21, h22⟩⟩ | ⟨⟨m2, h21, h22⟩, ⟨m0, h01, h02⟩⟩
    · obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
        junction_three_arcs_works (C := C) hφ hφ' hγ hγ1 hΔ hΔ10 hβ_eq hU_per hUs_buf
          hA1 hA2 hWG_sum hG0 hG1 hG2 (hw'_hi i0) (hw'_hi i1) hgap20 hgap01 hgap12
          hpUs ⟨m0, h01, by linarith⟩ ⟨m1, h11, by linarith⟩
      exact hfinish L hLc hLu hLg hL0 hL1 hL2 hLm
    · obtain ⟨L, hLc, hLu, hLg, hL1, hL2, hL0', hLm⟩ :=
        junction_three_arcs_works (C := C) hφ hφ' hγ hγ1 hΔ hΔ10 hβ_eq hU_per hUs_buf
          hA2 hA0_360 (by linarith) hG1 hG2 hG0 (hw'_hi i1) (hw'_hi i2) hgap01 hgap12 hgap20
          hpUs ⟨m1, h11, by linarith⟩ ⟨m2, h21, by linarith⟩
      have hL0 : ∃ v ∈ L, v ∈ openArcDeg (A0 + 90 + W0 + 90) (90 - W0) := by
        obtain ⟨v, hvL, hv⟩ := hL0'
        have hsh : openArcDeg (A0 + 360 + 90 + W0 + 90) (90 - W0) =
            openArcDeg (A0 + 90 + W0 + 90) (90 - W0) := by
          have := openArcDeg_shift (A0 + 90 + W0 + 90) (90 - W0) 1
          convert this using 1; push_cast; ring
        rw [hsh] at hv; exact ⟨v, hvL, hv⟩
      exact hfinish L hLc hLu hLg hL0 hL1 hL2 hLm
    · obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
        junction_three_arcs_works (C := C) hφ hφ' hγ hγ1 hΔ hΔ10 hβ_eq hU_per hUs_buf
          hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0) (by linarith)
          hG2 hG0 hG1 (hw'_hi i2) (hw'_hi i0) hgap12 hgap20 hgap01
          hpUs ⟨m2, h21, by linarith⟩ ⟨m0 + 4, by push_cast; linarith, by push_cast; linarith⟩
      have hL0 : ∃ v ∈ L, v ∈ openArcDeg (A0 + 90 + W0 + 90) (90 - W0) := by
        obtain ⟨v, hvL, hv⟩ := hL0'
        have hsh : openArcDeg (A0 + 360 + 90 + W0 + 90) (90 - W0) =
            openArcDeg (A0 + 90 + W0 + 90) (90 - W0) := by
          have := openArcDeg_shift (A0 + 90 + W0 + 90) (90 - W0) 1
          convert this using 1; push_cast; ring
        rw [hsh] at hv; exact ⟨v, hvL, hv⟩
      have hL1 : ∃ v ∈ L, v ∈ openArcDeg (A1 + 90 + W1 + 90) (90 - W1) := by
        obtain ⟨v, hvL, hv⟩ := hL1'
        have hsh : openArcDeg (A1 + 360 + 90 + W1 + 90) (90 - W1) =
            openArcDeg (A1 + 90 + W1 + 90) (90 - W1) := by
          have := openArcDeg_shift (A1 + 90 + W1 + 90) (90 - W1) 1
          convert this using 1; push_cast; ring
        rw [hsh] at hv; exact ⟨v, hvL, hv⟩
      exact hfinish L hLc hLu hLg hL0 hL1 hL2 hLm
  · -- `k = 4`: each `w' i ≤ 6 * β`, contradicts `hC4`!
    have hord := disjoint_openArcDeg_ordered (by omega : 1 ≤ recFin.card) a' (fun i => lZ (e i).1)
      (fun i => by have := (hrec_mem (e i).1).mp (e i).2; linarith)
      (fun i => by have := hab_len (e i).1; dsimp [lZ, aZ, bZ]; linarith)
      (fun i => (ha' i).1) (fun i => (ha' i).2.1) hmono
      (fun i j hij => by
        rw [(ha' i).2.2, (ha' j).2.2]
        have h1 := (hrec_mem (e i).1).mp (e i).2
        have h2 := (hrec_mem (e j).1).mp (e j).2
        exact open_normal_arcs_disjoint (hC.frontier_subset (e i).1.2) (hC.frontier_subset (e j).1.2)
          (fun h => hij (e.injective (Subtype.ext (Subtype.ext h))))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len (e i).1; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len (e j).1; dsimp [aZ, bZ]; linarith)
          (hab_a (e i).1) (hab_b (e i).1) (hab_a (e j).1) (hab_b (e j).1))
    let i0 : Fin recFin.card := ⟨0, by omega⟩
    let i1 : Fin recFin.card := ⟨1, by omega⟩
    let i2 : Fin recFin.card := ⟨2, by omega⟩
    let i3 : Fin recFin.card := ⟨3, by omega⟩
    have h4_idx : ∀ i : Fin recFin.card, i = i0 ∨ i = i1 ∨ i = i2 ∨ i = i3 := by
      intro i; have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
      · left; ext; exact h
      · right; left; ext; exact h
      · right; right; left; ext; exact h
      · right; right; right; ext; exact h
    have hsum4 : w' i0 + w' i1 + w' i2 + w' i3 ≤ 0 := by
      have huniv : (Finset.univ : Finset (Fin recFin.card)) = {i0, i1, i2, i3} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact h4_idx i
      have hs := hord.2.2
      rw [huniv] at hs
      have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
      have hne02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
      have hne03 : i0 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i0, i3] at this; omega
      have hne12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hne13 : i1 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i1, i3] at this; omega
      have hne23 : i2 ≠ i3 := fun h => by have := congrArg Fin.val h; dsimp [i2, i3] at this; omega
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02, hne03,
        hne12, hne13, hne23, or_self, not_false_eq_true, Finset.sum_singleton] at hs
      dsimp [w']; linarith
    obtain ⟨a, haUs, ha0, ha1, ha2, ha3⟩ := hC4 (a' i0 - β) (a' i1 - β) (a' i2 - β) (a' i3 - β)
    obtain ⟨i, m, hm1, hm2⟩ := hcov a haUs
    rcases h4_idx i with rfl | rfl | rfl | rfl
    · exact (ha0 m ⟨hm1, by linarith [hw'_lo i1, hw'_lo i2, hw'_lo i3]⟩).elim
    · exact (ha1 m ⟨hm1, by linarith [hw'_lo i0, hw'_lo i2, hw'_lo i3]⟩).elim
    · exact (ha2 m ⟨hm1, by linarith [hw'_lo i0, hw'_lo i1, hw'_lo i3]⟩).elim
    · exact (ha3 m ⟨hm1, by linarith [hw'_lo i0, hw'_lo i1, hw'_lo i2]⟩).elim

/-! ### Helper lemmas for verifying (C1), (C2), (C4) on periodic open sets -/

private def period180 (S : Set ℝ) : Set ℝ :=
  {x : ℝ | ∃ m : ℤ, x + 180 * (m : ℝ) ∈ S}

private lemma isOpen_period180 {S : Set ℝ} (hS : IsOpen S) : IsOpen (period180 S) := by
  have heq : period180 S = ⋃ m : ℤ, (fun x : ℝ => x + 180 * (m : ℝ)) ⁻¹' S := by
    ext x; simp [period180]
  rw [heq]
  exact isOpen_iUnion fun m => hS.preimage (continuous_id.add continuous_const)

private lemma period180_per (S : Set ℝ) (θ : ℝ) : θ + 180 ∈ period180 S ↔ θ ∈ period180 S := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m + 1, by push_cast; convert hm using 1; ring⟩
  · rintro ⟨m, hm⟩; exact ⟨m - 1, by push_cast; convert hm using 1; ring⟩

private lemma disjoint_period180_of_Ioo {S₁ S₂ : Set ℝ}
    (h1 : S₁ ⊆ Set.Ioo 0 180) (h2 : S₂ ⊆ Set.Ioo 0 180) (hd : Disjoint S₁ S₂) :
    Disjoint (period180 S₁) (period180 S₂) := by
  rw [Set.disjoint_left]
  rintro x ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩
  have hb1 := h1 hm₁
  have hb2 := h2 hm₂
  have hm_eq : m₁ = m₂ := by
    have hlt1 : -1 < ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith [hb1.1, hb2.2]
    have hlt2 : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by push_cast; linarith [hb1.2, hb2.1]
    have h1' : (-1 : ℤ) < m₁ - m₂ := by exact_mod_cast hlt1
    have h2' : m₁ - m₂ < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  rw [hm_eq] at hm₁
  exact Set.disjoint_left.mp hd hm₁ hm₂

private def mod90Closed (c l : ℝ) : Set ℝ :=
  {x : ℝ | ∃ m : ℤ, c ≤ x + 90 * (m : ℝ) ∧ x + 90 * (m : ℝ) ≤ c + l}

private lemma isClosed_mod90Closed (c l : ℝ) : IsClosed (mod90Closed c l) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  -- Only finitely many integers `m` can have `x + 90*m` near `[c, c + l]`
  -- Explicitly: pick `r` smaller than the distance from `x` to every `[c - 90*m, c + l - 90*m]`
  let q : ℤ := ⌊(c - x) / 90⌋
  -- Check `m = q, q + 1`? Better: shift `x` modulo `90`!
  -- Any `m` with `c - 90 ≤ x + 90*m ≤ c + l + 90` lies in a finite `Finset.Icc`
  let lo : ℤ := ⌊(c - 90 - x) / 90⌋ - 1
  let hi : ℤ := ⌈(c + l + 90 - x) / 90⌉ + 1
  let F : Finset ℤ := Finset.Icc lo hi
  have hcomp : ∀ m : ℤ, x ∉ Set.Icc (c - 90 * (m : ℝ)) (c + l - 90 * (m : ℝ)) := by
    intro m hm; exact hx ⟨m, by linarith [hm.1], by linarith [hm.2]⟩
  have hdist : ∀ m : ℤ, ∃ r : ℝ, 0 < r ∧
      Disjoint (Metric.ball x r) (Set.Icc (c - 90 * (m : ℝ)) (c + l - 90 * (m : ℝ))) := by
    intro m
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_Icc.isOpen_compl x (hcomp m)
    exact ⟨r, hr, Set.disjoint_left.mpr fun y hy => hball hy⟩
  choose r hr hdisj using hdist
  let R := min 1 (if hne : F.Nonempty then F.inf' hne r else 1)
  have hRpos : 0 < R := by
    dsimp [R]; apply lt_min one_pos; split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun m _ => hr m
    · exact one_pos
  refine ⟨R, hRpos, fun y hy ⟨m, hm1, hm2⟩ => ?_⟩
  have hyx : |y - x| < 1 := by
    have : dist y x < R := Metric.mem_ball.mp hy
    rw [Real.dist_eq] at this
    exact this.trans_le (min_le_left _ _)
  rw [abs_lt] at hyx
  have hmF : m ∈ F := by
    rw [Finset.mem_Icc]; constructor
    · have h1 : (c - 90 - x) / 90 < (m : ℝ) := by linarith
      have h2 : (lo : ℝ) < (m : ℝ) := by
        dsimp [lo]; push_cast; linarith [Int.floor_le ((c - 90 - x) / 90)]
      have h3 : lo < m := by exact_mod_cast h2
      omega
    · have h1 : (m : ℝ) < (c + l + 90 - x) / 90 := by linarith
      have h2 : (m : ℝ) < (hi : ℝ) := by
        dsimp [hi]; push_cast; linarith [Int.le_ceil ((c + l + 90 - x) / 90)]
      have h3 : m < hi := by exact_mod_cast h2
      omega
  have hneF : F.Nonempty := ⟨m, hmF⟩
  have hRle : R ≤ r m := (min_le_right _ _).trans (by rw [dif_pos hneF]; exact Finset.inf'_le r hmF)
  have hyball : y ∈ Metric.ball x (r m) := Metric.ball_subset_ball hRle hy
  exact Set.disjoint_left.mp (hdisj m) hyball ⟨by linarith, by linarith⟩

private lemma Ioo_subset_mod90Closed_single {u v c l : ℝ}
    (huv : u < v) (hl : l < 90) (hsub : Set.Ioo u v ⊆ mod90Closed c l) :
    ∃ m : ℤ, c ≤ u + 90 * (m : ℝ) ∧ v + 90 * (m : ℝ) ≤ c + l := by
  let x₀ := (u + v) / 2
  have hx₀ : x₀ ∈ Set.Ioo u v := ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  obtain ⟨m, hm1, hm2⟩ := hsub hx₀
  dsimp [x₀] at hm1 hm2
  refine ⟨m, ?_, ?_⟩
  · by_contra! hlt
    let y := max ((u + (c - 90 * (m : ℝ))) / 2) ((c - 90 * (m : ℝ)) - (90 - l) / 2)
    have hy_Ioo : y ∈ Set.Ioo u v := by
      refine ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith)⟩
    obtain ⟨m', hm'1, hm'2⟩ := hsub hy_Ioo
    have hy_lt : y < c - 90 * (m : ℝ) := max_lt (by linarith) (by linarith)
    have hy_gt : c - 90 * (m : ℝ) - (90 - l) < y :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hdiff1 : (0 : ℝ) < ((m' - m : ℤ) : ℝ) := by push_cast; linarith
    have hdiff2 : ((m' - m : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h1 : (0 : ℤ) < m' - m := by exact_mod_cast hdiff1
    have h2 : m' - m < (1 : ℤ) := by exact_mod_cast hdiff2
    omega
  · by_contra! hgt
    let y := min ((v + (c + l - 90 * (m : ℝ))) / 2) ((c + l - 90 * (m : ℝ)) + (90 - l) / 2)
    have hy_Ioo : y ∈ Set.Ioo u v := by
      refine ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩
    obtain ⟨m', hm'1, hm'2⟩ := hsub hy_Ioo
    have hy_gt : c + l - 90 * (m : ℝ) < y := lt_min (by linarith) (by linarith)
    have hy_lt : y < c + l - 90 * (m : ℝ) + (90 - l) :=
      (min_le_right _ _).trans_lt (by linarith)
    have hdiff1 : (-1 : ℝ) < ((m' - m : ℤ) : ℝ) := by push_cast; linarith
    have hdiff2 : ((m' - m : ℤ) : ℝ) < 0 := by push_cast; linarith
    have h1 : (-1 : ℤ) < m' - m := by exact_mod_cast hdiff1
    have h2 : m' - m < (0 : ℤ) := by exact_mod_cast hdiff2
    omega

private lemma Ioo_disjoint_two_closed {u v : ℝ} {F₁ F₂ : Set ℝ}
    (hF1 : IsClosed F₁) (hF2 : IsClosed F₂)
    (hcov : Set.Ioo u v ⊆ F₁ ∪ F₂)
    (hd : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ F₁ ∧ x ∈ F₂)) :
    Set.Ioo u v ⊆ F₁ ∨ Set.Ioo u v ⊆ F₂ := by
  by_contra h
  rw [not_or, Set.not_subset, Set.not_subset] at h
  obtain ⟨⟨x₁, hx₁I, hx₁⟩, ⟨x₂, hx₂I, hx₂⟩⟩ := h
  have hpre : IsPreconnected (Set.Ioo u v) := isPreconnected_Ioo
  have hsub : Set.Ioo u v ⊆ F₁ᶜ ∪ F₂ᶜ := by
    intro x hx
    by_cases hx1 : x ∈ F₁
    · right; intro hx2; exact hd x hx ⟨hx1, hx2⟩
    · left; exact hx1
  obtain ⟨z, hzI, hz1, hz2⟩ :=
    hpre F₁ᶜ F₂ᶜ hF1.isOpen_compl hF2.isOpen_compl hsub ⟨x₁, hx₁I, hx₁⟩ ⟨x₂, hx₂I, hx₂⟩
  rcases hcov hzI with h1 | h2
  · exact hz1 h1
  · exact hz2 h2

private lemma Ioo_disjoint_three_closed {u v : ℝ} {K₁ K₂ K₃ : Set ℝ}
    (hK1 : IsClosed K₁) (hK2 : IsClosed K₂) (hK3 : IsClosed K₃)
    (hcov : Set.Ioo u v ⊆ K₁ ∪ K₂ ∪ K₃)
    (hd12 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ K₁ ∧ x ∈ K₂))
    (hd23 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ K₂ ∧ x ∈ K₃))
    (hd31 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ K₃ ∧ x ∈ K₁)) :
    Set.Ioo u v ⊆ K₁ ∨ Set.Ioo u v ⊆ K₂ ∨ Set.Ioo u v ⊆ K₃ := by
  have hcov1 : Set.Ioo u v ⊆ K₁ ∪ (K₂ ∪ K₃) := by
    intro x hx; rcases hcov hx with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hd1 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ K₁ ∧ x ∈ K₂ ∪ K₃) := by
    rintro x hx ⟨h1, h2 | h3⟩
    · exact hd12 x hx ⟨h1, h2⟩
    · exact hd31 x hx ⟨h3, h1⟩
  rcases Ioo_disjoint_two_closed hK1 (hK2.union hK3) hcov1 hd1 with hsub1 | hsub23
  · exact Or.inl hsub1
  · exact Or.inr (Ioo_disjoint_two_closed hK2 hK3 hsub23 hd23)

private lemma C2_of_single_Ioo {U_s : Set ℝ} {u v r_eff : ℝ}
    (huv : u < v) (hsub : Set.Ioo u v ⊆ U_s) (hlen : r_eff < v - u) (hr90 : r_eff < 90)
    (c₁ c₂ c₃ l₁ l₂ l₃ : ℝ) (hl₁ : l₁ ≤ r_eff) (hl₂ : l₂ ≤ r_eff) (hl₃ : l₃ ≤ r_eff)
    (hcov : ∀ a ∈ U_s, a ∈ mod90Closed c₁ l₁ ∨ a ∈ mod90Closed c₂ l₂ ∨ a ∈ mod90Closed c₃ l₃) :
    ∃ a ∈ U_s,
      (a ∈ mod90Closed c₁ l₁ ∧ a ∈ mod90Closed c₂ l₂) ∨
      (a ∈ mod90Closed c₂ l₂ ∧ a ∈ mod90Closed c₃ l₃) ∨
      (a ∈ mod90Closed c₃ l₃ ∧ a ∈ mod90Closed c₁ l₁) := by
  by_contra! hno
  have hcovI : Set.Ioo u v ⊆ mod90Closed c₁ l₁ ∪ mod90Closed c₂ l₂ ∪ mod90Closed c₃ l₃ := by
    intro x hx
    rcases hcov x (hsub hx) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hd12 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ mod90Closed c₁ l₁ ∧ x ∈ mod90Closed c₂ l₂) :=
    fun x hx ⟨h1, h2⟩ => (hno x (hsub hx)).1 h1 h2
  have hd23 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ mod90Closed c₂ l₂ ∧ x ∈ mod90Closed c₃ l₃) :=
    fun x hx ⟨h2, h3⟩ => (hno x (hsub hx)).2.1 h2 h3
  have hd31 : ∀ x ∈ Set.Ioo u v, ¬ (x ∈ mod90Closed c₃ l₃ ∧ x ∈ mod90Closed c₁ l₁) :=
    fun x hx ⟨h3, h1⟩ => (hno x (hsub hx)).2.2 h3 h1
  rcases Ioo_disjoint_three_closed (isClosed_mod90Closed c₁ l₁) (isClosed_mod90Closed c₂ l₂)
      (isClosed_mod90Closed c₃ l₃) hcovI hd12 hd23 hd31 with h1 | h2 | h3
  · obtain ⟨m, hm1, hm2⟩ := Ioo_subset_mod90Closed_single huv (hl₁.trans_lt hr90) h1; linarith
  · obtain ⟨m, hm1, hm2⟩ := Ioo_subset_mod90Closed_single huv (hl₂.trans_lt hr90) h2; linarith
  · obtain ⟨m, hm1, hm2⟩ := Ioo_subset_mod90Closed_single huv (hl₃.trans_lt hr90) h3; linarith

private lemma uniform_grid_C1_C4 {M : ℕ} (hM : 5 ≤ M) {U_s : Set ℝ}
    {base : ℝ} (g : Fin M → ℝ) (hg_mem : ∀ j, g j ∈ U_s)
    (hg_mod : ∀ j : Fin M, ∃ k : ℤ, g j + 90 * (k : ℝ) = base + (90 / (M : ℝ)) * (j.val : ℝ)) :
    (∀ (x L : ℝ), L < 90 - 90 / (M : ℝ) →
      ∃ a ∈ U_s, ∀ m : ℤ, ¬ (x ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ x + L)) ∧
    (∀ (w : ℝ), 0 ≤ w → w < 90 / (M : ℝ) → ∀ c₁ c₂ c₃ c₄ : ℝ,
      ∃ a ∈ U_s,
        (∀ m : ℤ, ¬ (c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + w)) ∧
        (∀ m : ℤ, ¬ (c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + w)) ∧
        (∀ m : ℤ, ¬ (c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + w)) ∧
        (∀ m : ℤ, ¬ (c₄ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₄ + w))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  let step : ℝ := 90 / (M : ℝ)
  have hstep_pos : 0 < step := by dsimp [step]; positivity
  have hstep_M : step * (M : ℝ) = 90 := div_mul_cancel₀ 90 hMpos.ne'
  constructor
  · intro x L hL
    let q : ℤ := ⌊(x + L - base) / step⌋ + 1
    have hq1 : x + L < base + step * (q : ℝ) := by
      have := Int.lt_floor_add_one ((x + L - base) / step)
      have hmul := mul_lt_mul_of_pos_left this hstep_pos
      rw [mul_div_cancel₀ _ hstep_pos.ne'] at hmul
      dsimp [q]; push_cast; linarith
    have hq2 : base + step * (q : ℝ) < x + 90 := by
      have := Int.floor_le ((x + L - base) / step)
      have hmul := mul_le_mul_of_nonneg_left this hstep_pos.le
      rw [mul_div_cancel₀ _ hstep_pos.ne'] at hmul
      dsimp [q]; push_cast; linarith
    let r : ℤ := q % (M : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg q (by omega)
    have hrM : r < (M : ℤ) := Int.emod_lt_of_pos q (by omega)
    let j : Fin M := ⟨r.toNat, by omega⟩
    have hj_cast : ((j.val : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    let t : ℤ := q / (M : ℤ)
    have hdiv : q = (M : ℤ) * t + ((j.val : ℕ) : ℤ) := by
      rw [hj_cast]; dsimp [t, r]; linarith [Int.emod_add_mul_ediv q (M : ℤ)]
    have hdivR : (q : ℝ) = (M : ℝ) * (t : ℝ) + (j.val : ℝ) := by exact_mod_cast hdiv
    obtain ⟨k, hk⟩ := hg_mod j
    refine ⟨g j, hg_mem j, fun m ⟨hm1, hm2⟩ => ?_⟩
    have hpt : base + step * (q : ℝ) = g j + 90 * ((k + t : ℤ) : ℝ) := by
      rw [hdivR, mul_add, ← mul_assoc, hstep_M]; push_cast; linarith
    push_cast at hpt
    have hlt1 : (0 : ℝ) < ((k + t - m : ℤ) : ℝ) := by push_cast; linarith
    have hlt2 : ((k + t - m : ℤ) : ℝ) < 1 := by push_cast; linarith
    have h1 : (0 : ℤ) < k + t - m := by exact_mod_cast hlt1
    have h2 : k + t - m < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  · intro w hw0 hw c₁ c₂ c₃ c₄
    have hcard_one : ∀ c : ℝ, (Finset.univ.filter fun j : Fin M => g j ∈ mod90Closed c w).card ≤ 1 := by
      intro c
      refine Finset.card_le_one.mpr ?_
      intro j₁ hj₁ j₂ hj₂
      obtain ⟨m₁, h11, h12⟩ := (Finset.mem_filter.mp hj₁).2
      obtain ⟨m₂, h21, h22⟩ := (Finset.mem_filter.mp hj₂).2
      obtain ⟨k₁, hk₁⟩ := hg_mod j₁
      obtain ⟨k₂, hk₂⟩ := hg_mod j₂
      let T : ℤ := (m₁ - k₁) - (m₂ - k₂)
      let D : ℤ := ((j₁.val : ℤ) - (j₂.val : ℤ)) + (M : ℤ) * T
      have hDR : step * (D : ℝ) = (g j₁ + 90 * (m₁ : ℝ)) - (g j₂ + 90 * (m₂ : ℝ)) := by
        dsimp [D, T]; push_cast
        have hmul : step * ((M : ℝ) * (((m₁ : ℝ) - (k₁ : ℝ)) - ((m₂ : ℝ) - (k₂ : ℝ)))) =
            90 * (((m₁ : ℝ) - (k₁ : ℝ)) - ((m₂ : ℝ) - (k₂ : ℝ))) := by
          rw [← mul_assoc, hstep_M]
        rw [mul_add, hmul, mul_sub]
        linarith
      have hDabs : |step * (D : ℝ)| < step := by
        rw [hDR, abs_lt]; constructor <;> linarith
      have hD0 : D = 0 := by
        rw [abs_mul, abs_of_pos hstep_pos] at hDabs
        have h1 : |(D : ℝ)| < 1 := by nlinarith
        rw [abs_lt] at h1
        have hlo : (-1 : ℤ) < D := by exact_mod_cast h1.1
        have hhi : D < (1 : ℤ) := by exact_mod_cast h1.2
        omega
      have h1lt : (j₁.val : ℤ) < (M : ℤ) := by exact_mod_cast j₁.isLt
      have h2lt : (j₂.val : ℤ) < (M : ℤ) := by exact_mod_cast j₂.isLt
      have hT0 : T = 0 := by
        by_contra hT
        rcases lt_or_gt_of_ne hT with hlt | hgt
        · have : (M : ℤ) * T ≤ -(M : ℤ) := by nlinarith
          dsimp [D] at hD0; omega
        · have : (M : ℤ) ≤ (M : ℤ) * T := by nlinarith
          dsimp [D] at hD0; omega
      have hjeq : (j₁.val : ℤ) = (j₂.val : ℤ) := by dsimp [D] at hD0; rw [hT0] at hD0; omega
      ext; exact_mod_cast hjeq
    let bad := (Finset.univ.filter fun j : Fin M => g j ∈ mod90Closed c₁ w) ∪
               (Finset.univ.filter fun j : Fin M => g j ∈ mod90Closed c₂ w) ∪
               (Finset.univ.filter fun j : Fin M => g j ∈ mod90Closed c₃ w) ∪
               (Finset.univ.filter fun j : Fin M => g j ∈ mod90Closed c₄ w)
    have hbad_le : bad.card ≤ 4 := by
      have c1 := hcard_one c₁; have c2 := hcard_one c₂
      have c3 := hcard_one c₃; have c4 := hcard_one c₄
      have := (Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add
          ((Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)) c3)) c4)
      exact this
    have hlt : bad.card < (Finset.univ : Finset (Fin M)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨j, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hjnot
    refine ⟨g j, hg_mem j, ?_, ?_, ?_, ?_⟩
    · intro m hm; exact hjnot.1.1.1 ⟨m, hm⟩
    · intro m hm; exact hjnot.1.1.2 ⟨m, hm⟩
    · intro m hm; exact hjnot.1.2 ⟨m, hm⟩
    · intro m hm; exact hjnot.2 ⟨m, hm⟩

private lemma four_D_pair_bad (u h' : ℝ) (hu : 0 < u) (hh' : h' ≤ 1 / 20)
    (a b : Fin 4) (hab : a < b) (k : ℤ) (hk : k = -1 ∨ k = 0 ∨ k = 1) :
    let Jlo : Fin 4 → ℝ := ![(1 + h') * u, (3 + h') * u, (4 + h') * u, (6 + h') * u]
    let Jhi : Fin 4 → ℝ := ![(2 - h') * u, (4 - h') * u, (6 - h') * u, (7 - h') * u]
    Jhi b + (7 * u) * (k : ℝ) - Jlo a < (3 - 2 * h') * u →
    Jhi a - (Jlo b + (7 * u) * (k : ℝ)) < (3 - 2 * h') * u → False := by
  intro Jlo Jhi hs1 hs2
  fin_cases a <;> fin_cases b <;> (try exact (lt_irrefl _ hab).elim) <;> (try simp at hab) <;>
    (dsimp [Jlo, Jhi] at hs1 hs2
     rcases hk with rfl | rfl | rfl <;> push_cast at hs1 hs2 <;> nlinarith)

set_option maxHeartbeats 800000 in
private lemma four_switching_bands :
    ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, 360 / 7 < φ → φ ≤ 369 / 7 →
      ∃ η : ℝ, k * (φ - 360 / 7) ≤ η ∧ Bands 4 φ η := by
  refine ⟨1 / 4096, by norm_num, ?_⟩
  intro φ hφ hφ'
  let u : ℝ := 90 / 7
  have hu : 0 < u := by dsimp [u]; norm_num
  let τ : ℝ := 7 * φ / 90 - 4
  have hτ0 : 0 < τ := by dsimp [τ]; linarith
  have hτ1 : τ ≤ 1 / 10 := by dsimp [τ]; linarith
  let h : ℝ := τ / 4
  have hh0 : 0 < h := by dsimp [h]; linarith
  have hh1 : h ≤ 1 / 40 := by dsimp [h]; linarith
  -- Auxiliary slots at `p ∈ {3, 4, 8, 9, 12, 13, 14}` (all 7 residues mod 7, all in `(0, 14)`)
  let slots : Fin 7 → ℝ := ![3, 4, 8, 9, 12, 13, 14]
  let auxCenter : Fin 4 → Fin 7 → ℝ := fun i s => (slots s - ((i.val : ℝ) + 3) * h / 8) * u
  let auxInt : Fin 4 → Set ℝ := fun i =>
    ⋃ s : Fin 7, Set.Ioo (auxCenter i s - (h / 32) * u) (auxCenter i s + (h / 32) * u)
  let mainInt : Fin 4 → Set ℝ := ![
    Set.Ioo ((5 + h) * u) ((8 - h) * u),
    Set.Ioo (h * u) ((3 - h) * u),
    Set.Ioo ((9 + h) * u) ((12 - h) * u),
    Set.Ioo ((8 + h) * u) ((9 - h) * u) ∪
      Set.Ioo ((3 + h) * u) ((4 - h) * u) ∪
      Set.Ioo ((4 + h) * u) ((5 + h / 4) * u) ∪
      Set.Ioo ((12 - h / 4) * u) ((13 - h) * u) ∪
      Set.Ioo ((13 + h) * u) ((14 - h) * u)
  ]
  let S : Fin 4 → Set ℝ := fun i => mainInt i ∪ auxInt i
  let U : Fin 4 → Set ℝ := fun i => period180 (S i)
  have hS_open : ∀ i : Fin 4, IsOpen (S i) := by
    intro i
    have haux_open : IsOpen (auxInt i) := isOpen_iUnion fun _ => isOpen_Ioo
    apply IsOpen.union _ haux_open
    fin_cases i
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact isOpen_Ioo
    · exact (((isOpen_Ioo.union isOpen_Ioo).union isOpen_Ioo).union isOpen_Ioo).union isOpen_Ioo
  have hS_sub : ∀ i : Fin 4, S i ⊆ Set.Ioo 0 180 := by
    intro i x hx
    rcases hx with hmain | haux
    · fin_cases i
      · simp only [mainInt, Matrix.cons_val_zero, Set.mem_Ioo] at hmain
        obtain ⟨h1, h2⟩ := hmain; dsimp [u] at h1 h2; exact ⟨by linarith, by linarith⟩
      · simp only [mainInt, Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Ioo] at hmain
        obtain ⟨h1, h2⟩ := hmain; dsimp [u] at h1 h2; exact ⟨by linarith, by linarith⟩
      · simp only [mainInt, Matrix.cons_val, Set.mem_Ioo] at hmain
        obtain ⟨h1, h2⟩ := hmain; dsimp [u] at h1 h2; exact ⟨by linarith, by linarith⟩
      · simp only [mainInt, Matrix.cons_val, Set.mem_union, Set.mem_Ioo] at hmain
        rcases hmain with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
          (dsimp [u] at h1 h2; exact ⟨by linarith, by linarith⟩)
    · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp haux
      have hi3 : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
      have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
      have hs_lo : 3 ≤ slots s := by fin_cases s <;> norm_num [slots]
      have hs_hi : slots s ≤ 14 := by fin_cases s <;> norm_num [slots]
      obtain ⟨h1, h2⟩ := hs
      dsimp [auxCenter, u] at h1 h2
      exact ⟨by nlinarith, by nlinarith⟩
  have haux_slot : ∀ (i : Fin 4) (s : Fin 7) (x : ℝ),
      x ∈ Set.Ioo (auxCenter i s - (h / 32) * u) (auxCenter i s + (h / 32) * u) →
      (slots s - h) * u < x ∧ x < (slots s - h / 4) * u := by
    intro i s x ⟨h1, h2⟩
    have hi3 : (i.val : ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    dsimp [auxCenter, u] at h1 h2 ⊢
    constructor <;> nlinarith
  have hS_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (S i) (S j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    let y := x / u
    have hxy : x = y * u := (div_mul_cancel₀ x hu.ne').symm
    have hnot_main_slot : ∀ (k : Fin 4) (s : Fin 7), x ∈ mainInt k →
        (slots s - h) * u < x → x < (slots s - h / 4) * u → False := by
      intro k s hmk hsl1 hsl2
      rw [hxy] at hsl1 hsl2
      have hy1 : slots s - h < y := lt_of_mul_lt_mul_right hsl1 hu.le
      have hy2 : y < slots s - h / 4 := lt_of_mul_lt_mul_right hsl2 hu.le
      have hsval : slots s = 3 ∨ slots s = 4 ∨ slots s = 8 ∨ slots s = 9 ∨
          slots s = 12 ∨ slots s = 13 ∨ slots s = 14 := by
        fin_cases s <;> norm_num [slots]
      fin_cases k
      · obtain ⟨h1, h2⟩ := hmk
        rw [hxy] at h1 h2
        have h1' : 5 + h < y := lt_of_mul_lt_mul_right h1 hu.le
        have h2' : y < 8 - h := lt_of_mul_lt_mul_right h2 hu.le
        rcases hsval with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hy1 hy2 <;> linarith
      · obtain ⟨h1, h2⟩ := hmk
        rw [hxy] at h1 h2
        have h1' : h < y := lt_of_mul_lt_mul_right h1 hu.le
        have h2' : y < 3 - h := lt_of_mul_lt_mul_right h2 hu.le
        rcases hsval with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hy1 hy2 <;> linarith
      · obtain ⟨h1, h2⟩ := hmk
        rw [hxy] at h1 h2
        have h1' : 9 + h < y := lt_of_mul_lt_mul_right h1 hu.le
        have h2' : y < 12 - h := lt_of_mul_lt_mul_right h2 hu.le
        rcases hsval with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hy1 hy2 <;> linarith
      · rcases hmk with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
          (rw [hxy] at h1 h2
           have h1' := lt_of_mul_lt_mul_right h1 hu.le
           have h2' := lt_of_mul_lt_mul_right h2 hu.le
           rcases hsval with hs | hs | hs | hs | hs | hs | hs <;> rw [hs] at hy1 hy2 <;> linarith)
    rcases hxi with hmi | hai
    · rcases hxj with hmj | haj
      · -- `mainInt i` and `mainInt j` are disjoint
        have hmy : ∀ k : Fin 4, x ∈ mainInt k →
            (k = 0 ∧ 5 + h < y ∧ y < 8 - h) ∨
            (k = 1 ∧ h < y ∧ y < 3 - h) ∨
            (k = 2 ∧ 9 + h < y ∧ y < 12 - h) ∨
            (k = 3 ∧ ((8 + h < y ∧ y < 9 - h) ∨ (3 + h < y ∧ y < 4 - h) ∨
              (4 + h < y ∧ y < 5 + h / 4) ∨ (12 - h / 4 < y ∧ y < 13 - h) ∨
              (13 + h < y ∧ y < 14 - h))) := by
          intro k hmk; fin_cases k
          · obtain ⟨h1, h2⟩ := hmk; rw [hxy] at h1 h2
            exact Or.inl ⟨rfl, lt_of_mul_lt_mul_right h1 hu.le, lt_of_mul_lt_mul_right h2 hu.le⟩
          · obtain ⟨h1, h2⟩ := hmk; rw [hxy] at h1 h2
            exact Or.inr (Or.inl ⟨rfl, lt_of_mul_lt_mul_right h1 hu.le, lt_of_mul_lt_mul_right h2 hu.le⟩)
          · obtain ⟨h1, h2⟩ := hmk; rw [hxy] at h1 h2
            exact Or.inr (Or.inr (Or.inl ⟨rfl, lt_of_mul_lt_mul_right h1 hu.le, lt_of_mul_lt_mul_right h2 hu.le⟩))
          · rcases hmk with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;>
              (rw [hxy] at h1 h2; have h1' := lt_of_mul_lt_mul_right h1 hu.le;
               have h2' := lt_of_mul_lt_mul_right h2 hu.le)
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨h1', h2'⟩⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨h1', h2'⟩)⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩))⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨h1', h2'⟩)))⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1', h2'⟩)))⟩))
        rcases hmy i hmi with ⟨rfl, hi1, hi2⟩ | ⟨rfl, hi1, hi2⟩ | ⟨rfl, hi1, hi2⟩ | ⟨rfl, hD⟩ <;>
          rcases hmy j hmj with ⟨rfl, hj1, hj2⟩ | ⟨rfl, hj1, hj2⟩ | ⟨rfl, hj1, hj2⟩ | ⟨rfl, hD'⟩ <;>
          (try exact (hij rfl).elim) <;>
          (try linarith) <;>
          (try rcases hD with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith) <;>
          (try rcases hD' with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith)
      · obtain ⟨s, hs⟩ := Set.mem_iUnion.mp haj
        obtain ⟨hs1, hs2⟩ := haux_slot j s x hs
        exact hnot_main_slot i s hmi hs1 hs2
    · obtain ⟨s₁, hs₁⟩ := Set.mem_iUnion.mp hai
      obtain ⟨h1a, h1b⟩ := haux_slot i s₁ x hs₁
      rcases hxj with hmj | haj
      · exact hnot_main_slot j s₁ hmj h1a h1b
      · obtain ⟨s₂, hs₂⟩ := Set.mem_iUnion.mp haj
        obtain ⟨h2a, h2b⟩ := haux_slot j s₂ x hs₂
        have hs_eq : s₁ = s₂ := by
          by_contra hsne
          have hsep : |slots s₁ - slots s₂| ≥ 1 := by
            fin_cases s₁ <;> fin_cases s₂ <;> simp_all [slots] <;> norm_num
          rw [ge_iff_le, le_abs] at hsep
          dsimp [u] at h1a h1b h2a h2b
          rcases hsep with hle | hle <;> linarith
        subst hs_eq
        obtain ⟨hs1a, hs1b⟩ := hs₁
        obtain ⟨hs2a, hs2b⟩ := hs₂
        dsimp [auxCenter, u] at hs1a hs1b hs2a hs2b
        rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hlt
        · have : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hlt
          nlinarith
        · have : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
          nlinarith
  -- Now prove `IsWorkingSetGain φ ((φ - 360 / 7) / 4096) (U i)` for each `i : Fin 4`
  let γ : ℝ := (h / 64) * u
  let Δ : ℝ := τ * u
  let β : ℝ := min (γ / 4) (Δ / 20)
  have hβ_val : β = (τ / 1024) * u := by
    have h1 : γ / 4 = (τ / 1024) * u := by dsimp [γ, h]; ring
    have h2 : Δ / 20 = (τ / 20) * u := by dsimp [Δ]; ring
    change min (γ / 4) (Δ / 20) = (τ / 1024) * u
    rw [h1, h2]
    exact min_eq_left (by nlinarith)
  have hη_eq : β / 4 = (φ - 360 / 7) / 4096 := by
    rw [hβ_val]; dsimp [τ, u]; ring
  have hγpos : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ, u]; nlinarith
  have hΔpos : 0 < Δ := by dsimp [Δ]; positivity
  have hΔ10 : Δ < 10 := by dsimp [Δ, u]; nlinarith
  refine ⟨β / 4, by rw [hη_eq]; linarith, U, ?_, fun i j hij =>
    disjoint_period180_of_Ioo (hS_sub i) (hS_sub j) (hS_disj i j hij)⟩
  intro i
  let h' : ℝ := h + h / 64
  let mainShrunk : Fin 4 → Set ℝ := ![
    Set.Ioo ((5 + h') * u) ((8 - h') * u),
    Set.Ioo (h' * u) ((3 - h') * u),
    Set.Ioo ((9 + h') * u) ((12 - h') * u),
    Set.Ioo ((8 + h') * u) ((9 - h') * u) ∪
      Set.Ioo ((3 + h') * u) ((4 - h') * u) ∪
      Set.Ioo ((4 + h') * u) ((5 + h / 4 - h / 64) * u) ∪
      Set.Ioo ((12 - h / 4 + h / 64) * u) ((13 - h') * u) ∪
      Set.Ioo ((13 + h') * u) ((14 - h') * u)
  ]
  let U_s : Set ℝ := period180 (mainShrunk i ∪ Set.range (auxCenter i))
  have hbuf : ∀ x ∈ U_s, ∀ t : ℝ, |t| < γ → x + t ∈ U i := by
    intro x ⟨m, hm⟩ t ht
    rw [abs_lt] at ht
    refine ⟨m, ?_⟩
    rw [show x + t + 180 * (m : ℝ) = (x + 180 * (m : ℝ)) + t by ring]
    rcases hm with hms | ⟨s, hs⟩
    · left
      fin_cases i
      · obtain ⟨h1, h2⟩ := hms
        dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
      · obtain ⟨h1, h2⟩ := hms
        dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
      · obtain ⟨h1, h2⟩ := hms
        dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
      · rcases hms with ((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · left; left; left; left; dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
        · left; left; left; right; dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
        · left; left; right; dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
        · left; right; dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
        · right; dsimp [mainInt, h', γ, u] at h1 h2 ht ⊢; constructor <;> linarith
    · right
      rw [← hs]
      refine Set.mem_iUnion.mpr ⟨s, ?_⟩
      dsimp [γ, u] at ht ⊢; constructor <;> linarith
  -- Build the 7-point uniform grid modulo 90 from `auxCenter i`
  -- Residues mod 7 of `slots = ![3, 4, 8, 9, 12, 13, 14]` are `![3, 4, 1, 2, 5, 6, 0]`:
  -- Map `j : Fin 7` to `slotOfRes j`: `0 ↦ 6 (14)`, `1 ↦ 2 (8)`, `2 ↦ 3 (9)`, `3 ↦ 0 (3)`, `4 ↦ 1 (4)`, `5 ↦ 4 (12)`, `6 ↦ 5 (13)`
  let slotOfRes : Fin 7 → Fin 7 := ![6, 2, 3, 0, 1, 4, 5]
  let g : Fin 7 → ℝ := fun j => auxCenter i (slotOfRes j)
  have hg_mem : ∀ j : Fin 7, g j ∈ U_s := fun j =>
    ⟨0, by simp; exact Or.inr ⟨slotOfRes j, rfl⟩⟩
  let base : ℝ := -(((i.val : ℝ) + 3) * h / 8) * u
  have hg_mod : ∀ j : Fin 7, ∃ k : ℤ, g j + 90 * (k : ℝ) = base + (90 / (7 : ℝ)) * (j.val : ℝ) := by
    intro j
    fin_cases j
    · exact ⟨-2, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨0, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨0, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, slots, base, u]; ring⟩
  have hgrid := uniform_grid_C1_C4 (M := 7) (by decide) g hg_mem hg_mod
  have hC1 : ∀ x : ℝ, ∃ a ∈ U_s, ∀ m : ℤ,
      ¬ (x ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ x + 2 * (90 - φ) + Δ) := by
    intro x
    simpa [add_assoc] using hgrid.1 x (2 * (90 - φ) + Δ) (by dsimp [Δ, τ, u]; linarith)
  have hC4 : ∀ c₁ c₂ c₃ c₄ : ℝ, ∃ a ∈ U_s,
      (∀ m : ℤ, ¬ (c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₄ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₄ + 8 * β)) := by
    exact hgrid.2 (8 * β) (by linarith [hβ_val]) (by rw [hβ_val]; dsimp [u]; nlinarith)
  have hC2 : ∀ (c₁ c₂ c₃ l₁ l₂ l₃ : ℝ),
      l₁ ≤ (90 - φ) + 2 * β → l₂ ≤ (90 - φ) + 2 * β → l₃ ≤ (90 - φ) + 2 * β →
      (∀ a ∈ U_s,
        (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∨
        (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∨
        (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) →
      ∃ a ∈ U_s,
        ((∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∧
         (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂)) ∨
        ((∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∧
         (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) ∨
        ((∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃) ∧
         (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁)) := by
    intro c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    have hr_bound : (90 - φ) + 2 * β < (3 - 2 * h') * u := by
      rw [hβ_val]; dsimp [h', h, τ, u]; linarith
    have hr90 : (90 - φ) + 2 * β < 90 := by rw [hβ_val]; dsimp [τ, u]; linarith
    fin_cases i
    · exact C2_of_single_Ioo (U_s := U_s) (u := (5 + h') * u) (v := (8 - h') * u) (r_eff := (90 - φ) + 2 * β)
        (by dsimp [h', h, u]; nlinarith)
        (fun x hx => ⟨0, by simp; exact Or.inl hx⟩) (by linarith) hr90 c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    · exact C2_of_single_Ioo (U_s := U_s) (u := h' * u) (v := (3 - h') * u) (r_eff := (90 - φ) + 2 * β)
        (by dsimp [h', h, u]; nlinarith)
        (fun x hx => ⟨0, by simp; exact Or.inl hx⟩) (by linarith) hr90 c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    · exact C2_of_single_Ioo (U_s := U_s) (u := (9 + h') * u) (v := (12 - h') * u) (r_eff := (90 - φ) + 2 * β)
        (by dsimp [h', h, u]; nlinarith)
        (fun x hx => ⟨0, by simp; exact Or.inl hx⟩) (by linarith) hr90 c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    · -- Color `D`: four open intervals on the 90-circle!
      -- `J₀ = (1 + h', 2 - h')*u` (via `(8 + h', 9 - h')*u - 90`),
      -- `J₁ = (3 + h', 4 - h')*u`,
      -- `J₂ = (4 + h', 6 - h')*u` (switch lift across `5*u`: `(4+h', 5+h/4-h/64)*u ∪ ((12-h/4+h/64, 13-h')*u - 90)`),
      -- `J₃ = (6 + h', 7 - h')*u` (via `(13 + h', 14 - h')*u - 90`)
      let L0 := (1 + h') * u; let R0 := (2 - h') * u
      let L1 := (3 + h') * u; let R1 := (4 - h') * u
      let L2 := (4 + h') * u; let R2 := (6 - h') * u
      let L3 := (6 + h') * u; let R3 := (7 - h') * u
      let J : Fin 4 → Set ℝ := ![Set.Ioo L0 R0, Set.Ioo L1 R1, Set.Ioo L2 R2, Set.Ioo L3 R3]
      let Jlo : Fin 4 → ℝ := ![L0, L1, L2, L3]
      let Jhi : Fin 4 → ℝ := ![R0, R1, R2, R3]
      have hJ_lift : ∀ (r : Fin 4) (x : ℝ), x ∈ J r → ∃ a ∈ U_s, ∃ t : ℤ, a = x + 90 * (t : ℝ) := by
        intro r x hx
        fin_cases r
        · obtain ⟨hx1, hx2⟩ := hx
          refine ⟨x + 90, ⟨0, ?_⟩, 1, by push_cast; ring⟩
          simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_union]
          left; left; left; left; left
          dsimp [L0, R0, u] at hx1 hx2 ⊢; constructor <;> linarith
        · refine ⟨x, ⟨0, ?_⟩, 0, by push_cast; ring⟩
          simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_union]
          left; left; left; left; right
          exact hx
        · obtain ⟨hx1, hx2⟩ := hx
          by_cases hmid : x < (5 + h / 4 - h / 64) * u
          · refine ⟨x, ⟨0, ?_⟩, 0, by push_cast; ring⟩
            simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_union]
            left; left; left; right; exact ⟨hx1, hmid⟩
          · refine ⟨x + 90, ⟨0, ?_⟩, 1, by push_cast; ring⟩
            simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_union]
            left; left; right
            dsimp [L2, R2, u] at hx1 hx2 hmid ⊢; constructor <;> linarith
        · obtain ⟨hx1, hx2⟩ := hx
          refine ⟨x + 90, ⟨0, ?_⟩, 1, by push_cast; ring⟩
          simp only [Int.cast_zero, mul_zero, add_zero, Set.mem_union]
          left; right
          dsimp [L3, R3, u] at hx1 hx2 ⊢; constructor <;> linarith
      have hmod90_shift : ∀ (c l x : ℝ) (t : ℤ), x + 90 * (t : ℝ) ∈ mod90Closed c l ↔ x ∈ mod90Closed c l := by
        intro c l x t; constructor
        · rintro ⟨m, h1, h2⟩; exact ⟨m + t, by push_cast; linarith, by push_cast; linarith⟩
        · rintro ⟨m, h1, h2⟩; exact ⟨m - t, by push_cast; linarith, by push_cast; linarith⟩
      by_contra hno
      have hJ_single : ∀ r : Fin 4,
          J r ⊆ mod90Closed c₁ l₁ ∨ J r ⊆ mod90Closed c₂ l₂ ∨ J r ⊆ mod90Closed c₃ l₃ := by
        intro r
        have hcovJ : Set.Ioo (Jlo r) (Jhi r) ⊆
            mod90Closed c₁ l₁ ∪ mod90Closed c₂ l₂ ∪ mod90Closed c₃ l₃ := by
          intro x hx
          have hxJ : x ∈ J r := by fin_cases r <;> exact hx
          obtain ⟨a, haUs, t, rfl⟩ := hJ_lift r x hxJ
          rcases hcov (x + 90 * (t : ℝ)) haUs with h1 | h2 | h3
          · exact Or.inl (Or.inl ((hmod90_shift _ _ _ t).mp h1))
          · exact Or.inl (Or.inr ((hmod90_shift _ _ _ t).mp h2))
          · exact Or.inr ((hmod90_shift _ _ _ t).mp h3)
        have hdisjJ : ∀ x ∈ Set.Ioo (Jlo r) (Jhi r),
            ¬ (x ∈ mod90Closed c₁ l₁ ∧ x ∈ mod90Closed c₂ l₂) ∧
            ¬ (x ∈ mod90Closed c₂ l₂ ∧ x ∈ mod90Closed c₃ l₃) ∧
            ¬ (x ∈ mod90Closed c₃ l₃ ∧ x ∈ mod90Closed c₁ l₁) := by
          intro x hx
          have hxJ : x ∈ J r := by fin_cases r <;> exact hx
          obtain ⟨a, haUs, t, rfl⟩ := hJ_lift r x hxJ
          refine ⟨fun ⟨h1, h2⟩ => hno ⟨x + 90 * (t : ℝ), haUs, Or.inl ⟨(hmod90_shift _ _ _ t).mpr h1, (hmod90_shift _ _ _ t).mpr h2⟩⟩,
            fun ⟨h2, h3⟩ => hno ⟨x + 90 * (t : ℝ), haUs, Or.inr (Or.inl ⟨(hmod90_shift _ _ _ t).mpr h2, (hmod90_shift _ _ _ t).mpr h3⟩)⟩,
            fun ⟨h3, h1⟩ => hno ⟨x + 90 * (t : ℝ), haUs, Or.inr (Or.inr ⟨(hmod90_shift _ _ _ t).mpr h3, (hmod90_shift _ _ _ t).mpr h1⟩)⟩⟩
        have hres := Ioo_disjoint_three_closed (isClosed_mod90Closed c₁ l₁)
          (isClosed_mod90Closed c₂ l₂) (isClosed_mod90Closed c₃ l₃)
          hcovJ (fun x hx => (hdisjJ x hx).1) (fun x hx => (hdisjJ x hx).2.1)
          (fun x hx => (hdisjJ x hx).2.2)
        have hJeq : J r = Set.Ioo (Jlo r) (Jhi r) := by fin_cases r <;> rfl
        rw [hJeq]; exact hres
      let K : Fin 3 → Set ℝ := ![mod90Closed c₁ l₁, mod90Closed c₂ l₂, mod90Closed c₃ l₃]
      let Kc : Fin 3 → ℝ := ![c₁, c₂, c₃]
      let Kl : Fin 3 → ℝ := ![l₁, l₂, l₃]
      have hpick : ∀ r : Fin 4, ∃ j : Fin 3, J r ⊆ K j := by
        intro r; rcases hJ_single r with h1 | h2 | h3
        · exact ⟨0, h1⟩
        · exact ⟨1, h2⟩
        · exact ⟨2, h3⟩
      choose f hf using hpick
      obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 4))
      obtain ⟨j, hj⟩ : ∃ j : Fin 3, f r₁ = j := ⟨f r₁, rfl⟩
      have hsub1 : Set.Ioo (Jlo r₁) (Jhi r₁) ⊆ mod90Closed (Kc j) (Kl j) := by
        have h1 := hf r₁; rw [hj] at h1
        have hJeq : J r₁ = Set.Ioo (Jlo r₁) (Jhi r₁) := by fin_cases r₁ <;> rfl
        rw [← hJeq]; fin_cases j <;> exact h1
      have hsub2 : Set.Ioo (Jlo r₂) (Jhi r₂) ⊆ mod90Closed (Kc j) (Kl j) := by
        have h2 := hf r₂; rw [← hfeq, hj] at h2
        have hJeq : J r₂ = Set.Ioo (Jlo r₂) (Jhi r₂) := by fin_cases r₂ <;> rfl
        rw [← hJeq]; fin_cases j <;> exact h2
      have hKl_le : Kl j ≤ (90 - φ) + 2 * β := by fin_cases j <;> assumption
      have hJlt : ∀ r : Fin 4, Jlo r < Jhi r := by
        intro r; fin_cases r <;> dsimp [Jlo, Jhi, L0, R0, L1, R1, L2, R2, L3, R3, h', h, u] <;> linarith
      obtain ⟨m₁, hm11, hm12⟩ := Ioo_subset_mod90Closed_single (hJlt r₁) (hKl_le.trans_lt hr90) hsub1
      obtain ⟨m₂, hm21, hm22⟩ := Ioo_subset_mod90Closed_single (hJlt r₂) (hKl_le.trans_lt hr90) hsub2
      let d : ℤ := m₂ - m₁
      have hspan1 : Jhi r₂ + 90 * (d : ℝ) - Jlo r₁ ≤ Kl j := by dsimp [d]; push_cast; linarith
      have hspan2 : Jhi r₁ - (Jlo r₂ + 90 * (d : ℝ)) ≤ Kl j := by dsimp [d]; push_cast; linarith
      have hJbounds : ∀ r : Fin 4, u < Jlo r ∧ Jhi r < 7 * u := by
        intro r; fin_cases r <;> dsimp [Jlo, Jhi, L0, R0, L1, R1, L2, R2, L3, R3, h', h, u] <;>
          exact ⟨by linarith, by linarith⟩
      have hKl_lt : Kl j < (3 - 2 * h') * u := hKl_le.trans_lt hr_bound
      have hs1_lt : Jhi r₂ + 90 * (d : ℝ) - Jlo r₁ < (3 - 2 * h') * u := hspan1.trans_lt hKl_lt
      have hs2_lt : Jhi r₁ - (Jlo r₂ + 90 * (d : ℝ)) < (3 - 2 * h') * u := hspan2.trans_lt hKl_lt
      have hd_cases : d = -1 ∨ d = 0 ∨ d = 1 := by
        have ⟨hb1a, hb1b⟩ := hJbounds r₁
        have ⟨hb2a, hb2b⟩ := hJbounds r₂
        have hj1 := hJlt r₁
        have hj2 := hJlt r₂
        have hd_lo : (-2 : ℝ) < (d : ℝ) := by dsimp [h', h, u] at hs2_lt hb1a hb2b hj1 hj2; linarith
        have hd_hi : (d : ℝ) < 2 := by dsimp [h', h, u] at hs1_lt hb1b hb2a hj1 hj2; linarith
        have h1 : (-2 : ℤ) < d := by exact_mod_cast hd_lo
        have h2 : d < (2 : ℤ) := by exact_mod_cast hd_hi
        omega
      have h90u : (90 : ℝ) = 7 * u := by dsimp [u]; ring
      have hh'le : h' ≤ 1 / 20 := by dsimp [h', h]; linarith
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact four_D_pair_bad u h' hu hh'le r₁ r₂ hlt d hd_cases
          (by rw [← h90u]; exact hspan1.trans_lt hKl_lt)
          (by rw [← h90u]; exact hspan2.trans_lt hKl_lt)
      · have hneg_cases : -d = -1 ∨ -d = 0 ∨ -d = 1 := by omega
        exact four_D_pair_bad u h' hu hh'le r₂ r₁ hlt (-d) hneg_cases
          (by rw [← h90u]; push_cast; linarith)
          (by rw [← h90u]; push_cast; linarith)
  exact working_set_of_C1_C2 hφ (by linarith) hγpos hγ1 hΔpos hΔ10 rfl
    (isOpen_period180 (hS_open i)) (period180_per (S i)) hbuf hC1 hC2 hC4

set_option maxHeartbeats 800000 in
private lemma five_mesh_bands :
    ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, 54 < φ → φ ≤ 60 →
      ∃ η : ℝ, k * (φ - 54) ≤ η ∧ Bands 5 φ η := by
  refine ⟨1 / 2048, by norm_num, ?_⟩
  intro φ hφ hφ'
  let τ : ℝ := φ - 54
  have hτ0 : 0 < τ := by dsimp [τ]; linarith
  have hτ6 : τ ≤ 6 := by dsimp [τ]; linarith
  -- Main interval of color `i ∈ Fin 5`: `(36*i + τ/2, 36*(i+1))`
  -- Slot `j ∈ Fin 5`: `(36*j, 36*j + τ/2)`
  -- Aux interval of color `i` in slot `j`: center `36*j + (2*i + 1) * τ / 20`, radius `τ / 64`
  let auxCenter : Fin 5 → Fin 5 → ℝ := fun i j => 36 * (j.val : ℝ) + (2 * (i.val : ℝ) + 1) * τ / 20
  let auxInt : Fin 5 → Set ℝ := fun i =>
    ⋃ j : Fin 5, Set.Ioo (auxCenter i j - τ / 64) (auxCenter i j + τ / 64)
  let mainInt : Fin 5 → Set ℝ := fun i =>
    Set.Ioo (36 * (i.val : ℝ) + τ / 2) (36 * ((i.val : ℝ) + 1))
  let S : Fin 5 → Set ℝ := fun i => mainInt i ∪ auxInt i
  let U : Fin 5 → Set ℝ := fun i => period180 (S i)
  have hS_open : ∀ i : Fin 5, IsOpen (S i) := fun i =>
    isOpen_Ioo.union (isOpen_iUnion fun _ => isOpen_Ioo)
  have hS_sub : ∀ i : Fin 5, S i ⊆ Set.Ioo 0 180 := by
    intro i x hx
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    have hi4 : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    rcases hx with ⟨hm1, hm2⟩ | ha
    · exact ⟨by linarith, by linarith⟩
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha
      obtain ⟨hj1, hj2⟩ := hj
      have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
      have hj4 : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
      dsimp [auxCenter] at hj1 hj2
      exact ⟨by nlinarith, by nlinarith⟩
  have haux_slot : ∀ (i j : Fin 5) (x : ℝ),
      x ∈ Set.Ioo (auxCenter i j - τ / 64) (auxCenter i j + τ / 64) →
      36 * (j.val : ℝ) < x ∧ x < 36 * (j.val : ℝ) + τ / 2 := by
    intro i j x ⟨hx1, hx2⟩
    have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
    have hi4 : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
    dsimp [auxCenter] at hx1 hx2
    constructor <;> nlinarith
  have hS_disj : ∀ i₁ i₂ : Fin 5, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hnot_ms : ∀ (k j : Fin 5), x ∈ mainInt k →
        36 * (j.val : ℝ) < x → x < 36 * (j.val : ℝ) + τ / 2 → False := by
      intro k j ⟨hmk1, hmk2⟩ hj1 hj2
      have hdiff : (k.val : ℝ) < (j.val : ℝ) ∨ (j.val : ℝ) ≤ (k.val : ℝ) := lt_or_ge _ _
      rcases hdiff with hlt | hge
      · have hkj : (k.val : ℝ) + 1 ≤ (j.val : ℝ) := by
          have : k.val + 1 ≤ j.val := by
            have : k.val < j.val := by exact_mod_cast hlt
            omega
          exact_mod_cast this
        linarith
      · linarith
    rcases hx1 with hm1 | ha1
    · rcases hx2 with hm2 | ha2
      · obtain ⟨hm1a, hm1b⟩ := hm1
        obtain ⟨hm2a, hm2b⟩ := hm2
        have hlt : i₁.val < i₂.val ∨ i₂.val < i₁.val := lt_or_gt_of_ne (fun h => hne (Fin.ext h))
        rcases hlt with h | h
        · have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast h
          linarith
        · have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast h
          linarith
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp ha2
        obtain ⟨h1, h2⟩ := haux_slot i₂ j x hj
        exact hnot_ms i₁ j hm1 h1 h2
    · obtain ⟨j₁, hj₁⟩ := Set.mem_iUnion.mp ha1
      obtain ⟨h1a, h1b⟩ := haux_slot i₁ j₁ x hj₁
      rcases hx2 with hm2 | ha2
      · exact hnot_ms i₂ j₁ hm2 h1a h1b
      · obtain ⟨j₂, hj₂⟩ := Set.mem_iUnion.mp ha2
        obtain ⟨h2a, h2b⟩ := haux_slot i₂ j₂ x hj₂
        have hj_eq : j₁ = j₂ := by
          by_contra hjne
          rcases lt_or_gt_of_ne (fun h => hjne (Fin.ext h)) with h | h
          · have : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast h
            linarith
          · have : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast h
            linarith
        subst hj_eq
        obtain ⟨hj1a, hj1b⟩ := hj₁
        obtain ⟨hj2a, hj2b⟩ := hj₂
        dsimp [auxCenter] at hj1a hj1b hj2a hj2b
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
        · have : (i₁.val : ℝ) + 1 ≤ (i₂.val : ℝ) := by exact_mod_cast h
          nlinarith
        · have : (i₂.val : ℝ) + 1 ≤ (i₁.val : ℝ) := by exact_mod_cast h
          nlinarith
  let γ : ℝ := τ / 128
  let Δ : ℝ := τ
  let β : ℝ := min (γ / 4) (Δ / 20)
  have hβ_val : β = τ / 512 := by
    have h1 : γ / 4 = τ / 512 := by dsimp [γ]; ring
    have h2 : Δ / 20 = τ / 20 := rfl
    change min (γ / 4) (Δ / 20) = τ / 512
    rw [h1, h2]
    exact min_eq_left (by linarith)
  have hη_eq : β / 4 = (φ - 54) / 2048 := by rw [hβ_val]; dsimp [τ]; ring
  have hγpos : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hΔpos : 0 < Δ := by dsimp [Δ]; linarith
  have hΔ10 : Δ < 10 := by dsimp [Δ]; linarith
  refine ⟨β / 4, by rw [hη_eq]; linarith, U, ?_, fun i₁ i₂ hne =>
    disjoint_period180_of_Ioo (hS_sub i₁) (hS_sub i₂) (hS_disj i₁ i₂ hne)⟩
  intro i
  let mainShrunk : Set ℝ := Set.Ioo (36 * (i.val : ℝ) + τ / 2 + γ) (36 * ((i.val : ℝ) + 1) - γ)
  let U_s : Set ℝ := period180 (mainShrunk ∪ Set.range (auxCenter i))
  have hbuf : ∀ x ∈ U_s, ∀ t : ℝ, |t| < γ → x + t ∈ U i := by
    intro x ⟨m, hm⟩ t ht
    rw [abs_lt] at ht
    refine ⟨m, ?_⟩
    rw [show x + t + 180 * (m : ℝ) = (x + 180 * (m : ℝ)) + t by ring]
    rcases hm with ⟨h1, h2⟩ | ⟨j, hj⟩
    · left; constructor <;> linarith
    · right; rw [← hj]; refine Set.mem_iUnion.mpr ⟨j, ?_⟩; dsimp [γ] at ht; constructor <;> linarith
  let slotOfRes : Fin 5 → Fin 5 := ![0, 3, 1, 4, 2]
  let g : Fin 5 → ℝ := fun r => auxCenter i (slotOfRes r)
  have hg_mem : ∀ r : Fin 5, g r ∈ U_s := fun r => ⟨0, by simp; exact Or.inr ⟨slotOfRes r, rfl⟩⟩
  let base : ℝ := (2 * (i.val : ℝ) + 1) * τ / 20
  have hg_mod : ∀ r : Fin 5, ∃ k : ℤ, g r + 90 * (k : ℝ) = base + (90 / (5 : ℝ)) * (r.val : ℝ) := by
    intro r; fin_cases r
    · exact ⟨0, by dsimp [g, slotOfRes, auxCenter, base]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, base]; ring⟩
    · exact ⟨0, by dsimp [g, slotOfRes, auxCenter, base]; ring⟩
    · exact ⟨-1, by dsimp [g, slotOfRes, auxCenter, base]; ring⟩
    · exact ⟨0, by dsimp [g, slotOfRes, auxCenter, base]; ring⟩
  have hgrid := uniform_grid_C1_C4 (M := 5) (by decide) g hg_mem hg_mod
  have hC1 : ∀ x : ℝ, ∃ a ∈ U_s, ∀ m : ℤ,
      ¬ (x ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ x + 2 * (90 - φ) + Δ) := by
    intro x
    simpa [add_assoc] using hgrid.1 x (2 * (90 - φ) + Δ) (by dsimp [Δ, τ]; linarith)
  have hC4 : ∀ c₁ c₂ c₃ c₄ : ℝ, ∃ a ∈ U_s,
      (∀ m : ℤ, ¬ (c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₄ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₄ + 8 * β)) := by
    exact hgrid.2 (8 * β) (by rw [hβ_val]; linarith) (by rw [hβ_val]; linarith)
  have hC2 : ∀ (c₁ c₂ c₃ l₁ l₂ l₃ : ℝ),
      l₁ ≤ (90 - φ) + 2 * β → l₂ ≤ (90 - φ) + 2 * β → l₃ ≤ (90 - φ) + 2 * β →
      (∀ a ∈ U_s,
        (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∨
        (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∨
        (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) →
      ∃ a ∈ U_s,
        ((∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∧
         (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂)) ∨
        ((∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∧
         (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) ∨
        ((∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃) ∧
         (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁)) := by
    intro c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    exact C2_of_single_Ioo (U_s := U_s) (u := 36 * (i.val : ℝ) + τ / 2 + γ) (v := 36 * ((i.val : ℝ) + 1) - γ)
      (r_eff := (90 - φ) + 2 * β) (by dsimp [γ]; linarith)
      (fun x hx => ⟨0, by simp; exact Or.inl hx⟩)
      (by rw [hβ_val]; dsimp [γ, τ]; linarith) (by rw [hβ_val]; dsimp [τ]; linarith)
      c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
  exact working_set_of_C1_C2 (by linarith) (by linarith) hγpos hγ1 hΔpos hΔ10 rfl
    (isOpen_period180 (hS_open i)) (period180_per (S i)) hbuf hC1 hC2 hC4

private lemma four_bands :
    ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, 360 / 7 < φ → φ ≤ 90 →
      ∃ η : ℝ, k * (φ - 360 / 7) ≤ η ∧ Bands 4 φ η := by
  exact extend_bands (by norm_num) (by norm_num) four_switching_bands

private lemma five_bands :
    ∃ k : ℝ, 0 < k ∧ ∀ φ : ℝ, 54 < φ → φ ≤ 90 →
      ∃ η : ℝ, k * (φ - 54) ≤ η ∧ Bands 5 φ η := by
  exact extend_bands (by norm_num) (by norm_num) five_mesh_bands

private lemma grid_add {N : ℕ} [NeZero N] (i j : Fin N) :
    (i + j).val = i.val + j.val ∨
      (i + j).val + N = i.val + j.val := by
  rw [Fin.val_add]
  by_cases h : i.val + j.val < N
  · exact Or.inl (Nat.mod_eq_of_lt h)
  · right
    rw [Nat.mod_eq_sub_mod (by omega : N ≤ i.val + j.val),
      Nat.mod_eq_of_lt (by omega : i.val + j.val - N < N)]
    omega

private lemma grid_count {q N h : ℕ} [NeZero N]
    (hsize : N ≤ q * h) (hround : 6 * (h - 1) < N)
    (T : Fin q → Finset (Fin N))
    (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j))
    (J : Fin 6 → Fin N)
    (hcover : ∀ c : Fin q, ∀ i : Fin N, ∃ j : Fin 6, i + J j ∈ T c) :
    ∀ i : Fin N, ∃ c : Fin q, i ∈ T c := by
  have hcard : ∀ c, h ≤ (T c).card := by
    intro c
    choose f hf using hcover c
    let e : Fin N → ↥(T c) × Fin 6 := fun i => (⟨i + J (f i), hf i⟩, f i)
    have hinj : Function.Injective e := by
      intro i j he
      have he₁ : i + J (f i) = j + J (f j) :=
        congrArg (fun z : ↥(T c) × Fin 6 => z.1.val) he
      have he₂ : f i = f j := congrArg Prod.snd he
      rw [he₂] at he₁
      exact add_right_cancel he₁
    have hle := Fintype.card_le_of_injective e hinj
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_coe] at hle
    omega
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) T := by
    intro i _ j _ hij
    exact hdis i j hij
  have hbig : N ≤ (Finset.univ.biUnion T).card := by
    rw [Finset.card_biUnion hpair]
    calc
      N ≤ q * h := hsize
      _ = ∑ _i : Fin q, h := by simp
      _ ≤ ∑ i : Fin q, (T i).card :=
        Finset.sum_le_sum (fun i _ => hcard i)
  have heq : Finset.univ.biUnion T = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa using hbig
  intro i
  have hi : i ∈ Finset.univ.biUnion T := by rw [heq]; simp
  obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hi
  exact ⟨c, hc⟩

private lemma separated_interval {q : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (U : Fin q → ℝ → Prop)
    (hsep : ∀ i j x y, U i x → U j y → |x - y| < δ → i = j)
    (hcover : ∀ x ∈ Set.Icc (0 : ℝ) 360, ∃ i, U i x)
    {i : Fin q} (hi : U i 0) :
    ∀ x ∈ Set.Icc (0 : ℝ) 360, ∀ j, U j x → i = j := by
  have hstep : ∀ n : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 360,
      x ≤ (n : ℝ) * (δ / 2) → ∀ j, U j x → i = j := by
    intro n
    induction n with
    | zero =>
      intro x hx hx' j hj
      have hx0 : x = 0 := by
        norm_num at hx'
        exact le_antisymm hx' hx.1
      subst x
      exact hsep i j 0 0 hi hj (by simpa using hδ)
    | succ n ih =>
      intro x hx hx' j hj
      push_cast at hx'
      let y := max 0 (x - δ / 2)
      have hy0 : 0 ≤ y := le_max_left _ _
      have hyx : y ≤ x := max_le hx.1 (by linarith)
      have hy : y ∈ Set.Icc (0 : ℝ) 360 := ⟨hy0, hyx.trans hx.2⟩
      have hyn : y ≤ (n : ℝ) * (δ / 2) := by
        apply max_le (by positivity)
        linarith
      obtain ⟨k, hk⟩ := hcover y hy
      have hik := ih y hy hyn k hk
      have hkj : k = j := by
        apply hsep k j y x hk hj
        have hxy : x - δ / 2 ≤ y := le_max_right _ _
        rw [abs_lt]
        constructor <;> linarith
      exact hik.trans hkj
  obtain ⟨n, hn⟩ := exists_nat_gt (360 / (δ / 2))
  have hn' : 360 < (n : ℝ) * (δ / 2) :=
    (div_lt_iff₀ (by positivity : 0 < δ / 2)).mp hn
  intro x hx
  exact hstep n x hx (hx.2.trans hn'.le)

private lemma grid_obstruction {q N h : ℕ} [NeZero N]
    (hq : 2 ≤ q) (hsize : N ≤ q * h) (hround : 6 * (h - 1) < N)
    {d δ : ℝ} (hd : 0 < d) (hdN : d * (N : ℝ) = 360) (hδ : 0 < δ)
    (J : Fin 6 → Fin N) (U : Fin q → ℝ → Prop)
    (hper : ∀ c x, U c (x + 360) → U c x)
    (hsep : ∀ i j x y, U i x → U j y → |x - y| < δ → i = j)
    (hcover : ∀ c x, x ∈ Set.Icc (0 : ℝ) 720 →
      ∃ j : Fin 6, U c (x + d * ((J j).val : ℝ))) :
    False := by
  have hbound : ∀ i : Fin N, 0 ≤ d * (i.val : ℝ) ∧ d * (i.val : ℝ) < 360 := by
    intro i
    refine ⟨by positivity, ?_⟩
    rw [← hdN]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast i.isLt) hd
  have hall : ∀ x ∈ Set.Icc (0 : ℝ) 360, ∃ i, U i x := by
    intro x hx
    let T : Fin q → Finset (Fin N) :=
      fun c => Finset.univ.filter fun i : Fin N => U c (x + d * (i.val : ℝ))
    have hmem : ∀ c i, i ∈ T c ↔ U c (x + d * (i.val : ℝ)) := by
      intro c i
      simp [T]
    have hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro k hki hkj
      exact hij (hsep i j _ _ ((hmem i k).mp hki) ((hmem j k).mp hkj)
        (by simpa using hδ))
    have hcov : ∀ c : Fin q, ∀ i : Fin N, ∃ j : Fin 6, i + J j ∈ T c := by
      intro c i
      have hi := hbound i
      obtain ⟨j, hj⟩ := hcover c (x + d * (i.val : ℝ))
        ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨j, (hmem c _).mpr ?_⟩
      rcases grid_add i (J j) with he | he
      · have he' : ((i + J j).val : ℝ) = (i.val : ℝ) + ((J j).val : ℝ) := by
          exact_mod_cast he
        rw [he', mul_add, ← add_assoc]
        exact hj
      · have he' : ((i + J j).val : ℝ) + (N : ℝ) =
            (i.val : ℝ) + ((J j).val : ℝ) := by exact_mod_cast he
        apply hper
        have he'' := congrArg (fun z : ℝ => d * z) he'
        rw [mul_add, mul_add, hdN] at he''
        rw [show x + d * ((i + J j).val : ℝ) + 360 =
          x + d * (i.val : ℝ) + d * ((J j).val : ℝ) by linarith]
        exact hj
    obtain ⟨c, hc⟩ := grid_count hsize hround T hdis J hcov 0
    refine ⟨c, ?_⟩
    simpa using (hmem c 0).mp hc
  obtain ⟨i, hi⟩ := hall 0 ⟨le_rfl, by norm_num⟩
  have hconst := separated_interval hδ U hsep hall hi
  have hevery : ∀ c : Fin q, i = c := by
    intro c
    obtain ⟨j, hj⟩ := hcover c 0 ⟨le_rfl, by norm_num⟩
    have hb := hbound (J j)
    apply hconst (0 + d * ((J j).val : ℝ)) ⟨by linarith, by linarith⟩ c hj
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  exact hab ((hevery a).symm.trans (hevery b))

private def RotationTests {N : ℕ} (d : ℝ) (J : Fin 6 → Fin N) (φ ε : ℝ) : Prop :=
  ∀ t : ℝ, ∃ C : Set (Euc 2),
    IsConvexBody C ∧ HasMinLightAngle C φ ∧
    ∀ L : Finset (Euc 2), IsFourUnitIllum C L →
      ∃ j : Fin 6, Disjoint (L : Set (Euc 2))
        (openArcDeg (t + d * ((J j).val : ℝ)) (90 - ε))

private lemma finite_rotation_mesh {δ : ℝ} (hδ : 0 < δ) :
    ∃ S : Finset ℝ, S.Nonempty ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 720, ∃ t ∈ S, t < x ∧ x < t + δ := by
  let V : ℝ → Set ℝ := fun t => Set.Ioo t (t + δ)
  have hc : Set.Icc (0 : ℝ) 720 ⊆ ⋃ t : ℝ, V t := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x - δ / 2, by
      change x - δ / 2 < x ∧ x < x - δ / 2 + δ
      constructor <;> linarith⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover V
    (fun _ => isOpen_Ioo) hc
  have hmesh : ∀ x ∈ Set.Icc (0 : ℝ) 720, ∃ t ∈ S, t < x ∧ x < t + δ := by
    intro x hx
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hS hx)
    obtain ⟨htS, hxt⟩ := Set.mem_iUnion.mp ht
    exact ⟨t, htS, hxt⟩
  obtain ⟨t, ht, _⟩ := hmesh 0 ⟨le_rfl, by norm_num⟩
  exact ⟨S, ⟨t, ht⟩, hmesh⟩

set_option maxHeartbeats 800000 in
private lemma chrom_upper_of_tests {q N h : ℕ} [NeZero N]
    (hq : 2 ≤ q) (hsize : N ≤ q * h) (hround : 6 * (h - 1) < N)
    {d : ℝ} (hd : 0 < d) (hdN : d * (N : ℝ) = 360)
    (J : Fin 6 → Fin N) {φ ε : ℝ} (hε : 0 ≤ ε) (hε' : ε < 90)
    (htest : RotationTests d J φ ε) :
    deltaChromatic q φ ≤ ε := by
  by_contra! hbad
  let δ := min ((deltaChromatic q φ - ε) / 4) ((90 - ε) / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ ≤ (deltaChromatic q φ - ε) / 4 := min_le_left _ _
  have hδ₂ : δ ≤ (90 - ε) / 4 := min_le_right _ _
  obtain ⟨S, hSne, hS⟩ := finite_rotation_mesh hδ
  let _ : Nonempty ↥S := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  obtain ⟨m, G, f, he, hc, hsurj, hadj⟩ := multipartite_on_fin hq ↥S
  choose C hC hangle hmiss using htest
  let D : Fin m → Set (Euc 2) := fun v => C (f v).2.val
  have hD : ∀ v, IsConvexBody (D v) ∧ HasMinLightAngle (D v) φ :=
    fun v => ⟨hC _, hangle _⟩
  have hu : deltaBodyAngle φ G ≤ ε + 2 * δ := by
    apply delta_upper_of_family he D hD
    intro L hL
    by_contra! hsmall
    let U : Fin q → ℝ → Prop := fun c x =>
      ∃ v : Fin m, (f v).1 = c ∧
        Disjoint (L v : Set (Euc 2)) (openArcDeg x (90 - ε - δ))
    have hper : ∀ c x, U c (x + 360) → U c x := by
      rintro c x ⟨v, hv, hv'⟩
      exact ⟨v, hv, hv'.mono_right (arc_shift _ _)⟩
    have hsep : ∀ i j x y, U i x → U j y → |x - y| < δ → i = j := by
      rintro i j x y ⟨u, hu, hu'⟩ ⟨v, hv, hv'⟩ hxy
      by_contra hij
      have huv : G.Adj u v := (hadj u v).mpr (by rw [hu, hv]; exact hij)
      have hxy' := abs_lt.mp hxy
      let a := max x y
      have hax : x ≤ a := le_max_left _ _
      have hay : y ≤ a := le_max_right _ _
      have hax' : a ≤ x + δ := max_le (by linarith) (by linarith)
      have hay' : a ≤ y + δ := max_le (by linarith) (by linarith)
      have hgap : Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2))
          (openArcDeg a (90 - (ε + 2 * δ))) := by
        apply Set.disjoint_left.mpr
        intro w hw hw'
        rcases Finset.mem_union.mp hw with hwu | hwv
        · exact Set.disjoint_left.mp hu' hwu
            (arc_mono hax (by linarith) hw')
        · exact Set.disjoint_left.mp hv' hwv
            (arc_mono hay (by linarith) hw')
      have hle := (missed_le_gap (by linarith) (by linarith) hgap).trans
        (edge_le_max L huv)
      linarith
    have hcov : ∀ c x, x ∈ Set.Icc (0 : ℝ) 720 →
        ∃ j : Fin 6, U c (x + d * ((J j).val : ℝ)) := by
      intro c x hx
      obtain ⟨t, ht, htx, hxt⟩ := hS x hx
      obtain ⟨v, hv⟩ := hsurj (c, ⟨t, ht⟩)
      have hv₁ : (f v).1 = c := by rw [hv]
      have hv₂ : (f v).2.val = t := by rw [hv]
      have hLv : IsFourUnitIllum (C t) (L v) := by
        have hh := hL v
        change IsFourUnitIllum (C (f v).2.val) (L v) at hh
        rwa [hv₂] at hh
      obtain ⟨j, hj⟩ := hmiss t (L v) hLv
      refine ⟨j, v, hv₁, hj.mono_right ?_⟩
      apply arc_mono <;> linarith
    exact grid_obstruction hq hsize hround hd hdN hδ J U hper hsep hcov
  have hle := (chrom_le_graph he hc φ).trans hu
  linarith

private def testFive : Fin 6 → Fin 20 := ![0, 2, 7, 9, 14, 15]

private def testSix : Fin 6 → Fin 12 := ![1, 2, 5, 6, 9, 10]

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
    (_hinc : ∀ i j : Fin k, i < j → N i < N j)
    (_hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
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

private lemma circumPoly_mono {k : ℕ} {N : Fin k → ℝ}
    (hinc : ∀ i j : Fin k, i < j → N i < N j) {i j : Fin k} (hij : i ≤ j) : N i ≤ N j := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (hinc i j hlt).le

private lemma circumPoly_no_three_active {k : ℕ} (hk : 3 ≤ k) (N : Fin k → ℝ)
    (hinc : ∀ i j : Fin k, i < j → N i < N j)
    (hspan : N ⟨k - 1, by omega⟩ < N ⟨0, by omega⟩ + 360)
    {z : Euc 2} (hzP : z ∈ circumPoly N)
    {x y w : Fin k} (hxy : x < y) (hyw : y < w)
    (hx : inner ℝ (unitVecDeg (N x)) z = 1)
    (hy : inner ℝ (unitVecDeg (N y)) z = 1)
    (hw : inner ℝ (unitVecDeg (N w)) z = 1) : False := by
  have hk0 : 0 < k := by omega
  have h1 : N x < N y := hinc x y hxy
  have h2 : N y < N w := hinc y w hyw
  have ha1 : N ⟨0, hk0⟩ ≤ N x := circumPoly_mono hinc (Nat.zero_le x.val)
  have ha2 : N w ≤ N ⟨k - 1, by omega⟩ := circumPoly_mono hinc (Nat.le_sub_one_of_lt w.isLt)
  have h3 : N w < N x + 360 := by linarith
  by_cases hxw : N w < N x + 180
  · exact circumPoly_no_skip N hzP rfl rfl rfl h1 h2 hxw hx hw
  by_cases hxy' : N x + 360 < N y + 180
  · exact circumPoly_no_skip N hzP rfl rfl (unitVecDeg_periodic _) h2 h3 hxy' hy hx
  by_cases hyw' : N y + 360 < N w + 180
  · exact circumPoly_no_skip N hzP rfl (unitVecDeg_periodic _)
      (unitVecDeg_periodic _) h3 (by linarith) hyw' hw hy
  push Not at hxw hxy' hyw'
  have hneg_eq : ∀ θ : ℝ, unitVecDeg (θ + 180) = -unitVecDeg θ := fun θ => by
    ext r; fin_cases r <;>
      simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
  have hne1 : N x + 180 ≠ N w := by
    intro heq; rw [← heq, hneg_eq, inner_neg_left, hx] at hw; linarith
  have hne2 : N x + 180 ≠ N y := by
    intro heq; rw [← heq, hneg_eq, inner_neg_left, hx] at hy; linarith
  have hne3 : N y + 180 ≠ N w := by
    intro heq; rw [← heq, hneg_eq, inner_neg_left, hy] at hw; linarith
  have hlt1 : N y < N x + 180 := lt_of_le_of_ne (by linarith) (Ne.symm hne2)
  have hlt2 : N x + 180 < N w := lt_of_le_of_ne hxw hne1
  have hlt3 : N w < N y + 180 := lt_of_le_of_ne (by linarith) (Ne.symm hne3)
  obtain ⟨ha, hb, hc, _, hcomb⟩ := unitVecDeg_between_comb hlt1 hlt2 hlt3
  have hin := congrArg (fun u : Euc 2 => inner ℝ u z) hcomb
  simp only [inner_add_left, inner_smul_left, conj_trivial, hneg_eq, inner_neg_left,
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
  by_cases hother : ∃ j : Fin k, j ≠ i₀ ∧ inner ℝ (unitVecDeg (N j)) z = 1
  · obtain ⟨j₀, hj₀ne, hj₀⟩ := hother
    have hpair : ∀ (a b : Fin k), a < b →
        inner ℝ (unitVecDeg (N a)) z = 1 → inner ℝ (unitVecDeg (N b)) z = 1 →
        b = cycNext hk0 a ∨ a = cycNext hk0 b := by
      intro a b hab ha hb
      have hlt : N a < N b := hinc a b hab
      have ha1 : N ⟨0, hk0⟩ ≤ N a := circumPoly_mono hinc (Nat.zero_le a.val)
      have hb2 : N b ≤ N ⟨k - 1, by omega⟩ := circumPoly_mono hinc (Nat.le_sub_one_of_lt b.isLt)
      have hspan_ab : N b < N a + 360 := by linarith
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
        simp [hlt_k]; ext; exact hval
      · right
        have hno_out : ∀ m : Fin k, ¬ (m < a ∨ b < m) := by
          intro m hm
          rcases hm with hma | hbm
          · have hm0 : N ⟨0, hk0⟩ ≤ N m := circumPoly_mono hinc (Nat.zero_le m.val)
            exact circumPoly_no_skip N hzP rfl (unitVecDeg_periodic _)
              (unitVecDeg_periodic _)
              (by linarith) (by linarith [hinc m a hma]) (by linarith) hb ha
          · have hmk : N m ≤ N ⟨k - 1, by omega⟩ :=
              circumPoly_mono hinc (Nat.le_sub_one_of_lt m.isLt)
            exact circumPoly_no_skip N hzP rfl rfl (unitVecDeg_periodic _)
              (hinc b m hbm) (by linarith) (by linarith) hb ha
        have ha0 : a.val = 0 := by
          by_contra hne
          exact hno_out ⟨0, hk0⟩ (Or.inl (Nat.pos_of_ne_zero hne))
        have hbk : b.val = k - 1 := by
          by_contra hne
          exact hno_out ⟨k - 1, by omega⟩
            (Or.inr (Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt b.isLt) hne))
        unfold cycNext
        have hnot : ¬ b.val + 1 < k := by omega
        simp [hnot]; ext; exact ha0
    have hno3 : ∀ m : Fin k, m ≠ i₀ → m ≠ j₀ → inner ℝ (unitVecDeg (N m)) z = 1 → False := by
      intro m hmi hmj hm
      rcases lt_or_gt_of_ne hj₀ne with hji | hij
      · rcases lt_or_gt_of_ne hmi with hmi' | him'
        · rcases lt_or_gt_of_ne hmj with hmj' | hjm'
          · exact circumPoly_no_three_active hk N hinc hspan hzP hmj' hji hm hj₀ hi₀
          · exact circumPoly_no_three_active hk N hinc hspan hzP hjm' hmi' hj₀ hm hi₀
        · exact circumPoly_no_three_active hk N hinc hspan hzP hji him' hj₀ hi₀ hm
      · rcases lt_or_gt_of_ne hmi with hmi' | him'
        · exact circumPoly_no_three_active hk N hinc hspan hzP hmi' hij hm hi₀ hj₀
        · rcases lt_or_gt_of_ne hmj with hmj' | hjm'
          · exact circumPoly_no_three_active hk N hinc hspan hzP him' hmj' hi₀ hm hj₀
          · exact circumPoly_no_three_active hk N hinc hspan hzP hij hjm' hi₀ hj₀ hm
    have hpair_sym : j₀ = cycNext hk0 i₀ ∨ i₀ = cycNext hk0 j₀ := by
      rcases lt_or_gt_of_ne hj₀ne with hji | hij
      · exact (hpair j₀ i₀ hji hj₀ hi₀).symm
      · exact hpair i₀ j₀ hij hi₀ hj₀
    rcases hpair_sym with h1 | h1
    · refine ⟨i₀, fun m hm => ?_⟩
      by_cases hmi : m = i₀
      · exact Or.inl hmi
      by_cases hmj : m = j₀
      · exact Or.inr (hmj.trans h1)
      exact (hno3 m hmi hmj hm).elim
    · refine ⟨j₀, fun m hm => ?_⟩
      by_cases hmj : m = j₀
      · exact Or.inl hmj
      by_cases hmi : m = i₀
      · exact Or.inr (hmi.trans h1)
      exact (hno3 m hmi hmj hm).elim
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
    · have : i = ⟨k - 1, by omega⟩ := by ext; dsimp; have := i.isLt; omega
      rw [this]; exact hspan
  rcases hi j hj with hji | hjc
  · rw [hji, unitVecDeg_inner]
    have heq : Real.cos (degToRad (N i - ψ)) = Real.cos (degToRad (ψ - N i)) := by
      rw [show degToRad (N i - ψ) = -degToRad (ψ - N i) by unfold degToRad; ring, Real.cos_neg]
    rw [heq]
    exact cos_deg_neg_of_Ioo (by linarith) (by linarith)
  · rw [hjc, ← unitVecDeg_cycNextAngle hk0 N i, unitVecDeg_inner]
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
      v ∈ openArcDeg (cycNextAngle (by omega) N i + 90) (180 - (cycNextAngle (by omega) N i - N i)) := by
  have hk0 : 0 < k := by omega
  have hni_lt : N i < cycNextAngle hk0 N i := by
    unfold cycNextAngle
    split_ifs with h
    · exact hinc i ⟨i.val + 1, h⟩ (Nat.lt_succ_self _)
    · have : i = ⟨k - 1, by omega⟩ := by ext; dsimp; have := i.isLt; omega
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
    -- Shift `N j` into `(m - 180, m + 180]` and show `h ≤ |θ - m| ≤ 180`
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
      -- Show `N i < N j + 360 * (-q) < cycNextAngle hk0 N i` is impossible
      have h0_le : N ⟨0, hk0⟩ ≤ N j := circumPoly_mono hinc (Nat.zero_le j.val)
      have hj_le : N j ≤ N ⟨k - 1, by omega⟩ := circumPoly_mono hinc (Nat.le_sub_one_of_lt j.isLt)
      have h0_le_i : N ⟨0, hk0⟩ ≤ N i := circumPoly_mono hinc (Nat.zero_le i.val)
      have hi_le : N i ≤ N ⟨k - 1, by omega⟩ := circumPoly_mono hinc (Nat.le_sub_one_of_lt i.isLt)
      unfold cycNextAngle at h2
      split_ifs at h2 with hi_lt
      · have hnext_le : N ⟨i.val + 1, hi_lt⟩ ≤ N ⟨k - 1, by omega⟩ :=
          circumPoly_mono hinc (by show i.val + 1 ≤ k - 1; omega)
        have hq0 : q = 0 := by
          have : -1 < (q : ℝ) ∧ (q : ℝ) < 1 := by
            dsimp [θ] at h1 h2
            constructor <;> linarith
          have hq1 : (-1 : ℤ) < q := by exact_mod_cast this.1
          have hq2 : q < (1 : ℤ) := by exact_mod_cast this.2
          omega
        dsimp [θ] at h1 h2
        rw [hq0, Int.cast_zero, mul_zero, sub_zero] at h1 h2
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
      · have hi_last : i = ⟨k - 1, by omega⟩ := by ext; dsimp; have := i.isLt; omega
        rw [hi_last] at h1
        have hq01 : q = 0 ∨ q = -1 := by
          have : -2 < (q : ℝ) ∧ (q : ℝ) < 1 := by
            dsimp [θ] at h1 h2; constructor <;> linarith
          have hq1 : (-2 : ℤ) < q := by exact_mod_cast this.1
          have hq2 : q < (1 : ℤ) := by exact_mod_cast this.2
          omega
        dsimp [θ] at h1 h2
        rcases hq01 with hq0 | hqm1
        · rw [hq0, Int.cast_zero, mul_zero, sub_zero] at h1; linarith
        · rw [hqm1, Int.cast_neg, Int.cast_one, mul_neg, mul_one, sub_neg_eq_add] at h2; linarith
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
  rw [inner_add_right, hz_i, inner_smul_right] at hlt_i
  rw [inner_add_right, hz_next, inner_smul_right] at hlt_next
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

private lemma triangle54_tests (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 6) :
    RotationTests 18 testFive (54 + ε) ε := by
  intro t
  let A : Fin 6 → Set (Euc 2) := fun j => openArcDeg (t + 18 * ((testFive j).val : ℝ)) (90 - ε)
  have hA_eq :
      A 0 = openArcDeg t (90 - ε) ∧
      A 1 = openArcDeg (t + 36) (90 - ε) ∧
      A 2 = openArcDeg (t + 126) (90 - ε) ∧
      A 3 = openArcDeg (t + 162) (90 - ε) ∧
      A 4 = openArcDeg (t + 252) (90 - ε) ∧
      A 5 = openArcDeg (t + 270) (90 - ε) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [A, testFive] <;> ring_nf
  have hany : ∀ v : Euc 2, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 2 := by
    intro v
    apply card_filter_fin6_le_two_of_even_odd
    · rw [hA_eq.1, hA_eq.2.2.1, hA_eq.2.2.2.2.1]
      exact ⟨openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith)⟩
    · rw [hA_eq.2.1, hA_eq.2.2.2.1, hA_eq.2.2.2.2.2]
      exact ⟨openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith)⟩
  let I₁ := openArcDeg (t + 216 - ε) (54 + ε)
  let I₂ := openArcDeg (t + 342 - ε) (54 + ε)
  let I₃ := openArcDeg (t + 90) 72
  have hd12 : Disjoint I₁ I₂ := openArcDeg_disjoint_of_len (by linarith) (by linarith)
  have hd13 : Disjoint I₁ I₃ := (openArcDeg_disjoint_of_len (by linarith) (by linarith)).symm
  have hd23 : Disjoint I₂ I₃ := by
    have hI₃ : I₃ = openArcDeg (t + 450) 72 := by
      have := (openArcDeg_shift (t + 90) 72 1).symm
      convert this using 1; ring_nf
    rw [hI₃]
    exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
  have h1 : ∀ v ∈ I₁, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({3, 4} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · exfalso; change v ∈ A 0 at hjv; rw [hA_eq.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 1 at hjv; rw [hA_eq.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 2 at hjv; rw [hA_eq.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
      · decide
      · exfalso; change v ∈ A 5 at hjv; rw [hA_eq.2.2.2.2.2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd34 : Disjoint (A 3) (A 4) := by
      rw [hA_eq.2.2.2.1, hA_eq.2.2.2.2.1]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  have h2 : ∀ v ∈ I₂, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({0, 5} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · decide
      · exfalso; change v ∈ A 1 at hjv; rw [hA_eq.2.1] at hjv
        have hA1 : openArcDeg (t + 36) (90 - ε) = openArcDeg (t + 396) (90 - ε) := by
          have := (openArcDeg_shift (t + 36) (90 - ε) 1).symm
          convert this using 1; ring_nf
        rw [hA1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 2 at hjv; rw [hA_eq.2.2.1] at hjv
        have hA2 : openArcDeg (t + 126) (90 - ε) = openArcDeg (t + 486) (90 - ε) := by
          have := (openArcDeg_shift (t + 126) (90 - ε) 1).symm
          convert this using 1; ring_nf
        rw [hA2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 3 at hjv; rw [hA_eq.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 4 at hjv; rw [hA_eq.2.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd50 : Disjoint (A 5) (A 0) := by
      rw [hA_eq.2.2.2.2.2, hA_eq.1]
      have hA0 : openArcDeg t (90 - ε) = openArcDeg (t + 360) (90 - ε) := by
        have := (openArcDeg_shift t (90 - ε) 1).symm
        convert this using 1; ring_nf
      rw [hA0]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  have h3 : ∀ v ∈ I₃, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({1, 2} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · exfalso; change v ∈ A 0 at hjv; rw [hA_eq.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
      · decide
      · exfalso; change v ∈ A 3 at hjv; rw [hA_eq.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 4 at hjv; rw [hA_eq.2.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 5 at hjv; rw [hA_eq.2.2.2.2.2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd12' : Disjoint (A 1) (A 2) := by
      rw [hA_eq.2.1, hA_eq.2.2.1]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  rcases hε.eq_or_lt with rfl | hεpos
  · let N : Fin 3 → ℝ := ![t, t + 126, t + 252]
    have hinc : ∀ i j : Fin 3, i < j → N i < N j := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [N] <;> linarith
    have hspan : N ⟨2, by omega⟩ < N ⟨0, by omega⟩ + 360 := by simp [N]; linarith
    have hgap : ∀ i : Fin 3, cycNextAngle (by omega) N i - N i ≤ 180 - (54 + 0) := by
      intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
    refine ⟨circumPoly N,
      circumPoly_isConvexBody (by decide) N (by linarith) (by linarith) hinc hspan hgap,
      circumPoly_hasMinLightAngle (by decide) N (by linarith) (by linarith) hinc hspan hgap, ?_⟩
    intro L hL
    obtain ⟨z₁, hz₁, hhit₁⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 0
      (by norm_num [cycNextAngle, N])
    obtain ⟨z₂, hz₂, hhit₂⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 1
      (by norm_num [cycNextAngle, N])
    obtain ⟨z₃, hz₃, hhit₃⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 2
      (by norm_num [cycNextAngle, N])
    obtain ⟨v₁, hv₁L, hv₁ill⟩ := hL.2.2 z₁ hz₁
    obtain ⟨v₂, hv₂L, hv₂ill⟩ := hL.2.2 z₂ hz₂
    obtain ⟨v₃, hv₃L, hv₃ill⟩ := hL.2.2 z₃ hz₃
    have hm1 : v₁ ∈ I₁ := by
      have h := hhit₁ v₁ (hL.2.1 v₁ hv₁L) hv₁ill
      have heq : openArcDeg (cycNextAngle (by omega) N 0 + 90)
          (180 - (cycNextAngle (by omega) N 0 - N 0)) = I₁ := by
        dsimp [cycNextAngle, N, I₁]; congr 1 <;> ring
      rwa [heq] at h
    have hm2 : v₂ ∈ I₂ := by
      have h := hhit₂ v₂ (hL.2.1 v₂ hv₂L) hv₂ill
      have heq : openArcDeg (cycNextAngle (by omega) N 1 + 90)
          (180 - (cycNextAngle (by omega) N 1 - N 1)) = I₂ := by
        dsimp [cycNextAngle, N, I₂]; congr 1 <;> ring
      rwa [heq] at h
    have hm3 : v₃ ∈ I₃ := by
      have h := hhit₃ v₃ (hL.2.1 v₃ hv₃L) hv₃ill
      have hsh : openArcDeg (t + 450) 72 = I₃ := by
        have := openArcDeg_shift (t + 90) 72 1
        convert this using 1; ring_nf
      have heq : openArcDeg (cycNextAngle (by omega) N 2 + 90)
          (180 - (cycNextAngle (by omega) N 2 - N 2)) = openArcDeg (t + 450) 72 := by
        dsimp [cycNextAngle, N]; congr 1 <;> ring
      rw [heq, hsh] at h; exact h
    exact six_tests_miss_of_three_compulsory hL.1 hd12 hd13 hd23
      ⟨v₁, hv₁L, hm1⟩ ⟨v₂, hv₂L, hm2⟩ ⟨v₃, hv₃L, hm3⟩ h1 h2 h3 hany
  · let N : Fin 5 → ℝ := ![t, t + 126 - ε, t + 126, t + 252 - ε, t + 252]
    have hinc : ∀ i j : Fin 5, i < j → N i < N j := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [N] <;> linarith
    have hspan : N ⟨4, by omega⟩ < N ⟨0, by omega⟩ + 360 := by simp [N]; linarith
    have hgap : ∀ i : Fin 5, cycNextAngle (by omega) N i - N i ≤ 180 - (54 + ε) := by
      intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
    refine ⟨circumPoly N,
      circumPoly_isConvexBody (by decide) N (by linarith) (by linarith) hinc hspan hgap,
      circumPoly_hasMinLightAngle (by decide) N (by linarith) (by linarith) hinc hspan hgap, ?_⟩
    intro L hL
    obtain ⟨z₁, hz₁, hhit₁⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 0
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₂, hz₂, hhit₂⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 2
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₃, hz₃, hhit₃⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 4
      (by norm_num [cycNextAngle, N])
    obtain ⟨v₁, hv₁L, hv₁ill⟩ := hL.2.2 z₁ hz₁
    obtain ⟨v₂, hv₂L, hv₂ill⟩ := hL.2.2 z₂ hz₂
    obtain ⟨v₃, hv₃L, hv₃ill⟩ := hL.2.2 z₃ hz₃
    have hm1 : v₁ ∈ I₁ := by
      have h := hhit₁ v₁ (hL.2.1 v₁ hv₁L) hv₁ill
      have heq : openArcDeg (cycNextAngle (by omega) N 0 + 90)
          (180 - (cycNextAngle (by omega) N 0 - N 0)) = I₁ := by
        dsimp [cycNextAngle, N, I₁]; congr 1 <;> ring
      rwa [heq] at h
    have hm2 : v₂ ∈ I₂ := by
      have h := hhit₂ v₂ (hL.2.1 v₂ hv₂L) hv₂ill
      have heq : openArcDeg (cycNextAngle (by omega) N 2 + 90)
          (180 - (cycNextAngle (by omega) N 2 - N 2)) = I₂ := by
        dsimp [cycNextAngle, N, I₂]; congr 1 <;> ring
      rwa [heq] at h
    have hm3 : v₃ ∈ I₃ := by
      have h := hhit₃ v₃ (hL.2.1 v₃ hv₃L) hv₃ill
      have hsh : openArcDeg (t + 450) 72 = I₃ := by
        have := openArcDeg_shift (t + 90) 72 1
        convert this using 1; ring_nf
      have heq : openArcDeg (cycNextAngle (by omega) N 4 + 90)
          (180 - (cycNextAngle (by omega) N 4 - N 4)) = openArcDeg (t + 450) 72 := by
        dsimp [cycNextAngle, N]; congr 1 <;> ring
      rw [heq, hsh] at h; exact h
    exact six_tests_miss_of_three_compulsory hL.1 hd12 hd13 hd23
      ⟨v₁, hv₁L, hm1⟩ ⟨v₂, hv₂L, hm2⟩ ⟨v₃, hv₃L, hm3⟩ h1 h2 h3 hany

private lemma equilateral_tests (ε : ℝ) (hε : 0 ≤ ε) (hε' : ε ≤ 30) :
    RotationTests 30 testSix (60 + ε) ε := by
  intro t
  let A : Fin 6 → Set (Euc 2) := fun j => openArcDeg (t + 30 * ((testSix j).val : ℝ)) (90 - ε)
  have hA_eq :
      A 0 = openArcDeg (t + 30) (90 - ε) ∧
      A 1 = openArcDeg (t + 60) (90 - ε) ∧
      A 2 = openArcDeg (t + 150) (90 - ε) ∧
      A 3 = openArcDeg (t + 180) (90 - ε) ∧
      A 4 = openArcDeg (t + 270) (90 - ε) ∧
      A 5 = openArcDeg (t + 300) (90 - ε) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [A, testSix] <;> ring_nf
  have hany : ∀ v : Euc 2, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 2 := by
    intro v
    apply card_filter_fin6_le_two_of_even_odd
    · rw [hA_eq.1, hA_eq.2.2.1, hA_eq.2.2.2.2.1]
      exact ⟨openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith)⟩
    · rw [hA_eq.2.1, hA_eq.2.2.2.1, hA_eq.2.2.2.2.2]
      exact ⟨openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith),
        openArcDeg_disjoint_of_len (by linarith) (by linarith)⟩
  let I₁ := openArcDeg (t + 240 - ε) (60 + ε)
  let I₂ := openArcDeg (t + 360 - ε) (60 + ε)
  let I₃ := openArcDeg (t + 120 - ε) (60 + ε)
  have hd12 : Disjoint I₁ I₂ := openArcDeg_disjoint_of_len (by linarith) (by linarith)
  have hd13 : Disjoint I₁ I₃ := (openArcDeg_disjoint_of_len (by linarith) (by linarith)).symm
  have hd23 : Disjoint I₂ I₃ := by
    have hI₃ : I₃ = openArcDeg (t + 480 - ε) (60 + ε) := by
      have := (openArcDeg_shift (t + 120 - ε) (60 + ε) 1).symm
      convert this using 1; ring_nf
    rw [hI₃]
    exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
  have h1 : ∀ v ∈ I₁, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({3, 4} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · exfalso; change v ∈ A 0 at hjv; rw [hA_eq.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 1 at hjv; rw [hA_eq.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 2 at hjv; rw [hA_eq.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
      · decide
      · exfalso; change v ∈ A 5 at hjv; rw [hA_eq.2.2.2.2.2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd34 : Disjoint (A 3) (A 4) := by
      rw [hA_eq.2.2.2.1, hA_eq.2.2.2.2.1]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  have h2 : ∀ v ∈ I₂, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({0, 5} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · decide
      · exfalso; change v ∈ A 1 at hjv; rw [hA_eq.2.1] at hjv
        have hA1 : openArcDeg (t + 60) (90 - ε) = openArcDeg (t + 420) (90 - ε) := by
          have := (openArcDeg_shift (t + 60) (90 - ε) 1).symm
          convert this using 1; ring_nf
        rw [hA1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 2 at hjv; rw [hA_eq.2.2.1] at hjv
        have hA2 : openArcDeg (t + 150) (90 - ε) = openArcDeg (t + 510) (90 - ε) := by
          have := (openArcDeg_shift (t + 150) (90 - ε) 1).symm
          convert this using 1; ring_nf
        rw [hA2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 3 at hjv; rw [hA_eq.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · exfalso; change v ∈ A 4 at hjv; rw [hA_eq.2.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd50 : Disjoint (A 5) (A 0) := by
      rw [hA_eq.2.2.2.2.2, hA_eq.1]
      have hA0 : openArcDeg (t + 30) (90 - ε) = openArcDeg (t + 390) (90 - ε) := by
        have := (openArcDeg_shift (t + 30) (90 - ε) 1).symm
        convert this using 1; ring_nf
      rw [hA0]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  have h3 : ∀ v ∈ I₃, (Finset.univ.filter fun j : Fin 6 => v ∈ A j).card ≤ 1 := by
    intro v hv
    have hsub : (Finset.univ.filter fun j : Fin 6 => v ∈ A j) ⊆ ({1, 2} : Finset (Fin 6)).filter
        fun j => v ∈ A j := by
      intro j hj
      have hjv : v ∈ A j := (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨?_, hjv⟩
      fin_cases j
      · exfalso; change v ∈ A 0 at hjv; rw [hA_eq.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hjv hv
      · decide
      · decide
      · exfalso; change v ∈ A 3 at hjv; rw [hA_eq.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 4 at hjv; rw [hA_eq.2.2.2.2.1] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
      · exfalso; change v ∈ A 5 at hjv; rw [hA_eq.2.2.2.2.2] at hjv
        exact Set.disjoint_left.mp (openArcDeg_disjoint_of_len (by linarith) (by linarith)) hv hjv
    refine (Finset.card_le_card hsub).trans ?_
    apply card_filter_le_one_of_pairwise_disjoint
    intro a ha b hb hab
    have hd12' : Disjoint (A 1) (A 2) := by
      rw [hA_eq.2.1, hA_eq.2.2.1]
      exact openArcDeg_disjoint_of_len (by linarith) (by linarith)
    fin_cases a <;> fin_cases b <;> simp_all [Disjoint.symm]
  rcases hε.eq_or_lt with rfl | hεpos
  · let N : Fin 3 → ℝ := ![t + 30, t + 150, t + 270]
    have hinc : ∀ i j : Fin 3, i < j → N i < N j := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [N] <;> linarith
    have hspan : N ⟨2, by omega⟩ < N ⟨0, by omega⟩ + 360 := by simp [N]; linarith
    have hgap : ∀ i : Fin 3, cycNextAngle (by omega) N i - N i ≤ 180 - (60 + 0) := by
      intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
    refine ⟨circumPoly N,
      circumPoly_isConvexBody (by decide) N (by linarith) (by linarith) hinc hspan hgap,
      circumPoly_hasMinLightAngle (by decide) N (by linarith) (by linarith) hinc hspan hgap, ?_⟩
    intro L hL
    obtain ⟨z₁, hz₁, hhit₁⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 0
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₂, hz₂, hhit₂⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 1
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₃, hz₃, hhit₃⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 2
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨v₁, hv₁L, hv₁ill⟩ := hL.2.2 z₁ hz₁
    obtain ⟨v₂, hv₂L, hv₂ill⟩ := hL.2.2 z₂ hz₂
    obtain ⟨v₃, hv₃L, hv₃ill⟩ := hL.2.2 z₃ hz₃
    have hm1 : v₁ ∈ I₁ := by
      have h := hhit₁ v₁ (hL.2.1 v₁ hv₁L) hv₁ill
      have heq : openArcDeg (cycNextAngle (by omega) N 0 + 90)
          (180 - (cycNextAngle (by omega) N 0 - N 0)) = I₁ := by
        dsimp [cycNextAngle, N, I₁]; congr 1 <;> ring
      rwa [heq] at h
    have hm2 : v₂ ∈ I₂ := by
      have h := hhit₂ v₂ (hL.2.1 v₂ hv₂L) hv₂ill
      have heq : openArcDeg (cycNextAngle (by omega) N 1 + 90)
          (180 - (cycNextAngle (by omega) N 1 - N 1)) = I₂ := by
        dsimp [cycNextAngle, N, I₂]; congr 1 <;> ring
      rwa [heq] at h
    have hm3 : v₃ ∈ I₃ := by
      have h := hhit₃ v₃ (hL.2.1 v₃ hv₃L) hv₃ill
      have hsh : openArcDeg (t + 480) 60 = I₃ := by
        have := openArcDeg_shift (t + 120) 60 1
        have h1 : openArcDeg (t + 120 + 360 * ((1 : ℤ) : ℝ)) 60 = openArcDeg (t + 480) 60 := by
          congr 1; push_cast; ring
        have h2 : openArcDeg (t + 120) 60 = I₃ := by dsimp [I₃]; congr 1 <;> ring
        rw [← h1, this, h2]
      have heq : openArcDeg (cycNextAngle (by omega) N 2 + 90)
          (180 - (cycNextAngle (by omega) N 2 - N 2)) = openArcDeg (t + 480) 60 := by
        dsimp [cycNextAngle, N]; congr 1 <;> ring
      rw [heq, hsh] at h; exact h
    exact six_tests_miss_of_three_compulsory hL.1 hd12 hd13 hd23
      ⟨v₁, hv₁L, hm1⟩ ⟨v₂, hv₂L, hm2⟩ ⟨v₃, hv₃L, hm3⟩ h1 h2 h3 hany
  · let N : Fin 6 → ℝ := ![t + 30, t + 150 - ε, t + 150, t + 270 - ε, t + 270, t + 390 - ε]
    have hinc : ∀ i j : Fin 6, i < j → N i < N j := by
      intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [N] <;> linarith
    have hspan : N ⟨5, by omega⟩ < N ⟨0, by omega⟩ + 360 := by simp [N]; linarith
    have hgap : ∀ i : Fin 6, cycNextAngle (by omega) N i - N i ≤ 180 - (60 + ε) := by
      intro i; fin_cases i <;> simp [cycNextAngle, N] <;> linarith
    refine ⟨circumPoly N,
      circumPoly_isConvexBody (by decide) N (by linarith) (by linarith) hinc hspan hgap,
      circumPoly_hasMinLightAngle (by decide) N (by linarith) (by linarith) hinc hspan hgap, ?_⟩
    intro L hL
    obtain ⟨z₁, hz₁, hhit₁⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 0
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₂, hz₂, hhit₂⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 2
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨z₃, hz₃, hhit₃⟩ := circumPoly_corner_must_hit (by decide) N hinc hspan 4
      (by simp [cycNextAngle, N]; linarith)
    obtain ⟨v₁, hv₁L, hv₁ill⟩ := hL.2.2 z₁ hz₁
    obtain ⟨v₂, hv₂L, hv₂ill⟩ := hL.2.2 z₂ hz₂
    obtain ⟨v₃, hv₃L, hv₃ill⟩ := hL.2.2 z₃ hz₃
    have hm1 : v₁ ∈ I₁ := by
      have h := hhit₁ v₁ (hL.2.1 v₁ hv₁L) hv₁ill
      have heq : openArcDeg (cycNextAngle (by omega) N 0 + 90)
          (180 - (cycNextAngle (by omega) N 0 - N 0)) = I₁ := by
        dsimp [cycNextAngle, N, I₁]; congr 1 <;> ring
      rwa [heq] at h
    have hm2 : v₂ ∈ I₂ := by
      have h := hhit₂ v₂ (hL.2.1 v₂ hv₂L) hv₂ill
      have heq : openArcDeg (cycNextAngle (by omega) N 2 + 90)
          (180 - (cycNextAngle (by omega) N 2 - N 2)) = I₂ := by
        dsimp [cycNextAngle, N, I₂]; congr 1 <;> ring
      rwa [heq] at h
    have hm3 : v₃ ∈ I₃ := by
      have h := hhit₃ v₃ (hL.2.1 v₃ hv₃L) hv₃ill
      have hsh : openArcDeg (t + 480 - ε) (60 + ε) = I₃ := by
        have := openArcDeg_shift (t + 120 - ε) (60 + ε) 1
        convert this using 1; ring_nf
      have heq : openArcDeg (cycNextAngle (by omega) N 4 + 90)
          (180 - (cycNextAngle (by omega) N 4 - N 4)) = openArcDeg (t + 480 - ε) (60 + ε) := by
        dsimp [cycNextAngle, N]; congr 1 <;> ring
      rw [heq, hsh] at h; exact h
    exact six_tests_miss_of_three_compulsory hL.1 hd12 hd13 hd23
      ⟨v₁, hv₁L, hm1⟩ ⟨v₂, hv₂L, hm2⟩ ⟨v₃, hv₃L, hm3⟩ h1 h2 h3 hany

private lemma tests_mono {N : ℕ} {d φ ψ ε : ℝ} {J : Fin 6 → Fin N}
    (ht : RotationTests d J φ ε) (hle : ψ ≤ φ) :
    RotationTests d J ψ ε := by
  intro t
  obtain ⟨C, hC, hφ, hL⟩ := ht t
  exact ⟨C, hC, min_angle_mono hφ hle, hL⟩

private lemma five_zero (φ : ℝ) (_hφ : 0 < φ) (hφ' : φ ≤ 54) :
    deltaChromatic 5 φ = 0 := by
  apply le_antisymm _ (chrom_nonneg (by decide) φ)
  apply chrom_upper_of_tests (N := 20) (h := 4) (d := 18)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    testFive (by norm_num) (by norm_num)
  exact tests_mono (triangle54_tests 0 (by norm_num) (by norm_num)) (by linarith)

private lemma five_upper (φ : ℝ) (hφ : 54 < φ) (hφ' : φ ≤ 90) :
    deltaChromatic 5 φ ≤ 15 * (φ - 54) := by
  by_cases h : φ ≤ 60
  · have hε : 0 ≤ φ - 54 := by linarith
    have hε' : φ - 54 ≤ 6 := by linarith
    have ht := triangle54_tests (φ - 54) hε hε'
    rw [show 54 + (φ - 54) = φ by ring] at ht
    have hu : deltaChromatic 5 φ ≤ φ - 54 :=
      chrom_upper_of_tests (h := 4) (by decide) (by decide) (by decide)
        (by norm_num) (by norm_num) testFive hε (by linarith) ht
    linarith
  · have hu := chrom_le_ninety (q := 5) (by decide) φ
    linarith

private lemma six_zero (φ : ℝ) (_hφ : 0 < φ) (hφ' : φ ≤ 60) :
    deltaChromatic 6 φ = 0 := by
  apply le_antisymm _ (chrom_nonneg (by decide) φ)
  apply chrom_upper_of_tests (N := 12) (h := 2) (d := 30)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    testSix (by norm_num) (by norm_num)
  exact tests_mono (equilateral_tests 0 (by norm_num) (by norm_num)) (by linarith)

private lemma six_upper (φ : ℝ) (hφ : 60 < φ) (hφ' : φ ≤ 90) :
    deltaChromatic 6 φ ≤ φ - 60 := by
  have hε : 0 ≤ φ - 60 := by linarith
  have hε' : φ - 60 ≤ 30 := by linarith
  have ht := equilateral_tests (φ - 60) hε hε'
  rw [show 60 + (φ - 60) = φ by ring] at ht
  exact chrom_upper_of_tests (h := 2) (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) testSix hε (by linarith) ht

private lemma singleton_matching {n : ℕ} {B : Set (Euc n)}
    {p q : Euc n} (hp : p ∈ vertSet B) (hq : q ∈ vertSet B)
    (hpq : p ≠ q) (hc : AreCompatible B p q) :
    HasCompatibleMatching B 1 := by
  refine ⟨fun _ => p, fun _ => q, (fun _ => ⟨hp, hq, hc⟩), ?_⟩
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => exact congrArg Sum.inl (Subsingleton.elim i j)
    | inr j => exact (hpq hij).elim
  | inr i =>
    cases j with
    | inl j => exact (hpq hij.symm).elim
    | inr j => exact congrArg Sum.inr (Subsingleton.elim i j)

private lemma base_parallelotope_of_matching_bound {n : ℕ} (hn : 1 ≤ n)
    {B : Set (Euc n)} (hB : IsConvexBody B) (hpoly : IsPolytope B)
    (hv : (vertSet B).ncard ≤ 2 ^ n)
    (hbound : ∀ {m : ℕ}, HasCompatibleMatching B m →
      2 ^ (n + 2) + 2 * m ≤ 4 * (vertSet B).ncard)
    {m : ℕ} (hm : HasCompatibleMatching B m) :
    IsParallelotope B := by
  have _ : NeZero n := ⟨by omega⟩
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
    rw [pow_add]
    ring
  have hcard : (vertSet B).ncard = 2 ^ n := by
    have := hbound hm
    omega
  have hfinite : (vertSet B).Finite := hpoly.extremePoints_finite
  let X := hfinite.toFinset
  have hX : (X : Set (Euc n)) = vertSet B := by
    simp [X]
  have hXcard : X.card = 2 ^ n := by
    rw [← Set.ncard_coe_finset, hX, hcard]
  have hXsub : (X : Set (Euc n)) ⊆ frontier B := by
    rw [hX]
    exact hB.extremePoints_subset_frontier
  have hant : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal B x y := by
    intro x hx y hy hxy
    apply (not_areCompatible_iff_areAntipodal hB (hXsub hx) (hXsub hy) hxy).mp
    intro hc
    have hx' : x ∈ vertSet B := hX ▸ (show x ∈ (X : Set (Euc n)) from hx)
    have hy' : y ∈ vertSet B := hX ▸ (show y ∈ (X : Set (Euc n)) from hy)
    have h := hbound (singleton_matching hx' hy' hxy hc)
    omega
  exact (danzer_grunbaum hn hB hXsub hXcard hant).2.1

/-! ### Fiber isometry transfer, regular hexagon cover, and gap-to-cap margin -/

private lemma unitVecDeg_zero : unitVecDeg 0 = WithLp.toLp 2 ![1, 0] := by
  ext i; fin_cases i <;> simp [unitVecDeg, degToRad]

private lemma unitVecDeg_ninety : unitVecDeg 90 = WithLp.toLp 2 ![0, 1] := by
  ext i; fin_cases i <;> simp [unitVecDeg, degToRad_90]

private lemma unitVecDeg_decomp (θ : ℝ) :
    unitVecDeg θ = Real.cos (degToRad θ) • unitVecDeg 0 + Real.sin (degToRad θ) • unitVecDeg 90 := by
  ext i; fin_cases i <;> simp [unitVecDeg, degToRad_90, show degToRad 0 = 0 by unfold degToRad; ring]

private lemma linearIsometry_Euc2_openArcDeg (T : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (a L : ℝ) :
    ∃ a' : ℝ, T '' openArcDeg a L = openArcDeg a' L := by
  have hn0 : ‖T (unitVecDeg 0)‖ = 1 := by rw [T.norm_map, unitVecDeg_norm]
  have hn90 : ‖T (unitVecDeg 90)‖ = 1 := by rw [T.norm_map, unitVecDeg_norm]
  obtain ⟨α, _, hα⟩ := exists_angle_unitVecDeg hn0
  obtain ⟨β₀, _, hβ₀⟩ := exists_angle_unitVecDeg hn90
  -- Shift `β₀` into `(α - 180, α + 180]`
  let q : ℤ := ⌈(β₀ - (α + 180)) / 360⌉
  let β : ℝ := β₀ - 360 * (q : ℝ)
  have hβ1 : α - 180 < β := by
    have := Int.ceil_lt_add_one ((β₀ - (α + 180)) / 360); dsimp [β, q]; linarith
  have hβ2 : β ≤ α + 180 := by
    have := Int.le_ceil ((β₀ - (α + 180)) / 360); dsimp [β, q]; linarith
  have hβ : T (unitVecDeg 90) = unitVecDeg β := by
    rw [hβ₀]; have := angle_period β q; simpa [β, sub_add_cancel] using this
  have horth : Real.cos (degToRad (α - β)) = 0 := by
    have h0 : inner ℝ (unitVecDeg 0) (unitVecDeg 90) = 0 := by
      rw [unitVecDeg_inner, show degToRad (0 - 90) = -(Real.pi / 2) by unfold degToRad; ring,
        Real.cos_neg, Real.cos_pi_div_two]
    have h1 : inner ℝ (T (unitVecDeg 0)) (T (unitVecDeg 90)) = 0 := by
      rw [T.inner_map_map, h0]
    rw [hα, hβ, unitVecDeg_inner] at h1
    exact h1
  have hβ_cases : β = α + 90 ∨ β = α - 90 := by
    by_contra h
    push Not at h
    rcases lt_or_gt_of_ne h.1 with h1 | h1
    · rcases lt_or_gt_of_ne h.2 with h2 | h2
      · have hneg := cos_deg_neg_of_Ioo (x := α - β) (by linarith) (by linarith); linarith
      · have hpos := cos_deg_pos_of_Ioo (x := α - β) (by linarith) (by linarith); linarith
    · rcases hβ2.eq_or_lt with h2 | h2
      · rw [h2, show degToRad (α - (α + 180)) = -Real.pi by unfold degToRad; ring,
          Real.cos_neg, Real.cos_pi] at horth
        norm_num at horth
      · have hneg := cos_deg_neg_of_Ioo (x := β - α) (by linarith) (by linarith)
        rw [show degToRad (α - β) = -degToRad (β - α) by unfold degToRad; ring, Real.cos_neg] at horth
        linarith
  rcases hβ_cases with hβeq | hβeq
  · rw [hβeq] at hβ
    have hT : ∀ θ : ℝ, T (unitVecDeg θ) = unitVecDeg (α + θ) := by
      intro θ
      rw [unitVecDeg_decomp θ, map_add, map_smul, map_smul, hα, hβ]
      ext i; fin_cases i
      · change Real.cos (degToRad θ) * Real.cos (degToRad α) +
            Real.sin (degToRad θ) * Real.cos (degToRad (α + 90)) = Real.cos (degToRad (α + θ))
        rw [degToRad_add α 90, degToRad_90, Real.cos_add_pi_div_two, degToRad_add, Real.cos_add]; ring
      · change Real.cos (degToRad θ) * Real.sin (degToRad α) +
            Real.sin (degToRad θ) * Real.sin (degToRad (α + 90)) = Real.sin (degToRad (α + θ))
        rw [degToRad_add α 90, degToRad_90, Real.sin_add_pi_div_two, degToRad_add, Real.sin_add]; ring
    refine ⟨α + a, ?_⟩
    ext v; constructor
    · rintro ⟨w, ⟨θ, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨α + θ, ⟨by linarith, by linarith⟩, hT θ⟩
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      exact ⟨unitVecDeg (θ - α), ⟨θ - α, ⟨by linarith, by linarith⟩, rfl⟩, by rw [hT]; ring_nf⟩
  · rw [hβeq] at hβ
    have hT : ∀ θ : ℝ, T (unitVecDeg θ) = unitVecDeg (α - θ) := by
      intro θ
      rw [unitVecDeg_decomp θ, map_add, map_smul, map_smul, hα, hβ]
      ext i; fin_cases i
      · change Real.cos (degToRad θ) * Real.cos (degToRad α) +
            Real.sin (degToRad θ) * Real.cos (degToRad (α - 90)) = Real.cos (degToRad (α - θ))
        rw [degToRad_sub α 90, degToRad_90, Real.cos_sub_pi_div_two, degToRad_sub, Real.cos_sub]; ring
      · change Real.cos (degToRad θ) * Real.sin (degToRad α) +
            Real.sin (degToRad θ) * Real.sin (degToRad (α - 90)) = Real.sin (degToRad (α - θ))
        rw [degToRad_sub α 90, degToRad_90, Real.sin_sub_pi_div_two, degToRad_sub, Real.sin_sub]; ring
    refine ⟨α - (a + L), ?_⟩
    ext v; constructor
    · rintro ⟨w, ⟨θ, ⟨h1, h2⟩, rfl⟩, rfl⟩
      exact ⟨α - θ, ⟨by linarith, by linarith⟩, hT θ⟩
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      exact ⟨unitVecDeg (α - θ), ⟨α - θ, ⟨by linarith, by linarith⟩, rfl⟩, by rw [hT]; ring_nf⟩

private lemma fiber_minLightAngle_with_isometry {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {φ : ℝ}
    (hf : HasFiberMinLightAngle π K p φ) :
    ∃ z₀ ∈ fiber π K p,
      IsConvexBody (ι ⁻¹' fiberInKer π K z₀) ∧
      HasMinLightAngle (ι ⁻¹' fiberInKer π K z₀) φ := by
  obtain ⟨ι', z₀, hz₀, hbody', hmin'⟩ := hf
  let T : Euc 2 ≃ₗᵢ[ℝ] Euc 2 := ι'.trans ι.symm
  have himg : T '' (ι' ⁻¹' fiberInKer π K z₀) = ι ⁻¹' fiberInKer π K z₀ := by
    ext v; constructor
    · rintro ⟨w, hw, rfl⟩
      change ι (ι.symm (ι' w)) ∈ fiberInKer π K z₀
      simpa using hw
    · intro hv
      refine ⟨ι'.symm (ι v), ?_, ?_⟩
      · change ι' (ι'.symm (ι v)) ∈ fiberInKer π K z₀; simpa using hv
      · change ι.symm (ι' (ι'.symm (ι v))) = v; simp
  have hbody : IsConvexBody (ι ⁻¹' fiberInKer π K z₀) := by
    rw [← himg]
    exact hbody'.affine_image T.toLinearEquiv.toAffineEquiv
  refine ⟨z₀, hz₀, hbody, ?_⟩
  intro z hz
  have hfr : frontier (T '' (ι' ⁻¹' fiberInKer π K z₀)) = T '' frontier (ι' ⁻¹' fiberInKer π K z₀) :=
    (T.toHomeomorph.image_frontier _).symm
  rw [← himg, hfr] at hz
  obtain ⟨z', hz', rfl⟩ := hz
  obtain ⟨a, ha⟩ := hmin' z' hz'
  obtain ⟨a', ha'⟩ := linearIsometry_Euc2_openArcDeg T a φ
  refine ⟨a', ?_⟩
  intro u hu
  rw [← ha'] at hu
  obtain ⟨u', hu', rfl⟩ := hu
  obtain ⟨hu'norm, hu'ne, s, hs, hzs⟩ := ha hu'
  refine ⟨by rw [T.norm_map]; exact hu'norm, by simp [hu'ne], s, hs, ?_⟩
  rw [← himg]
  change T z' + s • T u' ∈ interior (T.toHomeomorph '' (ι' ⁻¹' fiberInKer π K z₀))
  rw [← T.toHomeomorph.image_interior]
  exact ⟨z' + s • u', hzs, by simp⟩

private lemma hasFullFiber_of_minLightAngle {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) {K : Set (Euc (n + 2))} {p : Euc n} {φ : ℝ}
    (hf : HasFiberMinLightAngle π K p φ) : HasFullFiber π K p := by
  obtain ⟨ι', z₀, hz₀, hbody', _⟩ := hf
  have himg : ι' '' (ι' ⁻¹' fiberInKer π K z₀) = fiberInKer π K z₀ :=
    Set.image_preimage_eq _ ι'.surjective
  refine ⟨z₀, hz₀, ?_⟩
  rw [← himg]
  refine ⟨hbody'.convex.linear_image ι'.toLinearMap,
    hbody'.isCompact.image ι'.continuous, ?_⟩
  obtain ⟨y, hy⟩ := hbody'.interior_nonempty
  refine ⟨ι' y, ?_⟩
  change ι' y ∈ interior (ι'.toHomeomorph '' (ι' ⁻¹' fiberInKer π K z₀))
  rw [← ι'.toHomeomorph.image_interior]
  exact ⟨y, hy, rfl⟩

private lemma relIlluminates_fiber_of_illuminates_preimage {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p)
    {z : Euc (n + 2)} (hz : z ∈ fiber π K p)
    {d : Euc 2}
    (hill : Illuminates (ι ⁻¹' fiberInKer π K z₀) d
      (ι.symm ⟨z - z₀, by change π (z - z₀) = 0; rw [map_sub, hz.2, hz₀.2, sub_self]⟩)) :
    RelIlluminates (fiber π K p) (ι d : Euc (n + 2)) z := by
  let v : Euc 2 := ι.symm ⟨z - z₀, by change π (z - z₀) = 0; rw [map_sub, hz.2, hz₀.2, sub_self]⟩
  obtain ⟨hd_ne, s, hs, hvs⟩ := hill
  have hid_ne : (ι d : Euc (n + 2)) ≠ 0 := by
    intro h0
    have h1 : ι d = 0 := Subtype.ext h0
    exact hd_ne (ι.injective (by simpa using h1))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (v + s • d) hvs
  have hz_eq : z₀ + (ι v : Euc (n + 2)) = z := by
    have : (ι v : Euc (n + 2)) = z - z₀ := by simp [v]
    rw [this]; abel
  have hq_mem : z + s • (ι d : Euc (n + 2)) ∈ fiber π K p := by
    have hmem : v + s • d ∈ ι ⁻¹' fiberInKer π K z₀ := interior_subset hvs
    have hK : z₀ + (ι (v + s • d) : Euc (n + 2)) ∈ K := hmem
    have heq : z₀ + (ι (v + s • d) : Euc (n + 2)) = z + s • (ι d : Euc (n + 2)) := by
      rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower, ← add_assoc, hz_eq]
    rw [← heq]
    refine ⟨hK, ?_⟩
    change π (z₀ + (ι (v + s • d) : Euc (n + 2))) = p
    rw [map_add, (ι (v + s • d)).property, add_zero]; exact hz₀.2
  have hspan_pi : ∀ w ∈ affineSpan ℝ (fiber π K p), π w = p := by
    let H : AffineSubspace ℝ (Euc (n + 2)) :=
      { carrier := {w | π w = p}
        smul_vsub_vadd_mem' := fun c a b d ha hb hd => by
          change π (c • (a - b) + d) = p
          rw [map_add, map_smul, map_sub, ha, hb, hd, sub_self, smul_zero, zero_add] }
    have hsub : affineSpan ℝ (fiber π K p) ≤ H := affineSpan_le.mpr fun w hw => hw.2
    exact fun w hw => hsub hw
  refine ⟨hid_ne, s, hs, ⟨z + s • (ι d : Euc (n + 2)), subset_affineSpan ℝ _ hq_mem⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced]
  refine ⟨Metric.ball (z + s • (ι d : Euc (n + 2))) r, Metric.ball_mem_nhds _ hr, ?_⟩
  rintro ⟨w, hw_span⟩ hw_ball
  have hw_pi : π w = p := hspan_pi w hw_span
  let u : Euc 2 := ι.symm ⟨w - z₀, by change π (w - z₀) = 0; rw [map_sub, hw_pi, hz₀.2, sub_self]⟩
  have hu_dist : dist u (v + s • d) < r := by
    rw [dist_eq_norm, ← ι.norm_map, map_sub, map_add, map_smul]
    change ‖(ι u : Euc (n + 2)) - ((ι v : Euc (n + 2)) + s • (ι d : Euc (n + 2)))‖ < r
    have hu_eq : (ι u : Euc (n + 2)) = w - z₀ := by simp [u]
    have hv_eq : (ι v : Euc (n + 2)) = z - z₀ := by simp [v]
    rw [hu_eq, hv_eq]
    have hsub : w - z₀ - (z - z₀ + s • (ι d : Euc (n + 2))) = w - (z + s • (ι d : Euc (n + 2))) := by abel
    rw [hsub]
    simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  have hu_mem : u ∈ ι ⁻¹' fiberInKer π K z₀ := interior_subset (hball hu_dist)
  have hu_K : z₀ + (ι u : Euc (n + 2)) ∈ K := hu_mem
  have hw_eq : z₀ + (ι u : Euc (n + 2)) = w := by
    have : (ι u : Euc (n + 2)) = w - z₀ := by simp [u]
    rw [this]; abel
  rw [hw_eq] at hu_K
  exact ⟨hu_K, hw_pi⟩

private lemma relIlluminates_all_fiber_of_frontier {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p) (hbody : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {L : Finset (Euc 2)} (hLne : L.Nonempty) (hLunit : ∀ d ∈ L, ‖d‖ = 1)
    (hLill : IlluminatesSet (ι ⁻¹' fiberInKer π K z₀) L (frontier (ι ⁻¹' fiberInKer π K z₀))) :
    ∀ z ∈ fiber π K p, ∃ d ∈ L, RelIlluminates (fiber π K p) (ι d : Euc (n + 2)) z := by
  intro z hz
  let v : Euc 2 := ι.symm ⟨z - z₀, by change π (z - z₀) = 0; rw [map_sub, hz.2, hz₀.2, sub_self]⟩
  have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := by
    change z₀ + (ι v : Euc (n + 2)) ∈ K
    have : (ι v : Euc (n + 2)) = z - z₀ := by simp [v]
    rw [this]; simpa using hz.1
  by_cases hv_int : v ∈ interior (ι ⁻¹' fiberInKer π K z₀)
  · obtain ⟨d, hdL⟩ := hLne
    have hd_ne : d ≠ 0 := by
      intro h0; have := hLunit d hdL; rw [h0, norm_zero] at this; norm_num at this
    exact ⟨d, hdL, relIlluminates_fiber_of_illuminates_preimage π ι hz₀ hz
      (illuminates_of_mem_interior hd_ne hv_int)⟩
  · have hv_fr : v ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
      rw [hbody.frontier_eq_sdiff]; exact ⟨hv_mem, hv_int⟩
    obtain ⟨d, hdL, hdill⟩ := hLill v hv_fr
    exact ⟨d, hdL, relIlluminates_fiber_of_illuminates_preimage π ι hz₀ hz hdill⟩

private lemma common_regular_hexagon {C₁ C₂ : Set (Euc 2)} {φ : ℝ}
    (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90)
    (hC₁ : IsConvexBody C₁) (hC₂ : IsConvexBody C₂)
    (hm₁ : HasMinLightAngle C₁ φ) (hm₂ : HasMinLightAngle C₂ φ) :
    ∃ L : Finset (Euc 2),
      L.card = 6 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      IlluminatesSet C₁ L (frontier C₁) ∧
      IlluminatesSet C₂ L (frontier C₂) ∧
      circularGapDeg L ≤ 60 := by
  -- Extract at most 3 normal arcs of length `≥ 120` from any body `C` with `HasMinLightAngle C φ`
  have hextract : ∀ (C : Set (Euc 2)), IsConvexBody C → HasMinLightAngle C φ →
      ∃ (S : Finset (ℝ × ℝ)), S.card ≤ 3 ∧
        (∀ ab ∈ S, 120 ≤ ab.2 - ab.1 ∧ ab.2 - ab.1 ≤ 180 - φ) ∧
        ∀ L : Finset (Euc 2), (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x 60.0001) →
          (∀ ab ∈ S, ∃ v ∈ L, v ∈ openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1))) →
          ∀ (L_hit_gt60 : ∀ a l : ℝ, 60 < l → ∃ v ∈ L, v ∈ openArcDeg a l),
          IlluminatesSet C L (frontier C) := by
    intro C hC hm
    have harc : ∀ z : ↥(frontier C), ∃ ab : ℝ × ℝ,
        ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ 180 - φ ∧
        IsUnitNormal C z.1 ab.1 ∧ IsUnitNormal C z.1 ab.2 ∧
        openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1} := by
      intro z
      obtain ⟨a, b, hab, hlen, ha, hb, _, hill⟩ :=
        exists_normal_arc_of_minLightAngle hC (by linarith) hφ' hm z.2
      exact ⟨(a, b), hab, hlen, ha, hb, hill⟩
    choose ab hab_le hab_len hab_a hab_b hab_ill using harc
    let bigSet : Set ↥(frontier C) := {z | 120 ≤ (ab z).2 - (ab z).1}
    have hbig_card : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ bigSet → F.card ≤ 3 := by
      intro F hF
      have hsum := card_le_of_disjoint_openArcs F (fun z => (ab z).1) (fun z => (ab z).2 - (ab z).1)
        (L := 120) (by norm_num)
        (fun z hz => ⟨hF hz, by linarith [hab_len z]⟩)
        (fun z₁ hz₁ z₂ hz₂ hne => by
          have h1 : 120 ≤ (ab z₁).2 - (ab z₁).1 := hF hz₁
          have h2 : 120 ≤ (ab z₂).2 - (ab z₂).1 := hF hz₂
          exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
            (fun h => hne (Subtype.ext h)) (by linarith) (by linarith [hab_len z₁])
            (by linarith) (by linarith [hab_len z₂])
            (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
      by_contra! hgt
      have h4 : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
      nlinarith
    have hbig_fin : bigSet.Finite := by
      by_contra hinf
      obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 4
      have := hbig_card F hFsub; omega
    let bigFin := hbig_fin.toFinset
    refine ⟨bigFin.image ab, Finset.card_image_le.trans (hbig_card bigFin (fun z hz => hbig_fin.mem_toFinset.mp hz)),
      ?_, ?_⟩
    · intro p hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hbig_fin.mem_toFinset.mp hz, hab_len z⟩
    · intro L _ hhitS hgt60 x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ bigFin
      · obtain ⟨v, hvL, hvarc⟩ := hhitS (ab z) (Finset.mem_image_of_mem ab hz)
        exact ⟨v, hvL, (hab_ill z hvarc).2⟩
      · have hlt : (ab z).2 - (ab z).1 < 120 := lt_of_not_ge (mt hbig_fin.mem_toFinset.mpr hz)
        obtain ⟨v, hvL, hvarc⟩ := hgt60 ((ab z).2 + 90) (180 - ((ab z).2 - (ab z).1)) (by linarith)
        exact ⟨v, hvL, (hab_ill z hvarc).2⟩
  obtain ⟨S₁, hS₁card, hS₁len, hS₁ill⟩ := hextract C₁ hC₁ hm₁
  obtain ⟨S₂, hS₂card, hS₂len, hS₂ill⟩ := hextract C₂ hC₂ hm₂
  let S := S₁ ∪ S₂
  have hScard : S.card ≤ 6 := (Finset.card_union_le _ _).trans (Nat.add_le_add hS₁card hS₂card)
  have hSlen : ∀ ab ∈ S, 120 ≤ ab.2 - ab.1 ∧ ab.2 - ab.1 ≤ 180 - φ := by
    intro ab hab; rcases Finset.mem_union.mp hab with h | h
    · exact hS₁len ab h
    · exact hS₂len ab h
  -- On the 7-point uniform grid `θ_j = (60 / 7) * j` (`j : Fin 7`), each `ab ∈ S` forbids at most 1 grid point!
  let grid : Fin 7 → ℝ := fun j => (60 / 7 : ℝ) * (j.val : ℝ)
  let badAt : (ℝ × ℝ) → Finset (Fin 7) := fun ab =>
    Finset.univ.filter fun j : Fin 7 =>
      ∃ m : ℤ, ab.1 + 270 ≤ grid j + 60 * (m : ℝ) ∧ grid j + 60 * (m : ℝ) ≤ ab.2 + 150
  have hbad_one : ∀ ab ∈ S, (badAt ab).card ≤ 1 := by
    intro ab hab
    have hlen := (hSlen ab hab).2
    refine Finset.card_le_one.mpr ?_
    intro j₁ hj₁ j₂ hj₂
    obtain ⟨m₁, h11, h12⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨m₂, h21, h22⟩ := (Finset.mem_filter.mp hj₂).2
    let T : ℤ := m₁ - m₂
    let D : ℤ := ((j₁.val : ℤ) - (j₂.val : ℤ)) + 7 * T
    have hDR : (60 / 7 : ℝ) * (D : ℝ) = (grid j₁ + 60 * (m₁ : ℝ)) - (grid j₂ + 60 * (m₂ : ℝ)) := by
      dsimp [D, T, grid]; push_cast; ring
    have hDabs : |(60 / 7 : ℝ) * (D : ℝ)| < 60 / 7 := by
      rw [hDR, abs_lt]; constructor <;> linarith
    have hD0 : D = 0 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60 / 7)] at hDabs
      have h1 : |(D : ℝ)| < 1 := by linarith
      rw [abs_lt] at h1
      have hlo : (-1 : ℤ) < D := by exact_mod_cast h1.1
      have hhi : D < (1 : ℤ) := by exact_mod_cast h1.2
      omega
    have h1lt : (j₁.val : ℤ) < 7 := by exact_mod_cast j₁.isLt
    have h2lt : (j₂.val : ℤ) < 7 := by exact_mod_cast j₂.isLt
    have hT0 : T = 0 := by
      by_contra hT; rcases lt_or_gt_of_ne hT with hlt | hgt <;> (dsimp [D] at hD0; omega)
    have hjeq : (j₁.val : ℤ) = (j₂.val : ℤ) := by dsimp [D] at hD0; rw [hT0] at hD0; omega
    ext; exact_mod_cast hjeq
  have hbad_union : (S.biUnion badAt).card < (Finset.univ : Finset (Fin 7)).card := by
    have h1 : (S.biUnion badAt).card ≤ S.card := by
      calc (S.biUnion badAt).card ≤ ∑ ab ∈ S, (badAt ab).card := Finset.card_biUnion_le
        _ ≤ ∑ _ab ∈ S, 1 := Finset.sum_le_sum fun ab hab => hbad_one ab hab
        _ = S.card := by simp
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j₀, _, hj₀not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_union
  let θ := grid j₀
  let f : Fin 6 → Euc 2 := fun k => unitVecDeg (θ + 60 * (k.val : ℝ))
  have hf_inj : Function.Injective f := by
    have hlt : ∀ i j : Fin 6, i < j → f i ≠ f j := by
      intro i j hij
      have h1 : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
      have h2 : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
      have h3 : (0 : ℝ) ≤ (i.val : ℝ) := by positivity
      exact angle_ne_turn (by linarith) (by linarith)
    intro i j he
    rcases lt_trichotomy i j with h | h | h
    · exact (hlt i j h he).elim
    · exact h
    · exact (hlt j i h he.symm).elim
  let L : Finset (Euc 2) := Finset.univ.image f
  have hLcard : L.card = 6 := by rw [Finset.card_image_of_injective _ hf_inj]; simp
  have hLunit : ∀ v ∈ L, ‖v‖ = 1 := by
    intro v hv; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv; exact unitVecDeg_norm _
  have hLhit_gt60 : ∀ a l : ℝ, 60 < l → ∃ v ∈ L, v ∈ openArcDeg a l := by
    intro a l hl
    let q : ℤ := ⌊(a - θ) / 60⌋ + 1
    have hq1 : a < θ + 60 * (q : ℝ) := by
      have := Int.lt_floor_add_one ((a - θ) / 60); dsimp [q]; push_cast; linarith
    have hq2 : θ + 60 * (q : ℝ) < a + l := by
      have := Int.floor_le ((a - θ) / 60); dsimp [q]; push_cast; linarith
    let r : ℤ := q % 6
    have hr0 : 0 ≤ r := Int.emod_nonneg q (by decide)
    have hr6 : r < 6 := Int.emod_lt_of_pos q (by decide)
    let k : Fin 6 := ⟨r.toNat, by omega⟩
    have hk_cast : ((k.val : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    let t : ℤ := q / 6
    have hdiv : q = 6 * t + ((k.val : ℕ) : ℤ) := by rw [hk_cast]; dsimp [t, r]; omega
    have hdivR : (q : ℝ) = 6 * (t : ℝ) + (k.val : ℝ) := by exact_mod_cast hdiv
    refine ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k), θ + 60 * (q : ℝ), ⟨hq1, hq2⟩, ?_⟩
    have heq : θ + 60 * (q : ℝ) = (θ + 60 * (k.val : ℝ)) + 360 * (t : ℝ) := by rw [hdivR]; ring
    rw [heq, angle_period]
  have hLhitS : ∀ ab ∈ S, ∃ v ∈ L, v ∈ openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) := by
    intro ab hab
    have hnot : ∀ m : ℤ, ¬ (ab.1 + 270 ≤ θ + 60 * (m : ℝ) ∧ θ + 60 * (m : ℝ) ≤ ab.2 + 150) := by
      intro m hm; exact hj₀not (Finset.mem_biUnion.mpr ⟨ab, hab, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m, hm⟩⟩)
    let q : ℤ := ⌊(ab.2 + 150 - θ) / 60⌋ + 1
    have hq1 : ab.2 + 150 < θ + 60 * (q : ℝ) := by
      have := Int.lt_floor_add_one ((ab.2 + 150 - θ) / 60); dsimp [q]; push_cast; linarith
    have hq2 : θ + 60 * ((q - 1 : ℤ) : ℝ) ≤ ab.2 + 150 := by
      have := Int.floor_le ((ab.2 + 150 - θ) / 60); dsimp [q]; push_cast; linarith
    have hq3 : θ + 60 * ((q - 1 : ℤ) : ℝ) < ab.1 + 270 := by
      by_contra! hge; exact hnot (q - 1) ⟨hge, hq2⟩
    have hq1' : ab.2 + 90 < θ + 60 * ((q - 1 : ℤ) : ℝ) := by push_cast; linarith
    let r : ℤ := (q - 1) % 6
    have hr0 : 0 ≤ r := Int.emod_nonneg (q - 1) (by decide)
    have hr6 : r < 6 := Int.emod_lt_of_pos (q - 1) (by decide)
    let k : Fin 6 := ⟨r.toNat, by omega⟩
    have hk_cast : ((k.val : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    let t : ℤ := (q - 1) / 6
    have hdiv : q - 1 = 6 * t + ((k.val : ℕ) : ℤ) := by rw [hk_cast]; dsimp [t, r]; omega
    have hdivR : ((q - 1 : ℤ) : ℝ) = 6 * (t : ℝ) + (k.val : ℝ) := by exact_mod_cast hdiv
    refine ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ k), θ + 60 * ((q - 1 : ℤ) : ℝ),
      ⟨hq1', by linarith⟩, ?_⟩
    have heq : θ + 60 * ((q - 1 : ℤ) : ℝ) = (θ + 60 * (k.val : ℝ)) + 360 * (t : ℝ) := by
      rw [hdivR]; ring
    rw [heq, angle_period]
  refine ⟨L, hLcard, hLunit,
    hS₁ill L (fun x => hLhit_gt60 x 60.0001 (by norm_num))
      (fun ab hab => hLhitS ab (Finset.mem_union_left _ hab)) hLhit_gt60,
    hS₂ill L (fun x => hLhit_gt60 x 60.0001 (by norm_num))
      (fun ab hab => hLhitS ab (Finset.mem_union_right _ hab)) hLhit_gt60,
    gap_le_of_hit fun a g hg _ => hLhit_gt60 a g hg⟩

private lemma circularGapDeg_mono {L₁ L₂ : Finset (Euc 2)} (hsub : L₁ ⊆ L₂) :
    circularGapDeg L₂ ≤ circularGapDeg L₁ := by
  apply csSup_le (gap_set_nonempty L₂)
  rintro g ⟨hg0, hg360, a, hdisj⟩
  exact missed_le_gap hg0 hg360 (hdisj.mono_left (Finset.coe_subset.mpr hsub))

private lemma planar_gap_margin_test {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {z : Euc (n + 2)} {α g : ℝ}
    (hα0 : 0 ≤ α) (hg0 : 0 ≤ g) (hsum : g + α < 180)
    (harc : HasRestrictedNormalArcBound π K z α)
    {L : Finset (Euc 2)} (hLne : L.Nonempty) (hLunit : ∀ d ∈ L, ‖d‖ = 1)
    (hgap : circularGapDeg L ≤ g) :
    ∃ d ∈ L, ∀ u ∈ restrictedNormals π K z,
      inner ℝ u (ι d) ≤ -Real.cos (degToRad ((g + α) / 2)) := by
  let β := degToRad (α / 2)
  let γ := Real.cos (degToRad (g / 2))
  have hβ0 : 0 ≤ β := by dsimp [β, degToRad]; positivity
  have hβlt : β < Real.pi / 2 := by dsimp [β, degToRad]; nlinarith [Real.pi_pos]
  have hsin_lt : Real.sin β < γ := by
    dsimp [β, γ]
    rw [← Real.cos_pi_div_two_sub]
    have hsub : Real.pi / 2 - degToRad (α / 2) = degToRad (90 - α / 2) := by
      unfold degToRad; ring
    rw [hsub]
    exact Real.strictAntiOn_cos
      ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
      ⟨by unfold degToRad; exact mul_nonneg (by linarith) (by positivity),
       by unfold degToRad; nlinarith [Real.pi_pos]⟩
      (by unfold degToRad; nlinarith [Real.pi_pos])
  have hcent : γ ≤ centeredInradius L :=
    cos_half_gap_le_centeredInradius hLne hg0 (by linarith) hgap
  obtain ⟨d, hdL, hd⟩ := cap_margin_test π ι hβ0 hβlt harc hLne hLunit hsin_lt hcent
  have harc_eq : Real.arccos γ + β = degToRad ((g + α) / 2) := by
    dsimp [γ, β]
    rw [Real.arccos_cos (by unfold degToRad; positivity) (by unfold degToRad; nlinarith [Real.pi_pos])]
    unfold degToRad; ring
  rw [harc_eq] at hd
  exact ⟨d, hdL, hd⟩

private lemma exists_vert_of_polytope {n : ℕ} {B : Set (Euc n)}
    (hB_body : IsConvexBody B) (hB_poly : IsPolytope B) :
    (vertSet B).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hch := hB_poly.convexHull_extremePoints
  change convexHull ℝ (vertSet B) = B at hch
  rw [h, convexHull_empty] at hch
  obtain ⟨x, hx⟩ := hB_body.nonempty
  rw [← hch] at hx
  exact hx

private lemma convexBody_frontier_nonempty {C : Set (Euc 2)} (hC : IsConvexBody C) :
    (frontier C).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hopen : IsOpen C := by
    have := hC.frontier_eq_sdiff
    rw [hempty] at this
    exact interior_eq_iff_isOpen.mp (Set.Subset.antisymm interior_subset (Set.diff_eq_empty.mp this.symm))
  have hclopen : IsClopen C := ⟨hC.isClosed, hopen⟩
  have huniv : C = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left (Set.ne_empty_iff_nonempty.mpr hC.nonempty)
  have hcomp_univ : IsCompact (Set.univ : Set (Euc 2)) := huniv ▸ hC.isCompact
  obtain ⟨R, hR⟩ := hcomp_univ.isBounded.subset_closedBall (0 : Euc 2)
  have hmem := hR (Set.mem_univ ((|R| + 1) • unitVecDeg 0))
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, unitVecDeg_norm, mul_one,
    Real.norm_of_nonneg (by positivity)] at hmem
  linarith [le_abs_self R]

private lemma matching_bound_of_bands {q : ℕ} {φ η : ℝ}
    (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90) (hb : Bands q φ η)
    {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (hπ : Function.Surjective π) (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + η) (hα' : α < 91)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α) :
    illuminationNumber K + 2 * m ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨U, hU, hUdisj⟩ := hb
  obtain ⟨col⟩ := hcol
  obtain ⟨pM, qM, hM⟩ := hm
  obtain ⟨p₀, hp₀⟩ := exists_vert_of_polytope hB_body hB_poly
  obtain ⟨ι, _, _, _, _⟩ := hfib p₀ hp₀
  have hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p :=
    fun p hp => hasFullFiber_of_minLightAngle π (hfib p hp)
  have hfib_ι : ∀ p : ↥(vertSet (π '' K)), ∃ z₀ ∈ fiber π K p.1,
      IsConvexBody (ι ⁻¹' fiberInKer π K z₀) ∧ HasMinLightAngle (ι ⁻¹' fiberInKer π K z₀) φ :=
    fun p => fiber_minLightAngle_with_isometry π ι (hfib p.1 p.2)
  choose z₀ hz₀ hFbody hFmin using hfib_ι
  -- Matched pairs: common regular hexagon of size 6 with circular gap ≤ 60
  have hhex : ∀ i : Fin m, ∃ L : Finset (Euc 2),
      L.card = 6 ∧ (∀ d ∈ L, ‖d‖ = 1) ∧
      (∀ z ∈ fiber π K (pM i), ∃ d ∈ L, RelIlluminates (fiber π K (pM i)) (ι d : Euc (n + 2)) z) ∧
      (∀ z ∈ fiber π K (qM i), ∃ d ∈ L, RelIlluminates (fiber π K (qM i)) (ι d : Euc (n + 2)) z) ∧
      circularGapDeg L ≤ 60 := by
    intro i
    let pi : ↥(vertSet (π '' K)) := ⟨pM i, (hM.1 i).1⟩
    let qi : ↥(vertSet (π '' K)) := ⟨qM i, (hM.1 i).2.1⟩
    obtain ⟨L, hLc, hLu, hL1, hL2, hLgap⟩ :=
      common_regular_hexagon hφ hφ' (hFbody pi) (hFbody qi) (hFmin pi) (hFmin qi)
    have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨L, hLc, hLu,
      relIlluminates_all_fiber_of_frontier π ι (hz₀ pi) (hFbody pi) hLne hLu hL1,
      relIlluminates_all_fiber_of_frontier π ι (hz₀ qi) (hFbody qi) hLne hLu hL2, hLgap⟩
  choose L_M hLM_card hLM_unit hLM_p hLM_q hLM_gap using hhex
  -- Unmatched vertices: 4-ray list from `U (col p)`
  have hunm_ex : ∀ p : ↥(vertSet (π '' K)), ∃ L : Finset (Euc 2),
      IsFourUnitIllum (ι ⁻¹' fiberInKer π K (z₀ p)) L ∧
      (∀ s : ℝ, IsMissedStartGain L η s → s ∈ U (col p)) ∧
      L.Nonempty ∧
      (∀ z ∈ fiber π K p.1, ∃ d ∈ L, RelIlluminates (fiber π K p.1) (ι d : Euc (n + 2)) z) := by
    intro p
    obtain ⟨L, hL, hmiss⟩ := (hU (col p)).2.2.2 _ (hFbody p) (hFmin p)
    have hLne : L.Nonempty := by
      obtain ⟨x, hx⟩ := convexBody_frontier_nonempty (hFbody p)
      obtain ⟨u, huL, _⟩ := hL.2.2 x hx
      exact ⟨u, huL⟩
    exact ⟨L, hL, hmiss, hLne,
      relIlluminates_all_fiber_of_frontier π ι (hz₀ p) (hFbody p) hLne hL.2.1 hL.2.2⟩
  choose Lu_sub hLu_illum hLu_miss hLu_ne hLu_rel using hunm_ex
  let L_u : Euc n → Finset (Euc 2) := fun p =>
    if hp : p ∈ vertSet (π '' K) then Lu_sub ⟨p, hp⟩ else ∅
  let W_u : Euc n → Finset (Euc (n + 2)) := fun _ => ∅
  let g : ℝ := max 60 (90 - η)
  have hg0 : 0 ≤ g := le_trans (by norm_num) (le_max_left _ _)
  have hsum : g + α < 180 := by
    dsimp [g]; rcases le_total 60 (90 - η) with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; linarith
  let c_mar : ℝ := Real.cos (degToRad ((g + α) / 2))
  have hc_pos : 0 < c_mar := cos_deg_pos_of_Ioo (by linarith) (by linarith)
  have hglobal := inward_tilt_global_matching hn (by decide : 1 ≤ 2) π hπ ι hK hB_body hB_poly
    hfull pM qM hM L_M hLM_unit (fun i => ⟨hLM_p i, hLM_q i⟩) L_u W_u
    (fun p hp d hd => by
      dsimp [L_u] at hd; rw [dif_pos hp.1] at hd; exact (hLu_illum ⟨p, hp.1⟩).2.1 d hd)
    (fun p hp z hz => Or.inr (by
      dsimp [L_u]; rw [dif_pos hp.1]; exact hLu_rel ⟨p, hp.1⟩ z hz))
    hc_pos
    (fun z hz_ext hz_nv p q hpq hp_face hq_face => by
      -- Pick the assigned lists for `p` and `q`
      have hassign : ∀ v : ↥(vertSet (π '' K)),
          (∃ i : Fin m, (v.1 = pM i ∨ v.1 = qM i) ∧ circularGapDeg (L_M i) ≤ g ∧ L_M i ≠ ∅) ∨
          (v.1 ∈ unmatchedVerts (π '' K) pM qM ∧ L_u v.1 = Lu_sub v) := by
        intro v
        by_cases hmat : v.1 ∈ Set.range pM ∪ Set.range qM
        · left
          rcases hmat with ⟨i, hi⟩ | ⟨i, hi⟩
          · exact ⟨i, Or.inl hi.symm, (hLM_gap i).trans (le_max_left _ _),
              Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by rw [hLM_card i]; norm_num))⟩
          · exact ⟨i, Or.inr hi.symm, (hLM_gap i).trans (le_max_left _ _),
              Finset.ne_empty_iff_nonempty.mpr (Finset.card_pos.mp (by rw [hLM_card i]; norm_num))⟩
        · right
          exact ⟨⟨v.2, hmat⟩, by dsimp [L_u]; rw [dif_pos v.2]⟩
      rcases hassign p with ⟨i, hi_eq, hi_gap, hi_ne⟩ | ⟨hp_unm, hp_Lu⟩
      · obtain ⟨d, hdL, hd⟩ := planar_gap_margin_test π ι hα0 hg0 hsum (harc z hz_ext hz_nv)
          (Finset.nonempty_iff_ne_empty.mpr hi_ne) (hLM_unit i) hi_gap
        exact ⟨p.1, Or.inl rfl, Or.inl ⟨i, hi_eq, d, hdL, hd⟩⟩
      · rcases hassign q with ⟨i, hi_eq, hi_gap, hi_ne⟩ | ⟨hq_unm, hq_Lu⟩
        · obtain ⟨d, hdL, hd⟩ := planar_gap_margin_test π ι hα0 hg0 hsum (harc z hz_ext hz_nv)
            (Finset.nonempty_iff_ne_empty.mpr hi_ne) (hLM_unit i) hi_gap
          exact ⟨q.1, Or.inr rfl, Or.inl ⟨i, hi_eq, d, hdL, hd⟩⟩
        · have hgap_pq : circularGapDeg (Lu_sub p ∪ Lu_sub q) ≤ g :=
            (bands_edge_gap hU hUdisj (col.valid hpq) (hLu_miss p) (hLu_miss q)).trans (le_max_right _ _)
          have hne_pq : (Lu_sub p ∪ Lu_sub q).Nonempty := (hLu_ne p).mono Finset.subset_union_left
          have hunit_pq : ∀ d ∈ Lu_sub p ∪ Lu_sub q, ‖d‖ = 1 := by
            intro d hd; rcases Finset.mem_union.mp hd with h | h
            · exact (hLu_illum p).2.1 d h
            · exact (hLu_illum q).2.1 d h
          obtain ⟨d, hdL, hd⟩ := planar_gap_margin_test π ι hα0 hg0 hsum (harc z hz_ext hz_nv)
            hne_pq hunit_pq hgap_pq
          rcases Finset.mem_union.mp hdL with hdp | hdq
          · exact ⟨p.1, Or.inl rfl, Or.inr ⟨hp_unm, d, hp_Lu ▸ hdp, hd⟩⟩
          · exact ⟨q.1, Or.inr rfl, Or.inr ⟨hq_unm, d, hq_Lu ▸ hdq, hd⟩⟩)
  -- Card counting: `∑_{i : Fin m} 6 + ∑_{p ∈ S_unm} 4 = 4 * v - 2 * m`
  let S_unm : Finset (Euc n) :=
    (hB_poly.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts (π '' K) pM qM ⊆ vertSet (π '' K))).toFinset
  let Vfin : Finset (Euc n) := hB_poly.extremePoints_finite.toFinset
  let Mfin : Finset (Euc n) := Finset.univ.image (Sum.elim pM qM)
  have hMcard : Mfin.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hM.2]
    simp [two_mul]
  have hMsub : Mfin ⊆ Vfin := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Set.Finite.mem_toFinset]
    cases s with
    | inl i => exact (hM.1 i).1
    | inr i => exact (hM.1 i).2.1
  have hSunm_eq : S_unm = Vfin \ Mfin := by
    ext x
    simp only [S_unm, Vfin, Mfin, Set.Finite.mem_toFinset, unmatchedVerts, Set.mem_diff,
      Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨hxV, hnot⟩
      refine ⟨hxV, ?_⟩
      rintro ⟨s, hs⟩
      cases s with
      | inl i => exact hnot (Or.inl ⟨i, hs⟩)
      | inr i => exact hnot (Or.inr ⟨i, hs⟩)
    · rintro ⟨hxV, hnot⟩
      refine ⟨hxV, ?_⟩
      rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact hnot ⟨Sum.inl i, hi⟩
      · exact hnot ⟨Sum.inr i, hi⟩
  have hSunm_card : S_unm.card + 2 * m = (vertSet (π '' K)).ncard := by
    have hVcard : Vfin.card = (vertSet (π '' K)).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; rfl
    have hsd := Finset.card_sdiff_of_subset hMsub
    have hle := Finset.card_le_card hMsub
    rw [hSunm_eq, hsd, hMcard, ← hVcard]
    omega
  have hsum_M : (∑ i : Fin m, (L_M i).card) = 6 * m := by
    calc ∑ i : Fin m, (L_M i).card = ∑ _i : Fin m, 6 := Finset.sum_congr rfl fun i _ => hLM_card i
      _ = 6 * m := by simp; ring
  have hsum_U : (∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)) ≤ 4 * S_unm.card := by
    calc ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)
        ≤ ∑ _p ∈ S_unm, 4 := Finset.sum_le_sum fun p hp => by
          have hpV : p ∈ vertSet (π '' K) := ((hB_poly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset.mp hp).1
          simp only [L_u, W_u, dif_pos hpV, Finset.card_empty, add_zero]
          exact (hLu_illum ⟨p, hpV⟩).1
      _ = 4 * S_unm.card := by simp; ring
  change illuminationNumber K ≤ (∑ i : Fin m, (L_M i).card) + ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) at hglobal
  omega

private lemma isParallelotope_polytopeGraph_colorable_two {n : ℕ}
    {B : Set (Euc n)} (hB : IsParallelotope B) :
    (polytopeGraph B).Colorable 2 := by
  obtain ⟨e, he⟩ := hB
  have he_vec : ∀ x : Euc n, e x = e.linear x + e 0 := by
    intro x
    have h1 := e.map_vadd (0 : Euc n) x
    rw [vadd_eq_add, vadd_eq_add, add_zero] at h1
    exact h1
  have he_comb : ∀ (a b : ℝ) (x y : Euc n), a + b = 1 →
      e (a • x + b • y) = a • e x + b • e y := by
    intro a b x y hab
    rw [he_vec (a • x + b • y), he_vec x, he_vec y, map_add, map_smul, map_smul, smul_add, smul_add]
    have h0 : a • e 0 + b • e 0 = e 0 := by rw [← add_smul, hab, one_smul]
    rw [add_add_add_comm, h0]
  have hvert : vertSet B = e '' Set.range (cubeCorner (d := n)) := by
    rw [vertSet, ← he, ← unitCube_extremePoints_eq n]
    ext z; constructor
    · rintro ⟨⟨x, hx, rfl⟩, hmin⟩
      refine ⟨x, ⟨hx, fun y hy w hw hseg => ?_⟩, rfl⟩
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hseg
      have hseg' : e x ∈ openSegment ℝ (e y) (e w) :=
        ⟨a, b, ha, hb, hab, by rw [← he_comb a b y w hab, heq]⟩
      exact e.injective (hmin ⟨y, hy, rfl⟩ ⟨w, hw, rfl⟩ hseg')
    · rintro ⟨x, ⟨hx, hmin⟩, rfl⟩
      refine ⟨⟨x, hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hy, rfl⟩ _ ⟨w, hw, rfl⟩ ⟨a, b, ha, hb, hab, heq⟩
      have hseg : x ∈ openSegment ℝ y w :=
        ⟨a, b, ha, hb, hab, e.injective (by rw [he_comb a b y w hab]; exact heq)⟩
      exact congrArg e (hmin hy hw hseg)
  have hcorner : ∀ p : ↥(vertSet B), ∃ b : Fin n → Bool, e (cubeCorner b) = p.1 := by
    intro p
    have hp : p.1 ∈ e '' Set.range (cubeCorner (d := n)) := hvert ▸ p.2
    obtain ⟨x, ⟨b, rfl⟩, hxe⟩ := hp
    exact ⟨b, hxe⟩
  choose bOf hbOf using hcorner
  let weight : (Fin n → Bool) → ℕ := fun b => (Finset.univ.filter fun i : Fin n => b i = true).card
  let col : ↥(vertSet B) → Fin 2 := fun p => ⟨weight (bOf p) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨⟨col, ?_⟩⟩
  intro p q ⟨hpq_ne, f, hf_eq⟩
  let g : Euc n →ₗ[ℝ] ℝ := f.comp e.linear.toLinearMap
  have hfe : ∀ x : Euc n, f (e x) = f (e 0) + g x := by
    intro x; rw [he_vec x, map_add, add_comm]; rfl
  let b₁ := bOf p
  let b₂ := bOf q
  have hmax_iff : ∀ x ∈ unitCube n, (∀ y ∈ unitCube n, g y ≤ g x) ↔ x ∈ segment ℝ (cubeCorner b₁) (cubeCorner b₂) := by
    intro x hx
    have h1 : (∀ y ∈ unitCube n, g y ≤ g x) ↔ e x ∈ {z ∈ B | ∀ y ∈ B, f y ≤ f z} := by
      constructor
      · intro h
        refine ⟨he ▸ ⟨x, hx, rfl⟩, ?_⟩
        intro z hz
        rw [← he] at hz
        rcases hz with ⟨y, hy, rfl⟩
        rw [hfe y, hfe x]; linarith [h y hy]
      · rintro ⟨_, hmax⟩ y hy
        have := hmax (e y) (he ▸ ⟨y, hy, rfl⟩)
        rw [hfe y, hfe x] at this; linarith
    rw [h1, hf_eq, ← hbOf p, ← hbOf q]
    constructor
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      exact ⟨a, b, ha, hb, hab, e.injective (by rw [he_comb a b _ _ hab]; exact heq)⟩
    · rintro ⟨a, b, ha, hb, hab, heq⟩
      exact ⟨a, b, ha, hb, hab, by rw [← he_comb a b _ _ hab, heq]⟩
  have hmax1 : ∀ y ∈ unitCube n, g y ≤ g (cubeCorner b₁) :=
    (hmax_iff (cubeCorner b₁) (cubeCorner_mem_unitCube b₁)).mpr (left_mem_segment ℝ _ _)
  have hmax2 : ∀ y ∈ unitCube n, g y ≤ g (cubeCorner b₂) :=
    (hmax_iff (cubeCorner b₂) (cubeCorner_mem_unitCube b₂)).mpr (right_mem_segment ℝ _ _)
  have hbne : b₁ ≠ b₂ := fun h => hpq_ne (by dsimp [b₁, b₂] at h; rw [← hbOf p, ← hbOf q, h])
  have hdiff_ex : ∃ i : Fin n, b₁ i ≠ b₂ i := by
    by_contra! h; exact hbne (funext h)
  obtain ⟨i₀, hi₀⟩ := hdiff_ex
  have hdiff_unique : ∀ j : Fin n, b₁ j ≠ b₂ j → j = i₀ := by
    intro j hj
    by_contra hji
    let b₃ : Fin n → Bool := Function.update b₁ i₀ (b₂ i₀)
    have hge_i₀ : g (cubeCorner b₃) = g (cubeCorner b₁) := by
      let u_i₀ : Euc n := WithLp.toLp 2 (Pi.single i₀ (1 : ℝ))
      have hdiff1 : cubeCorner b₃ - cubeCorner b₁ =
          (if b₂ i₀ then (1 : ℝ) else -1) • u_i₀ := by
        ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u_i₀]
        change cubeCorner b₃ k - cubeCorner b₁ k =
          (if b₂ i₀ then (1 : ℝ) else -1) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) k
        by_cases hk : k = i₀
        · subst hk; simp only [Pi.single_eq_same, mul_one, b₃]
          change (if Function.update b₁ k (b₂ k) k then (1 : ℝ) else 0) - (if b₁ k then (1 : ℝ) else 0) =
            if b₂ k then 1 else -1
          rw [Function.update_self]
          cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp only [h1, h2, ↓reduceIte] at hi₀ ⊢ <;>
            (try exact (hi₀ rfl).elim) <;> norm_num
        · simp only [Pi.single_eq_of_ne hk, mul_zero]
          change (if b₃ k then (1 : ℝ) else 0) - (if b₁ k then (1 : ℝ) else 0) = 0
          simp only [b₃, Function.update_of_ne hk, sub_self]
      have hflip2 : cubeCorner (Function.update b₂ i₀ (b₁ i₀)) - cubeCorner b₂ =
          -(if b₂ i₀ then (1 : ℝ) else -1) • u_i₀ := by
        ext k; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, u_i₀]
        change cubeCorner (Function.update b₂ i₀ (b₁ i₀)) k - cubeCorner b₂ k =
          (-(if b₂ i₀ then (1 : ℝ) else -1)) * (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) k
        by_cases hk : k = i₀
        · subst hk; simp only [Pi.single_eq_same, mul_one]
          change (if Function.update b₂ k (b₁ k) k then (1 : ℝ) else 0) - (if b₂ k then (1 : ℝ) else 0) =
            -(if b₂ k then 1 else -1)
          rw [Function.update_self]
          cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp only [h1, h2, ↓reduceIte] at hi₀ ⊢ <;>
            (try exact (hi₀ rfl).elim) <;> norm_num
        · simp only [Pi.single_eq_of_ne hk, mul_zero]
          change (if Function.update b₂ i₀ (b₁ i₀) k then (1 : ℝ) else 0) - (if b₂ k then (1 : ℝ) else 0) = 0
          simp only [Function.update_of_ne hk, sub_self]
      have h1le : g (cubeCorner b₃) - g (cubeCorner b₁) ≤ 0 := by
        linarith [hmax1 (cubeCorner b₃) (cubeCorner_mem_unitCube b₃)]
      have h2le : g (cubeCorner (Function.update b₂ i₀ (b₁ i₀))) - g (cubeCorner b₂) ≤ 0 := by
        linarith [hmax2 (cubeCorner (Function.update b₂ i₀ (b₁ i₀)))
          (cubeCorner_mem_unitCube (Function.update b₂ i₀ (b₁ i₀)))]
      rw [← map_sub, hdiff1, map_smul, smul_eq_mul] at h1le
      rw [← map_sub, hflip2, neg_smul, map_neg, map_smul, smul_eq_mul] at h2le
      have hzero : (if b₂ i₀ then (1 : ℝ) else -1) * g u_i₀ = 0 := by linarith
      have : g (cubeCorner b₃) - g (cubeCorner b₁) = 0 := by
        rw [← map_sub, hdiff1, map_smul, smul_eq_mul, hzero]
      linarith
    have hb3_seg : cubeCorner b₃ ∈ segment ℝ (cubeCorner b₁) (cubeCorner b₂) :=
      (hmax_iff (cubeCorner b₃) (cubeCorner_mem_unitCube b₃)).mp fun y hy => hge_i₀ ▸ hmax1 y hy
    obtain ⟨a, b, ha, hb, hab, heq⟩ := hb3_seg
    have hci := congrArg (fun v : Euc n => v i₀) heq
    have hcj := congrArg (fun v : Euc n => v j) heq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci hcj
    change a * (if b₁ i₀ then (1 : ℝ) else 0) + b * (if b₂ i₀ then (1 : ℝ) else 0) =
      (if b₃ i₀ then (1 : ℝ) else 0) at hci
    change a * (if b₁ j then (1 : ℝ) else 0) + b * (if b₂ j then (1 : ℝ) else 0) =
      (if b₃ j then (1 : ℝ) else 0) at hcj
    simp only [b₃, Function.update_self, Function.update_of_ne hji] at hci hcj
    cases h1i : b₁ i₀ <;> cases h2i : b₂ i₀ <;> cases h1j : b₁ j <;> cases h2j : b₂ j <;>
      simp only [h1i, h2i, h1j, h2j, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        ne_eq, not_true_eq_false, mul_one, mul_zero, add_zero, zero_add] at hci hcj hi₀ hj <;>
      (try contradiction) <;> linarith
  -- Hence `b₂ = Function.update b₁ i₀ (!b₁ i₀)`, so `weight b₁` and `weight b₂` differ by 1!
  have hb2_eq : b₂ = Function.update b₁ i₀ (!b₁ i₀) := by
    ext k
    by_cases hk : k = i₀
    · subst hk; simp only [Function.update_self]
      cases h1 : b₁ k <;> cases h2 : b₂ k <;> simp only [h1, h2, Bool.not_false, Bool.not_true] at hi₀ ⊢ <;>
        (try contradiction) <;> rfl
    · simp only [Function.update_of_ne hk]
      by_contra hne; exact hk (hdiff_unique k (Ne.symm hne))
  have hw_diff : weight b₂ = weight b₁ + 1 ∨ weight b₁ = weight b₂ + 1 := by
    let F₁ := Finset.univ.filter fun i : Fin n => b₁ i = true
    let F₂ := Finset.univ.filter fun i : Fin n => b₂ i = true
    cases h1 : b₁ i₀
    · left
      have hF2 : F₂ = insert i₀ F₁ := by
        ext k; simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          hb2_eq]
        by_cases hk : k = i₀
        · subst hk; simp [h1]
        · simp [Function.update_of_ne hk, hk]
      have hnot : i₀ ∉ F₁ := by simp [F₁, h1]
      change F₂.card = F₁.card + 1
      rw [hF2, Finset.card_insert_of_notMem hnot]
    · right
      have hF1 : F₁ = insert i₀ F₂ := by
        ext k; simp only [F₁, F₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          hb2_eq]
        by_cases hk : k = i₀
        · subst hk; simp [h1]
        · simp [Function.update_of_ne hk, hk]
      have hnot : i₀ ∉ F₂ := by simp [F₂, hb2_eq, h1]
      change F₁.card = F₂.card + 1
      rw [hF1, Finset.card_insert_of_notMem hnot]
  intro hceq
  have hmod := congrArg Fin.val hceq
  dsimp [col] at hmod
  change weight b₁ % 2 = weight b₂ % 2 at hmod
  omega

private lemma wide_band_working_set {φ : ℝ} (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90) (a₀ : ℝ) :
    IsWorkingSetGain φ (1 / 40) (period180 (Set.Ioo a₀ (a₀ + 86))) := by
  let U : Set ℝ := period180 (Set.Ioo a₀ (a₀ + 86))
  let U_s : Set ℝ := period180 (Set.Ioo (a₀ + 1 / 2) (a₀ + 85 + 1 / 2))
  let γ : ℝ := 1 / 2
  let Δ : ℝ := 2
  let β : ℝ := min (γ / 4) (Δ / 20)
  have hβ_val : β = 1 / 10 := by
    dsimp [β, γ, Δ]; norm_num
  have hη_eq : β / 4 = 1 / 40 := by rw [hβ_val]; norm_num
  rw [← hη_eq]
  have hbuf : ∀ x ∈ U_s, ∀ t : ℝ, |t| < γ → x + t ∈ U := by
    intro x ⟨m, h1, h2⟩ t ht
    rw [abs_lt] at ht
    refine ⟨m, ?_, ?_⟩ <;> (dsimp [γ] at ht; linarith)
  have hC1 : ∀ x : ℝ, ∃ a ∈ U_s, ∀ m : ℤ,
      ¬ (x ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ x + 2 * (90 - φ) + Δ) := by
    intro x
    by_contra! hcov
    have hsub : Set.Ioo (a₀ + 1 / 2) (a₀ + 85 + 1 / 2) ⊆ mod90Closed x (2 * (90 - φ) + Δ) := by
      intro a ha
      obtain ⟨m, hm1, hm2⟩ := hcov a ⟨0, by simpa using ha⟩
      exact ⟨m, hm1, by linarith⟩
    obtain ⟨m, hm1, hm2⟩ := Ioo_subset_mod90Closed_single (by linarith)
      (by dsimp [Δ]; linarith) hsub
    dsimp [Δ] at hm2; linarith
  have hC2 : ∀ (c₁ c₂ c₃ l₁ l₂ l₃ : ℝ),
      l₁ ≤ (90 - φ) + 2 * β → l₂ ≤ (90 - φ) + 2 * β → l₃ ≤ (90 - φ) + 2 * β →
      (∀ a ∈ U_s,
        (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∨
        (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∨
        (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) →
      ∃ a ∈ U_s,
        ((∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁) ∧
         (∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂)) ∨
        ((∃ m : ℤ, c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + l₂) ∧
         (∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃)) ∨
        ((∃ m : ℤ, c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + l₃) ∧
         (∃ m : ℤ, c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + l₁)) := by
    intro c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
    exact C2_of_single_Ioo (U_s := U_s) (u := a₀ + 1 / 2) (v := a₀ + 85 + 1 / 2)
      (r_eff := (90 - φ) + 2 * β) (by linarith)
      (fun x hx => ⟨0, by simpa using hx⟩) (by rw [hβ_val]; linarith) (by rw [hβ_val]; linarith)
      c₁ c₂ c₃ l₁ l₂ l₃ hl₁ hl₂ hl₃ hcov
  let g : Fin 5 → ℝ := fun j => a₀ + 6 + 18 * (j.val : ℝ)
  have hg_mem : ∀ j : Fin 5, g j ∈ U_s := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
    have hj4 : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
    exact ⟨0, by simp [g]; constructor <;> linarith⟩
  have hg_mod : ∀ j : Fin 5, ∃ k : ℤ, g j + 90 * (k : ℝ) = (a₀ + 6) + (90 / (5 : ℝ)) * (j.val : ℝ) :=
    fun j => ⟨0, by dsimp [g]; ring⟩
  have hgrid := uniform_grid_C1_C4 (M := 5) (by decide) g hg_mem hg_mod
  have hC4 : ∀ c₁ c₂ c₃ c₄ : ℝ, ∃ a ∈ U_s,
      (∀ m : ℤ, ¬ (c₁ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₁ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₂ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₂ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₃ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₃ + 8 * β)) ∧
      (∀ m : ℤ, ¬ (c₄ ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c₄ + 8 * β)) :=
    hgrid.2 (8 * β) (by rw [hβ_val]; norm_num) (by rw [hβ_val]; norm_num)
  exact working_set_of_C1_C2 hφ hφ' (by dsimp [γ]; norm_num) (by dsimp [γ]; norm_num)
    (by dsimp [Δ]; norm_num) (by dsimp [Δ]; norm_num) rfl
    (isOpen_period180 isOpen_Ioo) (period180_per _) hbuf hC1 hC2 hC4

private lemma unitVecDeg_angle_close_of_norm {u : Euc 2} {θ : ℝ}
    (hu : ‖u‖ = 1) (hclose : ‖u - unitVecDeg θ‖ < Real.sqrt (2 - 2 * Real.cos (degToRad (1 / 2)))) :
    ∃ θ₁ : ℝ, u = unitVecDeg θ₁ ∧ |θ₁ - θ| < 1 / 2 := by
  obtain ⟨φ₀, _, rfl⟩ := exists_angle_unitVecDeg hu
  let q : ℤ := ⌈(φ₀ - (θ + 180)) / 360⌉
  let θ₁ : ℝ := φ₀ - 360 * (q : ℝ)
  have h1 : θ - 180 < θ₁ := by
    have := Int.ceil_lt_add_one ((φ₀ - (θ + 180)) / 360); dsimp [θ₁, q]; linarith
  have h2 : θ₁ ≤ θ + 180 := by
    have := Int.le_ceil ((φ₀ - (θ + 180)) / 360); dsimp [θ₁, q]; linarith
  have hvec : unitVecDeg φ₀ = unitVecDeg θ₁ := by
    have := angle_period θ₁ q; simpa [θ₁, sub_add_cancel] using this
  rw [hvec] at hclose
  have hnn : 0 ≤ 2 - 2 * Real.cos (degToRad (1 / 2)) := by
    linarith [Real.cos_le_one (degToRad (1 / 2))]
  have hsq_lt : ‖unitVecDeg θ₁ - unitVecDeg θ‖ ^ 2 < 2 - 2 * Real.cos (degToRad (1 / 2)) := by
    have hlt := sq_lt_sq' (by linarith [norm_nonneg (unitVecDeg θ₁ - unitVecDeg θ), Real.sqrt_nonneg (2 - 2 * Real.cos (degToRad (1 / 2)))]) hclose
    rwa [Real.sq_sqrt hnn] at hlt
  have hnorm_sq : ‖unitVecDeg θ₁ - unitVecDeg θ‖ ^ 2 = 2 - 2 * Real.cos (degToRad (θ₁ - θ)) := by
    rw [norm_sub_sq_real, unitVecDeg_norm, unitVecDeg_norm, unitVecDeg_inner]; ring
  rw [hnorm_sq] at hsq_lt
  have hcos_gt : Real.cos (degToRad (1 / 2)) < Real.cos (degToRad (θ₁ - θ)) := by linarith
  rw [← Real.cos_abs (degToRad (θ₁ - θ))] at hcos_gt
  have hrad_lt : |degToRad (θ₁ - θ)| < degToRad (1 / 2) := by
    by_contra! hge
    have hle := Real.antitoneOn_cos
      ⟨by unfold degToRad; positivity, by unfold degToRad; nlinarith [Real.pi_pos]⟩
      ⟨abs_nonneg _, by rw [abs_le]; unfold degToRad; constructor <;> nlinarith [Real.pi_pos]⟩ hge
    linarith
  have habs : |θ₁ - θ| < 1 / 2 := by
    have hpi : 0 < Real.pi / 180 := by positivity
    rw [show degToRad (θ₁ - θ) = (θ₁ - θ) * (Real.pi / 180) from rfl, abs_mul, abs_of_pos hpi] at hrad_lt
    unfold degToRad at hrad_lt; nlinarith
  exact ⟨θ₁, hvec, habs⟩

private lemma special_fiber_saving {φ : ℝ}
    (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90)
    {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (hπ : Function.Surjective π) (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hB_par : IsParallelotope (π '' K))
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + 1 / 40)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α)
    (hnprod : ¬ IsAffineProductWithBox (r := 2) K (π '' K)) :
    illuminationNumber K < 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨p_init, hp_init⟩ := exists_vert_of_polytope hB_body hB_poly
  obtain ⟨ι, _, _, _, _⟩ := hfib p_init hp_init
  have hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p :=
    fun p hp => hasFullFiber_of_minLightAngle π (hfib p hp)
  have hfib_ι : ∀ p : ↥(vertSet (π '' K)), ∃ z₀ ∈ fiber π K p.1,
      IsConvexBody (ι ⁻¹' fiberInKer π K z₀) ∧ HasMinLightAngle (ι ⁻¹' fiberInKer π K z₀) φ :=
    fun p => fiber_minLightAngle_with_isometry π ι (hfib p.1 p.2)
  choose z₀ hz₀ hFbody hFmin using hfib_ι
  -- By `product_rigidity`, some vertex `p₀` fails to be a rigid parallelogram fiber!
  have hspecial_ex : ∃ p₀ : ↥(vertSet (π '' K)),
      ¬ (IsParallelotope (ι ⁻¹' fiberInKer π K (z₀ p₀)) ∧
        ∀ x ∈ vertSet (fiber π K p₀.1), ∀ y ∈ vertSet (fiber π K p₀.1),
          x ≠ y → ¬ AreCompatible K x y) := by
    by_contra! hall
    apply hnprod
    exact product_rigidity hn (by decide : 1 ≤ 2) π hπ ι hK hB_body hB_poly
      (fun p hp => ⟨z₀ ⟨p, hp⟩, hz₀ ⟨p, hp⟩, (hall ⟨p, hp⟩).1⟩)
      (fun p hp => (hall ⟨p, hp⟩).2)
  obtain ⟨p₀, hp₀_notsq⟩ := hspecial_ex
  obtain ⟨u, w₀, U₀, hu_norm, hU₀_open, hw₀_ill, hu_tilts⟩ :=
    planar_antipodal_pair_saving hn π hπ ι hK (hz₀ p₀) (hFbody p₀) hp₀_notsq
  obtain ⟨θ, _, hu_eq⟩ := exists_angle_unitVecDeg hu_norm
  let δ_rad := Real.sqrt (2 - 2 * Real.cos (degToRad (1 / 2)))
  have hδ_pos : 0 < δ_rad := by
    apply Real.sqrt_pos.mpr
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0)
      (show degToRad (1 / 2) ≤ Real.pi by unfold degToRad; nlinarith [Real.pi_pos])
      (show 0 < degToRad (1 / 2) by unfold degToRad; positivity)
    rw [Real.cos_zero] at hlt; linarith
  obtain ⟨u₁, u₂, hu₁_norm, hu₂_norm, hu₁_cl, hu₂_cl, hu₁₂_ill⟩ := hu_tilts δ_rad hδ_pos
  have hu₁_cl' : ‖u₁ - unitVecDeg θ‖ < δ_rad := hu_eq ▸ hu₁_cl
  have hneg_u : -u = unitVecDeg (θ + 180) := by
    rw [hu_eq]; ext r; fin_cases r <;>
      simp [unitVecDeg, degToRad_add, degToRad_180, Real.cos_add_pi, Real.sin_add_pi]
  have hu₂_cl' : ‖u₂ - unitVecDeg (θ + 180)‖ < δ_rad := hneg_u ▸ hu₂_cl
  obtain ⟨θ₁, hu₁_eq, hθ₁_cl⟩ := unitVecDeg_angle_close_of_norm hu₁_norm hu₁_cl'
  obtain ⟨θ₂, hu₂_eq, hθ₂_cl⟩ := unitVecDeg_angle_close_of_norm hu₂_norm hu₂_cl'
  -- Bipartite 2-coloring of `polytopeGraph (π '' K)`
  obtain ⟨col⟩ := isParallelotope_polytopeGraph_colorable_two hB_par
  -- Disjoint wide working-set bands `U_opp` and `U_same` at gain `η = 1 / 40`
  let U_opp : Set ℝ := period180 (Set.Ioo (θ - 88) (θ - 2))
  let U_same : Set ℝ := period180 (Set.Ioo (θ + 2) (θ + 88))
  have hUopp_ws : IsWorkingSetGain φ (1 / 40) U_opp := by
    have h := wide_band_working_set hφ hφ' (θ - 88)
    convert h using 2; ring
  have hUsame_ws : IsWorkingSetGain φ (1 / 40) U_same := by
    have h := wide_band_working_set hφ hφ' (θ + 2)
    convert h using 2; ring
  have hU_disj : Disjoint U_opp U_same := by
    rw [Set.disjoint_left]
    rintro x ⟨m₁, h1a, h1b⟩ ⟨m₂, h2a, h2b⟩
    have hm_eq : m₁ = m₂ := by
      have hlo : (-1 : ℝ) < ((m₁ - m₂ : ℤ) : ℝ) := by push_cast; linarith
      have hhi : ((m₁ - m₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
      have h1 : (-1 : ℤ) < m₁ - m₂ := by exact_mod_cast hlo
      have h2 : m₁ - m₂ < (1 : ℤ) := by exact_mod_cast hhi
      omega
    rw [hm_eq] at h1b; linarith
  -- Choose 4-ray lists for every vertex `p`
  let bandOf : ↥(vertSet (π '' K)) → Set ℝ := fun p => if col p = col p₀ then U_same else U_opp
  have hband_ws : ∀ p, IsWorkingSetGain φ (1 / 40) (bandOf p) := fun p => by
    dsimp [bandOf]; split_ifs <;> assumption
  have hord_ex : ∀ p : ↥(vertSet (π '' K)), ∃ L : Finset (Euc 2),
      IsFourUnitIllum (ι ⁻¹' fiberInKer π K (z₀ p)) L ∧
      (∀ s : ℝ, IsMissedStartGain L (1 / 40) s → s ∈ bandOf p) ∧
      L.Nonempty ∧
      (∀ z ∈ fiber π K p.1, ∃ d ∈ L, RelIlluminates (fiber π K p.1) (ι d : Euc (n + 2)) z) := by
    intro p
    obtain ⟨L, hL, hmiss⟩ := (hband_ws p).2.2.2 _ (hFbody p) (hFmin p)
    have hLne : L.Nonempty := by
      obtain ⟨x, hx⟩ := convexBody_frontier_nonempty (hFbody p)
      obtain ⟨u, huL, _⟩ := hL.2.2 x hx
      exact ⟨u, huL⟩
    exact ⟨L, hL, hmiss, hLne,
      relIlluminates_all_fiber_of_frontier π ι (hz₀ p) (hFbody p) hLne hL.2.1 hL.2.2⟩
  choose Lord hLord_ill hLord_miss hLord_ne hLord_rel using hord_ex
  -- Define `L_u`, `W_u` with `p₀` getting `({u₁, u₂}, {w₀})` (3 lights!) and all other `p` getting `(Lord p, ∅)` (≤ 4 lights!)
  let L_u : Euc n → Finset (Euc 2) := fun p =>
    if hp : p ∈ vertSet (π '' K) then
      if p = p₀.1 then {u₁, u₂} else Lord ⟨p, hp⟩
    else ∅
  let W_u : Euc n → Finset (Euc (n + 2)) := fun p =>
    if p = p₀.1 then {w₀} else ∅
  -- Empty matching `m = 0`
  let pM0 : Fin 0 → Euc n := Fin.elim0
  let qM0 : Fin 0 → Euc n := Fin.elim0
  have hM0 : IsCompatibleMatching (π '' K) pM0 qM0 :=
    ⟨fun i => Fin.elim0 i, fun i _ _ => by cases i with | inl i => exact Fin.elim0 i | inr i => exact Fin.elim0 i⟩
  have hspecial_gap : ∀ q : ↥(vertSet (π '' K)), col q ≠ col p₀ →
      circularGapDeg (Lord q ∪ {u₁, u₂}) ≤ 90 - 1 / 40 := by
    intro q hcol_ne
    apply gap_le_of_hit
    intro s l hl _
    by_contra hno
    have hdisj : Disjoint ((Lord q ∪ {u₁, u₂} : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg s l) :=
      Set.disjoint_left.mpr fun v hv hv' => hno ⟨v, hv, hv'⟩
    have hmiss_q : IsMissedStartGain (Lord q) (1 / 40) s := by
      refine ⟨l - (90 - 1 / 40), by linarith, ?_⟩
      rw [show 90 - 1 / 40 + (l - (90 - 1 / 40)) = l by ring]
      exact hdisj.mono_left (Finset.coe_subset.mpr Finset.subset_union_left)
    have hs_opp : s ∈ U_opp := by
      have hm := hLord_miss q s hmiss_q
      dsimp [bandOf] at hm; rwa [if_neg hcol_ne] at hm
    obtain ⟨m, hm1, hm2⟩ := hs_opp
    have hθ₁_abs := abs_lt.mp hθ₁_cl
    have hθ₂_abs := abs_lt.mp hθ₂_cl
    rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- `s + 360 * t ∈ (θ - 88, θ - 2)`, so `θ₁ ∈ (s + 360*t, s + 360*t + l)`
      have hmR : (m : ℝ) = 2 * (t : ℝ) := by rw [ht]; push_cast; ring
      have hv_arc : u₁ ∈ openArcDeg s l := by
        refine ⟨θ₁ - 360 * (t : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
        rw [hu₁_eq]; have := angle_period (θ₁ - 360 * (t : ℝ)) t
        simpa [sub_add_cancel] using this
      exact Set.disjoint_left.mp hdisj (Finset.mem_union_right _ (by simp)) hv_arc
    · -- `s + 180*(2t+1) ∈ (θ - 88, θ - 2)`, so `θ₂ ∈ (s + 360*t + 360, s + 360*t + 360 + l)`
      have hmR : (m : ℝ) = 2 * (t : ℝ) + 1 := by rw [ht]; push_cast; ring
      have hv_arc : u₂ ∈ openArcDeg s l := by
        refine ⟨θ₂ - 360 * ((t + 1 : ℤ) : ℝ), ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
        rw [hu₂_eq]; have := angle_period (θ₂ - 360 * ((t + 1 : ℤ) : ℝ)) (t + 1)
        simpa [sub_add_cancel] using this
      exact Set.disjoint_left.mp hdisj (Finset.mem_union_right _ (by simp)) hv_arc
  let g : ℝ := 90 - 1 / 40
  have hg0 : 0 ≤ g := by dsimp [g]; norm_num
  have hsum : g + α < 180 := by dsimp [g]; linarith
  let c_mar : ℝ := Real.cos (degToRad ((g + α) / 2))
  have hc_pos : 0 < c_mar := cos_deg_pos_of_Ioo (by linarith) (by linarith)
  have hglobal := inward_tilt_global_matching hn (by decide : 1 ≤ 2) π hπ ι hK hB_body hB_poly
    hfull pM0 qM0 hM0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
    L_u W_u
    (fun p hp d hd => by
      dsimp [L_u] at hd; rw [dif_pos hp.1] at hd
      split_ifs at hd with hp0
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl <;> assumption
      · exact (hLord_ill ⟨p, hp.1⟩).2.1 d hd)
    (fun p hp z hz => by
      by_cases hp0 : p = p₀.1
      · subst hp0
        let v : Euc 2 := ι.symm ⟨z - z₀ p₀, by change π (z - z₀ p₀) = 0; rw [map_sub, hz.2, (hz₀ p₀).2, sub_self]⟩
        have hv_mem : v ∈ ι ⁻¹' fiberInKer π K (z₀ p₀) := by
          change z₀ p₀ + (ι v : Euc (n + 2)) ∈ K
          have : (ι v : Euc (n + 2)) = z - z₀ p₀ := by simp [v]
          rw [this]; simpa using hz.1
        by_cases hvU : v ∈ U₀
        · left
          refine ⟨w₀, by simp [W_u], ?_⟩
          have hz_eq : z₀ p₀ + (ι v : Euc (n + 2)) = z := by
            have : (ι v : Euc (n + 2)) = z - z₀ p₀ := by simp [v]
            rw [this]; abel
          rw [← hz_eq]
          exact hw₀_ill v hvU hv_mem
        · right
          dsimp [L_u]; rw [dif_pos hp.1, if_pos rfl]
          by_cases hv_int : v ∈ interior (ι ⁻¹' fiberInKer π K (z₀ p₀))
          · exact ⟨u₁, by simp, relIlluminates_fiber_of_illuminates_preimage π ι (hz₀ p₀) hz
              (illuminates_of_mem_interior (by intro h0; rw [h0, norm_zero] at hu₁_norm; norm_num at hu₁_norm) hv_int)⟩
          · have hv_fr : v ∈ frontier (ι ⁻¹' fiberInKer π K (z₀ p₀)) \ U₀ :=
              ⟨by rw [(hFbody p₀).frontier_eq_sdiff]; exact ⟨hv_mem, hv_int⟩, hvU⟩
            obtain ⟨d, hdL, hdill⟩ := hu₁₂_ill v hv_fr
            exact ⟨d, hdL, relIlluminates_fiber_of_illuminates_preimage π ι (hz₀ p₀) hz hdill⟩
      · right
        dsimp [L_u]; rw [dif_pos hp.1, if_neg hp0]
        exact hLord_rel ⟨p, hp.1⟩ z hz)
    hc_pos
    (fun z hz_ext hz_nv p q hpq _ _ => by
      have hp_unm : p.1 ∈ unmatchedVerts (π '' K) pM0 qM0 :=
        ⟨p.2, by rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i⟩
      have hq_unm : q.1 ∈ unmatchedVerts (π '' K) pM0 qM0 :=
        ⟨q.2, by rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i⟩
      have hcol_pq : col p ≠ col q := col.valid hpq
      have hgap_pq : circularGapDeg (L_u p.1 ∪ L_u q.1) ≤ g := by
        by_cases hp0 : p.1 = p₀.1
        · have hp_eq : p = p₀ := Subtype.ext hp0
          have hq0 : q.1 ≠ p₀.1 := fun h => hpq.ne (hp_eq.trans (Subtype.ext h).symm)
          have hcol_q : col q ≠ col p₀ := by rw [← hp_eq]; exact hcol_pq.symm
          have hLp : L_u p.1 = {u₁, u₂} := by dsimp [L_u]; rw [dif_pos p.2, if_pos hp0]
          have hLq : L_u q.1 = Lord q := by dsimp [L_u]; rw [dif_pos q.2, if_neg hq0]
          rw [hLp, hLq, Finset.union_comm]
          exact hspecial_gap q hcol_q
        · by_cases hq0 : q.1 = p₀.1
          · have hq_eq : q = p₀ := Subtype.ext hq0
            have hcol_p : col p ≠ col p₀ := by rw [← hq_eq]; exact hcol_pq
            have hLp : L_u p.1 = Lord p := by dsimp [L_u]; rw [dif_pos p.2, if_neg hp0]
            have hLq : L_u q.1 = {u₁, u₂} := by dsimp [L_u]; rw [dif_pos q.2, if_pos hq0]
            rw [hLp, hLq]
            exact hspecial_gap p hcol_p
          · have hLp : L_u p.1 = Lord p := by dsimp [L_u]; rw [dif_pos p.2, if_neg hp0]
            have hLq : L_u q.1 = Lord q := by dsimp [L_u]; rw [dif_pos q.2, if_neg hq0]
            rw [hLp, hLq]
            -- One of `p, q` has color `col p₀` (`U_same`), the other has opposite color (`U_opp`)!
            have hband_disj : Disjoint (bandOf p) (bandOf q) := by
              dsimp [bandOf]
              by_cases h1 : col p = col p₀
              · rw [if_pos h1, if_neg (by rw [← h1]; exact hcol_pq.symm)]; exact hU_disj.symm
              · have h2 : col q = col p₀ := by
                  have := col p; have := col q; have := col p₀; omega
                rw [if_neg h1, if_pos h2]; exact hU_disj
            -- Apply `bands_edge_gap` on the two disjoint bands
            apply gap_le_of_hit
            intro a l hl _
            by_contra hno
            have hempty : Disjoint ((Lord p ∪ Lord q : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a l) :=
              Set.disjoint_left.mpr fun v hv hv' => hno ⟨v, hv, hv'⟩
            have hm1 : IsMissedStartGain (Lord p) (1 / 40) a := by
              refine ⟨l - (90 - 1 / 40), by dsimp [g] at hl; linarith, ?_⟩
              rw [show 90 - 1 / 40 + (l - (90 - 1 / 40)) = l by ring]
              exact hempty.mono_left (Finset.coe_subset.mpr Finset.subset_union_left)
            have hm2 : IsMissedStartGain (Lord q) (1 / 40) a := by
              refine ⟨l - (90 - 1 / 40), by dsimp [g] at hl; linarith, ?_⟩
              rw [show 90 - 1 / 40 + (l - (90 - 1 / 40)) = l by ring]
              exact hempty.mono_left (Finset.coe_subset.mpr Finset.subset_union_right)
            exact Set.disjoint_left.mp hband_disj (hLord_miss p a hm1) (hLord_miss q a hm2)
      have hne_pq : (L_u p.1 ∪ L_u q.1).Nonempty := by
        by_cases hp0 : p.1 = p₀.1
        · exact ⟨u₁, Finset.mem_union_left _ (by dsimp [L_u]; rw [dif_pos p.2, if_pos hp0]; simp)⟩
        · exact (hLord_ne p).mono (by dsimp [L_u]; rw [dif_pos p.2, if_neg hp0]; exact Finset.subset_union_left)
      have hunit_pq : ∀ d ∈ L_u p.1 ∪ L_u q.1, ‖d‖ = 1 := by
        intro d hd
        have hu_each : ∀ r : ↥(vertSet (π '' K)), ∀ d ∈ L_u r.1, ‖d‖ = 1 := by
          intro r d hdr; dsimp [L_u] at hdr; rw [dif_pos r.2] at hdr
          split_ifs at hdr with hr0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hdr
            rcases hdr with rfl | rfl <;> assumption
          · exact (hLord_ill r).2.1 d hdr
        rcases Finset.mem_union.mp hd with h | h
        · exact hu_each p d h
        · exact hu_each q d h
      obtain ⟨d, hdL, hd⟩ := planar_gap_margin_test π ι hα0 hg0 hsum (harc z hz_ext hz_nv)
        hne_pq hunit_pq hgap_pq
      rcases Finset.mem_union.mp hdL with hdp | hdq
      · exact ⟨p.1, Or.inl rfl, Or.inr ⟨hp_unm, d, hdp, hd⟩⟩
      · exact ⟨q.1, Or.inr rfl, Or.inr ⟨hq_unm, d, hdq, hd⟩⟩)
  -- Sum bound: `(L_u p₀).card + (W_u p₀).card ≤ 3`, every other vertex `≤ 4`!
  let S_unm : Finset (Euc n) :=
    (hB_poly.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts (π '' K) pM0 qM0 ⊆ vertSet (π '' K))).toFinset
  have hSunm_eq : (S_unm : Set (Euc n)) = vertSet (π '' K) := by
    ext x; simp only [S_unm, Finset.mem_coe, Set.Finite.mem_toFinset, unmatchedVerts, Set.mem_diff,
      Set.mem_union, Set.mem_range]
    constructor
    · exact fun h => h.1
    · intro hx; refine ⟨hx, ?_⟩; rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i
  have hSunm_card : S_unm.card = (vertSet (π '' K)).ncard := by
    rw [← Set.ncard_coe_finset, hSunm_eq]
  have hp₀_mem : p₀.1 ∈ S_unm := by
    rw [← Finset.mem_coe, hSunm_eq]; exact p₀.2
  have hp₀_cost : (L_u p₀.1).card + (W_u p₀.1).card ≤ 3 := by
    simp only [L_u, W_u, dif_pos p₀.2, ↓reduceIte, Finset.card_singleton]
    have : ({u₁, u₂} : Finset (Euc 2)).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hother_cost : ∀ p ∈ S_unm.erase p₀.1, (L_u p).card + (W_u p).card ≤ 4 := by
    intro p hp
    have hpne : p ≠ p₀.1 := (Finset.mem_erase.mp hp).1
    have hpV : p ∈ vertSet (π '' K) := by
      rw [← hSunm_eq]; exact Finset.mem_coe.mpr (Finset.mem_erase.mp hp).2
    simp only [L_u, W_u, dif_pos hpV, if_neg hpne, Finset.card_empty, add_zero]
    exact (hLord_ill ⟨p, hpV⟩).1
  have hsum_le : (∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)) < 4 * S_unm.card := by
    rw [← Finset.add_sum_erase _ _ hp₀_mem]
    have hrest : (∑ p ∈ S_unm.erase p₀.1, ((L_u p).card + (W_u p).card)) ≤ 4 * (S_unm.erase p₀.1).card := by
      calc ∑ p ∈ S_unm.erase p₀.1, ((L_u p).card + (W_u p).card)
          ≤ ∑ _p ∈ S_unm.erase p₀.1, 4 := Finset.sum_le_sum hother_cost
        _ = 4 * (S_unm.erase p₀.1).card := by simp; ring
    have herase : (S_unm.erase p₀.1).card + 1 = S_unm.card := by
      rw [Finset.card_erase_of_mem hp₀_mem]
      have : 1 ≤ S_unm.card := Finset.card_pos.mpr ⟨p₀.1, hp₀_mem⟩
      omega
    omega
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hglobal
  change illuminationNumber K ≤ ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) at hglobal
  rw [← hSunm_card]
  exact hglobal.trans_lt hsum_le

private lemma matching_and_rigidity {q : ℕ} {φ η : ℝ}
    (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90) (hb : Bands q φ η)
    {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (hπ : Function.Surjective π) (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
    (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + η) (hα' : α < 90 + 1 / 40)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α) :
    illuminationNumber K + 2 * m ≤ 4 * (vertSet (π '' K)).ncard ∧
    ((vertSet (π '' K)).ncard ≤ 2 ^ n →
      illuminationNumber K ≤ 2 ^ (n + 2) ∧
      (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)) := by
  have hmatch : ∀ {k : ℕ}, HasCompatibleMatching (π '' K) k →
      illuminationNumber K + 2 * k ≤ 4 * (vertSet (π '' K)).ncard := by
    intro k hk
    exact matching_bound_of_bands hφ hφ' hb hn π hπ K hK hB_body hB_poly
      hcol hfib hk α hα0 hα (by linarith) harc
  have hm' := hmatch hm
  refine ⟨hm', ?_⟩
  intro hv
  have hpow : 2 ^ (n + 2) = 4 * 2 ^ n := by
    rw [pow_add]
    ring
  refine ⟨by omega, ?_, ?_⟩
  · intro heq
    have hbase : IsParallelotope (π '' K) := by
      apply base_parallelotope_of_matching_bound hn hB_body hB_poly hv _ hm
      intro k hk
      rw [← heq]
      exact hmatch hk
    have hprod : IsAffineProductWithBox (r := 2) K (π '' K) := by
      by_contra hnp
      have hs := special_fiber_saving hφ hφ' hn π hπ K hK hB_body hB_poly
        hbase hfib α hα0 hα' harc hnp
      omega
    exact ((illuminationNumber_le_of_isAffineProductWithBox hn
      (by decide : 1 ≤ 2) hB_body hB_poly hprod).2.2 hv).2.mp heq
  · intro hpar
    exact hpar.illuminationNumber (by omega)

private lemma small_gain {a φ c : ℝ} (ha : 0 ≤ a) (hφ : a < φ)
    (hφ' : φ ≤ 90) (hc : c ≤ 1 / 4000) :
    c * (φ - a) < 1 / 40 := by
  have h := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hφ.le)
  linarith

/-- **Theorem 3.5(c)–(e):** Four-color (`360/7°`), five-color (`φ₅ = 54°`), and six-color
(`φ₆ = 60°`) transitions, compatible-matching savings (`4v - 2m`), and parallelotope rigidity. -/
theorem thm_chromatic_456_proof :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ((∀ φ : ℝ, 360 / 7 < φ → φ ≤ 90 → c * (φ - 360 / 7) ≤ deltaChromatic 4 φ) ∧
        (∀ φ : ℝ, 360 / 7 < φ → φ ≤ 90 →
          ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
            (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
            (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
            (hcol : (polytopeGraph (π '' K)).Colorable 4)
            (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
            {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
            (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + c * (φ - 360 / 7))
            (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
              HasRestrictedNormalArcBound π K z α),
            illuminationNumber K + 2 * m ≤ 4 * (vertSet (π '' K)).ncard ∧
            ((vertSet (π '' K)).ncard ≤ 2 ^ n →
              illuminationNumber K ≤ 2 ^ (n + 2) ∧
              (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)))) ∧
      ((∀ φ : ℝ, 0 < φ → φ ≤ 54 → deltaChromatic 5 φ = 0) ∧
        (∀ φ : ℝ, 54 < φ → φ ≤ 90 →
          c * (φ - 54) ≤ deltaChromatic 5 φ ∧ deltaChromatic 5 φ ≤ C * (φ - 54)) ∧
        (∀ φ : ℝ, 54 < φ → φ ≤ 90 →
          ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
            (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
            (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
            (hcol : (polytopeGraph (π '' K)).Colorable 5)
            (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
            {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
            (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + c * (φ - 54))
            (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
              HasRestrictedNormalArcBound π K z α),
            illuminationNumber K + 2 * m ≤ 4 * (vertSet (π '' K)).ncard ∧
            ((vertSet (π '' K)).ncard ≤ 2 ^ n →
              illuminationNumber K ≤ 2 ^ (n + 2) ∧
              (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)))) ∧
      ((∀ φ : ℝ, 0 < φ → φ ≤ 60 → deltaChromatic 6 φ = 0) ∧
        (∀ φ : ℝ, 60 < φ → φ ≤ 90 →
          (φ - 60) / 18 ≤ deltaChromatic 6 φ ∧ deltaChromatic 6 φ ≤ φ - 60)) := by
  obtain ⟨k₄, hk₄, h₄⟩ := four_bands
  obtain ⟨k₅, hk₅, h₅⟩ := five_bands
  let c := min (min k₄ k₅) (1 / 4000)
  have hc : 0 < c := lt_min (lt_min hk₄ hk₅) (by norm_num)
  have hc₄ : c ≤ k₄ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₅ : c ≤ k₅ := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : c ≤ 1 / 4000 := min_le_right _ _
  have h₄' : ∀ φ : ℝ, 360 / 7 < φ → φ ≤ 90 →
      ∃ η : ℝ, c * (φ - 360 / 7) ≤ η ∧ Bands 4 φ η := by
    intro φ hφ hφ'
    obtain ⟨η, hη, hb⟩ := h₄ φ hφ hφ'
    exact ⟨η, (mul_le_mul_of_nonneg_right hc₄ (sub_nonneg.mpr hφ.le)).trans hη, hb⟩
  have h₅' : ∀ φ : ℝ, 54 < φ → φ ≤ 90 →
      ∃ η : ℝ, c * (φ - 54) ≤ η ∧ Bands 5 φ η := by
    intro φ hφ hφ'
    obtain ⟨η, hη, hb⟩ := h₅ φ hφ hφ'
    exact ⟨η, (mul_le_mul_of_nonneg_right hc₅ (sub_nonneg.mpr hφ.le)).trans hη, hb⟩
  refine ⟨c, 15, hc, by norm_num, ⟨?_, ?_⟩, ⟨five_zero, ?_, ?_⟩, ⟨six_zero, ?_⟩⟩
  · intro φ hφ hφ'
    obtain ⟨η, hη, hb⟩ := h₄' φ hφ hφ'
    exact hη.trans (bands_lower (by decide) hb)
  · intro φ hφ hφ' n hn π hπ K hK hB_body hB_poly hcol hfib m hm α hα0 hα harc
    obtain ⟨η, hη, hb⟩ := h₄' φ hφ hφ'
    have hsmall := small_gain (by norm_num : (0 : ℝ) ≤ 360 / 7) hφ hφ' hc'
    exact matching_and_rigidity hφ hφ' hb hn π hπ K hK hB_body hB_poly
      hcol hfib hm α hα0 (by linarith) (by linarith) harc
  · intro φ hφ hφ'
    obtain ⟨η, hη, hb⟩ := h₅' φ hφ hφ'
    exact ⟨hη.trans (bands_lower (by decide) hb), five_upper φ hφ hφ'⟩
  · intro φ hφ hφ' n hn π hπ K hK hB_body hB_poly hcol hfib m hm α hα0 hα harc
    obtain ⟨η, hη, hb⟩ := h₅' φ hφ hφ'
    have hsmall := small_gain (by norm_num : (0 : ℝ) ≤ 54) hφ hφ' hc'
    exact matching_and_rigidity (by linarith) hφ' hb hn π hπ K hK hB_body hB_poly
      hcol hfib hm α hα0 (by linarith) (by linarith) harc
  · intro φ hφ hφ'
    exact ⟨six_lower φ hφ hφ', six_upper φ hφ hφ'⟩

end HadwigerChromatic.Planar
