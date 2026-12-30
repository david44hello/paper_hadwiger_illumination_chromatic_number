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
# Theorem 3.5(a)–(b): Chromatic Phase Transitions for `q = 2` and `q = 3` Colors

Proves parts (a) and (b) of Theorem 3.5 (`thm:chromatic`, Section 9 of the paper, version 1).
-/

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.Planar

private lemma arc_mono {a b g h : ℝ} (hab : a ≤ b) (hend : b + h ≤ a + g) :
    openArcDeg b h ⊆ openArcDeg a g := by
  rintro u ⟨t, ⟨ht, ht'⟩, rfl⟩
  exact ⟨t, ⟨lt_of_le_of_lt hab ht, lt_of_lt_of_le ht' hend⟩, rfl⟩

private lemma min_angle_mono {C : Set (Euc 2)} {p q : ℝ}
    (h : HasMinLightAngle C q) (hpq : p ≤ q) :
    HasMinLightAngle C p := by
  intro z hz
  obtain ⟨a, ha⟩ := h z hz
  exact ⟨a, (arc_mono (le_refl a) (add_le_add_right hpq a)).trans ha⟩

private lemma empty_arc_zero (a : ℝ) : openArcDeg a 0 = ∅ := by
  ext u
  simp [openArcDeg]

private lemma gap_candidates_bdd (L : Finset (Euc 2)) :
    BddAbove {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧
      ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)} := by
  exact ⟨360, fun _ hg => hg.2.1⟩

private lemma gap_candidates_nonempty (L : Finset (Euc 2)) :
    {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧
      ∃ a : ℝ, Disjoint (L : Set (Euc 2)) (openArcDeg a g)}.Nonempty := by
  exact ⟨0, le_rfl, by norm_num, 0, by simp [empty_arc_zero]⟩

private lemma gap_ge_of_disjoint {L : Finset (Euc 2)} {a g : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 360)
    (h : Disjoint (L : Set (Euc 2)) (openArcDeg a g)) :
    g ≤ circularGapDeg L := by
  exact le_csSup (gap_candidates_bdd L) ⟨hg, hg', a, h⟩

private lemma gap_nonneg (L : Finset (Euc 2)) : 0 ≤ circularGapDeg L := by
  exact gap_ge_of_disjoint (a := 0) le_rfl (by norm_num) (by simp [empty_arc_zero])

private lemma gap_le_360 (L : Finset (Euc 2)) : circularGapDeg L ≤ 360 := by
  exact csSup_le (gap_candidates_nonempty L) fun _ hg => hg.2.1

private lemma gap_le_of_hits {L : Finset (Euc 2)} {g : ℝ}
    (h : ∀ a t : ℝ, g < t → t ≤ 360 →
      ∃ u ∈ L, u ∈ openArcDeg a t) :
    circularGapDeg L ≤ g := by
  apply csSup_le (gap_candidates_nonempty L)
  rintro t ⟨_, ht, a, ha⟩
  by_contra! hgt
  obtain ⟨u, hu, hu'⟩ := h a t hgt ht
  exact Set.disjoint_left.mp ha hu hu'

private lemma gap_union_le_left (L M : Finset (Euc 2)) :
    circularGapDeg (L ∪ M) ≤ circularGapDeg L := by
  apply csSup_le (gap_candidates_nonempty _)
  rintro t ⟨ht, ht', a, ha⟩
  apply gap_ge_of_disjoint ht ht' (a := a)
  exact Set.disjoint_left.mpr fun _ hu hv =>
    Set.disjoint_left.mp ha (Finset.mem_union_left _ hu) hv

private lemma edge_gap_le_max {V : Type*} {G : SimpleGraph V}
    {L : V → Finset (Euc 2)} {u v : V} (huv : G.Adj u v) :
    circularGapDeg (L u ∪ L v) ≤ maxEdgeGap G L := by
  unfold maxEdgeGap
  apply le_csSup
  · refine ⟨360, ?_⟩
    rintro _ ⟨x, y, _, rfl⟩
    exact gap_le_360 _
  · exact ⟨u, v, huv, rfl⟩

private lemma max_edge_gap_nonneg {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) (L : V → Finset (Euc 2)) :
    0 ≤ maxEdgeGap G L := by
  obtain ⟨u, v, huv⟩ := hG
  exact (gap_nonneg _).trans (edge_gap_le_max huv)

private lemma max_edge_gap_le {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) {L : V → Finset (Euc 2)} {g : ℝ}
    (h : ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ g) :
    maxEdgeGap G L ≤ g := by
  obtain ⟨u, v, huv⟩ := hG
  apply csSup_le
  · exact ⟨_, u, v, huv, rfl⟩
  · rintro _ ⟨x, y, hxy, rfl⟩
    exact h x y hxy

private lemma gap_le_of_missed_disjoint {L M : Finset (Euc 2)} {η : ℝ}
    (h : ∀ s, IsMissedStartGain L η s → ¬ IsMissedStartGain M η s) :
    circularGapDeg (L ∪ M) ≤ 90 - η := by
  apply csSup_le (gap_candidates_nonempty _)
  rintro t ⟨_, _, a, ha⟩
  by_contra! ht
  have he : 90 - η + (t - (90 - η)) = t := by ring
  apply h a
  · refine ⟨t - (90 - η), by linarith, ?_⟩
    rw [he]
    exact Set.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp ha (Finset.mem_union_left _ hu) hv
  · refine ⟨t - (90 - η), by linarith, ?_⟩
    rw [he]
    exact Set.disjoint_left.mpr fun _ hu hv =>
      Set.disjoint_left.mp ha (Finset.mem_union_right _ hu) hv

private lemma deg_strict : StrictMono degToRad := by
  intro x y hxy
  exact mul_lt_mul_of_pos_right hxy (by positivity : 0 < Real.pi / 180)

private lemma deg_zero : degToRad 0 = 0 := by
  simp [degToRad]

private lemma cos_deg_strict {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ 180) :
    Real.cos (degToRad y) < Real.cos (degToRad x) := by
  apply Real.strictAntiOn_cos
  · exact ⟨by simpa [deg_zero] using deg_strict.monotone hx,
      by simpa [degToRad_180] using deg_strict.monotone (hxy.le.trans hy)⟩
  · exact ⟨by simpa [deg_zero] using deg_strict.monotone (hx.trans hxy.le),
      by simpa [degToRad_180] using deg_strict.monotone hy⟩
  · exact deg_strict hxy

private lemma cos_deg_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 180) :
    Real.cos (degToRad y) ≤ Real.cos (degToRad x) := by
  rcases hxy.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (cos_deg_strict hx h hy).le

private lemma cos_deg_neg (x : ℝ) :
    Real.cos (degToRad (-x)) = Real.cos (degToRad x) := by
  simp [degToRad]

private lemma cos_deg_abs (x : ℝ) :
    Real.cos (degToRad |x|) = Real.cos (degToRad x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, cos_deg_neg]

private lemma cos_deg_reflect (x : ℝ) :
    Real.cos (degToRad (360 - x)) = Real.cos (degToRad x) := by
  rw [degToRad_sub, degToRad_360, Real.cos_sub]
  simp

private lemma cos_deg_outside {b x : ℝ} (hb : 0 ≤ b)
    (hlo : b ≤ x) (hhi : x ≤ 360 - b) :
    Real.cos (degToRad x) ≤ Real.cos (degToRad b) := by
  by_cases h : x ≤ 180
  · exact cos_deg_mono hb hlo h
  · rw [← cos_deg_reflect x]
    exact cos_deg_mono hb (by linarith) (by linarith)

private lemma cos_deg_nonneg {x : ℝ} (hlo : -90 ≤ x) (hhi : x ≤ 90) :
    0 ≤ Real.cos (degToRad x) := by
  have h := cos_deg_mono (abs_nonneg x) (abs_le.mpr ⟨hlo, hhi⟩)
    (by norm_num : (90 : ℝ) ≤ 180)
  rw [cos_deg_abs, degToRad_90, Real.cos_pi_div_two] at h
  exact h

private lemma ray_ne_of_sub {x y : ℝ} (h₀ : 0 < y - x) (h₁ : y - x < 360) :
    unitVecDeg x ≠ unitVecDeg y := by
  have hcos : Real.cos (degToRad (y - x)) < 1 := by
    by_cases h : y - x ≤ 180
    · simpa [deg_zero] using cos_deg_strict (le_refl (0 : ℝ)) h₀ h
    · rw [← cos_deg_reflect]
      simpa [deg_zero] using cos_deg_strict (le_refl (0 : ℝ))
        (show 0 < 360 - (y - x) by linarith) (by linarith)
  intro he
  rw [← unitVecDeg_inner, he, real_inner_self_eq_norm_sq, unitVecDeg_norm] at hcos
  norm_num at hcos

private lemma ray_eq_on_turn {a x y : ℝ} (hx : x ∈ Set.Ioo a (a + 360))
    (hy : y ∈ Set.Ioo a (a + 360)) (he : unitVecDeg x = unitVecDeg y) :
    x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim (ray_ne_of_sub (by linarith) (by linarith [hx.1, hy.2]) he)
  · exact h
  · exact False.elim (ray_ne_of_sub (by linarith) (by linarith [hy.1, hx.2]) he.symm)

private lemma separated_arcs {a s t g h : ℝ}
    (hs : 0 ≤ s) (hs' : s + g ≤ 360)
    (ht : 0 ≤ t) (ht' : t + h ≤ 360)
    (hsep : s + g ≤ t ∨ t + h ≤ s) :
    Disjoint (openArcDeg (a + s) g) (openArcDeg (a + t) h) := by
  apply Set.disjoint_left.mpr
  rintro u ⟨x, ⟨hx, hx'⟩, rfl⟩ ⟨y, ⟨hy, hy'⟩, he⟩
  have hxy : x = y :=
    ray_eq_on_turn (a := a) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ he
  rcases hsep with hsep | hsep <;> linarith

private lemma periodic_ray (x : ℝ) (k : ℤ) :
    unitVecDeg (x + (k : ℝ) * 360) = unitVecDeg x := by
  have hp : Function.Periodic unitVecDeg 360 := unitVecDeg_periodic
  simpa [zsmul_eq_mul] using hp.zsmul k x

private lemma cross_injective {θ ε : ℝ} (hε : ε ≤ 1) {f : Fin 4 → ℝ}
    (hf : ∀ i : Fin 4, |f i - (θ + 90 * (i : ℝ))| < ε) :
    Function.Injective (fun i => unitVecDeg (f i)) := by
  have hlt : ∀ i j : Fin 4, i < j → unitVecDeg (f i) ≠ unitVecDeg (f j) := by
    intro i j hij
    have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by
      exact_mod_cast (show i.val + 1 ≤ j.val from hij)
    have hi : 0 ≤ (i : ℝ) := by positivity
    have hj : (j : ℝ) ≤ 3 := by
      exact_mod_cast (show j.val ≤ 3 by omega)
    obtain ⟨hi₀, hi₁⟩ := abs_lt.mp (hf i)
    obtain ⟨hj₀, hj₁⟩ := abs_lt.mp (hf j)
    exact ray_ne_of_sub (by linarith) (by linarith)
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact False.elim (hlt i j h he)
  · exact h
  · exact False.elim (hlt j i h he.symm)

private lemma cross_gap {θ ε : ℝ} {f : Fin 4 → ℝ}
    (hf : ∀ i : Fin 4, |f i - (θ + 90 * (i : ℝ))| < ε) :
    circularGapDeg (Finset.univ.image fun i => unitVecDeg (f i)) ≤ 90 + 2 * ε := by
  apply gap_le_of_hits
  intro a t ht _
  let k : ℤ := ⌊(a + ε - θ) / 360⌋
  have hk₀ : (k : ℝ) ≤ (a + ε - θ) / 360 := Int.floor_le _
  have hk₁ : (a + ε - θ) / 360 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  let b := a + ε - (k : ℝ) * 360
  have hb₀ : θ ≤ b := by dsimp [b]; linarith
  have hb₁ : b < θ + 360 := by dsimp [b]; linarith
  have aux : ∀ (i : Fin 4) (j : ℤ),
      a + ε ≤ θ + 90 * (i : ℝ) + (j : ℝ) * 360 →
      θ + 90 * (i : ℝ) + (j : ℝ) * 360 ≤ a + ε + 90 →
      ∃ u ∈ Finset.univ.image (fun i => unitVecDeg (f i)), u ∈ openArcDeg a t := by
    intro i j hlo hhi
    obtain ⟨h₀, h₁⟩ := abs_lt.mp (hf i)
    refine ⟨unitVecDeg (f i), Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
      f i + (j : ℝ) * 360, ⟨by linarith, by linarith⟩, (periodic_ray _ _).symm⟩
  by_cases h₁ : b ≤ θ + 90
  · apply aux 1 k <;> norm_num <;> dsimp [b] at * <;> linarith
  by_cases h₂ : b ≤ θ + 180
  · apply aux 2 k <;> norm_num <;> dsimp [b] at * <;> linarith
  by_cases h₃ : b ≤ θ + 270
  · apply aux 3 k <;> norm_num <;> dsimp [b] at * <;> linarith
  · apply aux 0 (k + 1) <;> norm_num <;> dsimp [b] at * <;> linarith

private lemma four_near_cross {C : Set (Euc 2)} (hC : IsConvexBody C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ circularGapDeg L ≤ 90 + ε := by
  obtain ⟨θ, hθ⟩ := planar_orthogonal_cross hC
  let e := min 1 (ε / 2)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  obtain ⟨f, δ, hδ, hf, hserve⟩ := hθ e he
  refine ⟨Finset.univ.image (fun i => unitVecDeg (f i)), ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Finset.card_image_of_injective _ (cross_injective (min_le_left _ _) hf)]
    simp
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact unitVecDeg_norm _
  · exact hserve f (by intro i; simpa using hδ)
  · exact (cross_gap hf).trans (by
      have : e ≤ ε / 2 := min_le_right _ _
      linarith)

private noncomputable def listCosts {V : Type*} (G : SimpleGraph V)
    (C : V → Set (Euc 2)) : Set ℝ :=
  {m : ℝ | ∃ L : V → Finset (Euc 2),
    (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L}

private noncomputable def bodyCosts {V : Type*} (φ : ℝ) (G : SimpleGraph V) : Set ℝ :=
  {t : ℝ | ∃ C : V → Set (Euc 2),
    (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
    t = sInf (listCosts G C)}

private lemma list_costs_nonempty {V : Type*} {G : SimpleGraph V}
    {C : V → Set (Euc 2)} (hC : ∀ u, IsConvexBody (C u)) :
    (listCosts G C).Nonempty := by
  choose L hL using fun u => four_near_cross (hC u) (show (0 : ℝ) < 1 by norm_num)
  exact ⟨_, L, fun u => (hL u).1, rfl⟩

private lemma list_costs_bdd_below {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) (C : V → Set (Euc 2)) :
    BddBelow (listCosts G C) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨L, _, rfl⟩
  exact max_edge_gap_nonneg hG L

private lemma body_cost_le_90 {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) {C : V → Set (Euc 2)}
    (hC : ∀ u, IsConvexBody (C u)) :
    sInf (listCosts G C) ≤ 90 := by
  by_contra! h
  let ε := (sInf (listCosts G C) - 90) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  choose L hL using fun u => four_near_cross (hC u) hε
  have h₁ : sInf (listCosts G C) ≤ maxEdgeGap G L :=
    csInf_le (list_costs_bdd_below hG C) ⟨L, fun u => (hL u).1, rfl⟩
  have h₂ : maxEdgeGap G L ≤ 90 + ε :=
    max_edge_gap_le hG fun u v _ =>
      (gap_union_le_left (L u) (L v)).trans (hL u).2
  dsimp [ε] at h₂
  linarith

private lemma body_costs_bdd_above {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) (φ : ℝ) :
    BddAbove (bodyCosts φ G) := by
  refine ⟨90, ?_⟩
  rintro _ ⟨C, hC, rfl⟩
  exact body_cost_le_90 hG fun u => (hC u).1

private lemma body_gap_le_of_forall {V : Type*} {G : SimpleGraph V}
    {φ g : ℝ} (hg : 0 ≤ g)
    (h : ∀ C : V → Set (Euc 2),
      (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) →
      sInf (listCosts G C) ≤ g) :
    bodyGapAngle φ G ≤ g := by
  change sSup (bodyCosts φ G) ≤ g
  by_cases hne : (bodyCosts φ G).Nonempty
  · apply csSup_le hne
    rintro _ ⟨C, hC, rfl⟩
    exact h C hC
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hg

private lemma delta_body_nonneg {V : Type*} {G : SimpleGraph V}
    (hG : HasEdge G) (φ : ℝ) : 0 ≤ deltaBodyAngle φ G := by
  unfold deltaBodyAngle
  apply sub_nonneg.mpr
  exact body_gap_le_of_forall (by norm_num) fun _ hC =>
    body_cost_le_90 hG fun u => (hC u).1

private noncomputable def chromaticCosts (q : ℕ) (φ : ℝ) : Set ℝ :=
  {t : ℝ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
    HasEdge G ∧ finChromaticNumber G = q ∧ t = deltaBodyAngle φ G}

private lemma chromatic_costs_bdd (q : ℕ) (φ : ℝ) :
    BddBelow (chromaticCosts q φ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, hG, _, rfl⟩
  exact delta_body_nonneg hG φ

private lemma delta_chromatic_nonneg (q : ℕ) (φ : ℝ) :
    0 ≤ deltaChromatic q φ := by
  change 0 ≤ sInf (chromaticCosts q φ)
  by_cases hne : (chromaticCosts q φ).Nonempty
  · apply le_csInf hne
    rintro _ ⟨_, _, hG, _, rfl⟩
    exact delta_body_nonneg hG φ
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma delta_chromatic_le_graph {m q : ℕ} {G : SimpleGraph (Fin m)}
    (hG : HasEdge G) (hq : finChromaticNumber G = q) (φ : ℝ) :
    deltaChromatic q φ ≤ deltaBodyAngle φ G := by
  exact csInf_le (chromatic_costs_bdd q φ) ⟨m, G, hG, hq, rfl⟩

private lemma multipartite_model (q : ℕ) (hq : 2 ≤ q) (I : Type)
    [Fintype I] [Nonempty I] :
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (e : Fin q × I ≃ Fin m),
      HasEdge G ∧ finChromaticNumber G = q ∧
      ∀ x y : Fin q × I, G.Adj (e x) (e y) ↔ x.1 ≠ y.1 := by
  let m := Fintype.card (Fin q × I)
  let e : Fin q × I ≃ Fin m := Fintype.equivFin _
  let G : SimpleGraph (Fin m) :=
    { Adj := fun x y => (e.symm x).1 ≠ (e.symm y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => h rfl⟩ }
  have hadj : ∀ x y : Fin q × I, G.Adj (e x) (e y) ↔ x.1 ≠ y.1 := by
    intro x y
    change (e.symm (e x)).1 ≠ (e.symm (e y)).1 ↔ _
    simp
  let z : I := Classical.choice inferInstance
  have hcolor : G.Colorable q := by
    refine ⟨⟨fun x => (e.symm x).1, ?_⟩⟩
    intro x y h
    exact h
  have hmin : ∀ k : ℕ, G.Colorable k → q ≤ k := by
    intro k hk
    obtain ⟨c⟩ := hk
    have hinj : Function.Injective (fun i : Fin q => c (e (i, z))) := by
      intro i j hij
      by_contra hne
      have hc : c (e (i, z)) ≠ c (e (j, z)) :=
        c.map_rel ((hadj _ _).mpr hne)
      exact hc hij
    simpa using Fintype.card_le_of_injective _ hinj
  refine ⟨m, G, e, ?_, ?_, hadj⟩
  · let i : Fin q := ⟨0, by omega⟩
    let j : Fin q := ⟨1, by omega⟩
    refine ⟨e (i, z), e (j, z), (hadj _ _).mpr ?_⟩
    simp [i, j]
  · unfold finChromaticNumber
    have hne : {k : ℕ | G.Colorable k}.Nonempty := ⟨q, hcolor⟩
    exact le_antisymm (Nat.sInf_le hcolor)
      (hmin _ (Nat.sInf_mem hne))

private lemma chromatic_costs_nonempty {q : ℕ} (hq : 2 ≤ q) (φ : ℝ) :
    (chromaticCosts q φ).Nonempty := by
  obtain ⟨m, G, _, hG, hχ, _⟩ := multipartite_model q hq Unit
  exact ⟨_, m, G, hG, hχ, rfl⟩

private def Bands (q : ℕ) (φ η : ℝ) : Prop :=
  ∃ U : Fin q → Set ℝ, (∀ i, IsWorkingSetGain φ η (U i)) ∧
    ∀ i j, i ≠ j → Disjoint (U i) (U j)

private lemma bands_lists {V : Type*} {G : SimpleGraph V} {q : ℕ} {φ η : ℝ}
    (hbands : Bands q φ η) (hcol : G.Colorable q)
    {C : V → Set (Euc 2)}
    (hC : ∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) :
    ∃ L : V → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) ∧
      ∀ u v, G.Adj u v → circularGapDeg (L u ∪ L v) ≤ 90 - η := by
  obtain ⟨U, hU, hd⟩ := hbands
  obtain ⟨c⟩ := hcol
  choose L hL using fun u => (hU (c u)).2.2.2 (C u) (hC u).1 (hC u).2
  refine ⟨L, fun u => (hL u).1, ?_⟩
  intro u v huv
  apply gap_le_of_missed_disjoint
  intro s hu hv
  exact Set.disjoint_left.mp (hd _ _ (c.map_rel huv)) ((hL u).2 s hu) ((hL v).2 s hv)

private lemma colorable_of_fin_chromatic {V : Type*} [Fintype V]
    {G : SimpleGraph V} {q : ℕ} (hχ : finChromaticNumber G = q) :
    G.Colorable q := by
  have hne : {k : ℕ | G.Colorable k}.Nonempty := by
    let e := Fintype.equivFin V
    refine ⟨Fintype.card V, ⟨⟨e, ?_⟩⟩⟩
    intro x y hxy
    exact fun h => hxy.ne (e.injective h)
  rw [← hχ]
  exact Nat.sInf_mem hne

private lemma bands_delta {q : ℕ} (hq : 2 ≤ q) {φ η : ℝ} (hη : η ≤ 90)
    (hbands : Bands q φ η) : η ≤ deltaChromatic q φ := by
  apply le_csInf (chromatic_costs_nonempty hq φ)
  rintro _ ⟨m, G, hG, hχ, rfl⟩
  have hb : bodyGapAngle φ G ≤ 90 - η := by
    apply body_gap_le_of_forall (by linarith)
    intro C hC
    obtain ⟨L, hL, hgap⟩ :=
      bands_lists hbands (colorable_of_fin_chromatic hχ) hC
    exact (csInf_le (list_costs_bdd_below hG C) ⟨L, hL, rfl⟩).trans
      (max_edge_gap_le hG hgap)
  unfold deltaBodyAngle
  linarith

private noncomputable def missedTests (T : Finset ℝ) (a g : ℝ)
    (L : Finset (Euc 2)) : Finset ℝ :=
  T.filter fun s => Disjoint (L : Set (Euc 2)) (openArcDeg (a + s) g)

private lemma missed_mem {T : Finset ℝ} {a g s : ℝ} {L : Finset (Euc 2)} :
    s ∈ missedTests T a g L ↔
      s ∈ T ∧ Disjoint (L : Set (Euc 2)) (openArcDeg (a + s) g) := by
  exact Finset.mem_filter

private lemma misses_force_gap {L M : Finset (Euc 2)} {x y g : ℝ}
    (hg : g ≤ 360) (hxy : |x - y| ≤ g)
    (hL : Disjoint (L : Set (Euc 2)) (openArcDeg x g))
    (hM : Disjoint (M : Set (Euc 2)) (openArcDeg y g)) :
    g - |x - y| ≤ circularGapDeg (L ∪ M) := by
  apply gap_ge_of_disjoint (sub_nonneg.mpr hxy)
    (by linarith [abs_nonneg (x - y)]) (a := max x y)
  apply Set.disjoint_left.mpr
  intro u hu hv
  have h₁ : max x y + (g - |x - y|) ≤ x + g := by
    rcases le_total x y with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      linarith
    · rw [max_eq_left h]
      linarith [abs_nonneg (x - y)]
  have h₂ : max x y + (g - |x - y|) ≤ y + g := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      linarith [abs_nonneg (x - y)]
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      linarith
  rcases Finset.mem_union.mp hu with hu | hu
  · exact Set.disjoint_left.mp hL hu (arc_mono (le_max_left _ _) h₁ hv)
  · exact Set.disjoint_left.mp hM hu (arc_mono (le_max_right _ _) h₂ hv)

private lemma saturated_tests {q b : ℕ} {T : Finset ℝ} (hcard : T.card = q * b)
    (B : Fin q → Finset ℝ) (hsub : ∀ i, B i ⊆ T)
    (hsize : ∀ i, b ≤ (B i).card)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    ∀ s ∈ T, ∃ i, s ∈ B i := by
  have hpair : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin q))) B := by
    intro i _ j _ hij
    exact hd i j hij
  have hle : T.card ≤ (Finset.univ.biUnion B).card := by
    rw [Finset.card_biUnion hpair, hcard]
    calc
      q * b = ∑ _i : Fin q, b := by simp
      _ ≤ ∑ i : Fin q, (B i).card := Finset.sum_le_sum fun i _ => hsize i
  have hsub' : Finset.univ.biUnion B ⊆ T := by
    intro s hs
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    exact hsub i hi
  have he := Finset.eq_of_subset_of_card_le hsub' hle
  intro s hs
  rw [← he] at hs
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
  exact ⟨i, hi⟩

private lemma finite_rotation_obstruction {q b : ℕ} (hq : 2 ≤ q) (hb : 0 < b)
    {T : Finset ℝ} (hcard : T.card = q * b)
    (hT : ∀ s ∈ T, 0 ≤ s ∧ s ≤ 360)
    {g φ : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 360)
    (hbody : ∀ a : ℝ, ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C φ ∧
      ∀ L, IsFourUnitIllum C L → b ≤ (missedTests T a g L).card) :
    deltaChromatic q φ ≤ 90 - g := by
  by_contra! hbad
  let d := (g + (90 - deltaChromatic q φ)) / 2
  have hd : d < g := by dsimp [d]; linarith
  have hd' : 90 - d < deltaChromatic q φ := by dsimp [d]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (360 / (g - d))
  have hN' : 360 < (N : ℝ) * (g - d) := (div_lt_iff₀ (by linarith)).mp hN
  have hNp : 0 < (N : ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn (sub_nonneg.mpr hd.le)
    linarith
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  obtain ⟨s₀, hs₀⟩ := hTne
  let I := ↥T × ↥T × Fin (N + 1)
  let z : I := (⟨s₀, hs₀⟩, ⟨s₀, hs₀⟩, 0)
  letI : Nonempty I := ⟨z⟩
  let angle : I → ℝ := fun x =>
    ((x.2.1 : ℝ) - (x.1 : ℝ)) * (x.2.2.val : ℝ) / (N : ℝ)
  have hz : angle z = 0 := by simp [angle, z]
  obtain ⟨m, G, e, hG, hχ, hadj⟩ := multipartite_model q hq I
  choose C hC hφ hmiss using hbody
  let D : Fin m → Set (Euc 2) := fun x => C (angle (e.symm x).2)
  have hD : ∀ x, IsConvexBody (D x) ∧ HasMinLightAngle (D x) φ :=
    fun x => ⟨hC _, hφ _⟩
  have hcost : sInf (listCosts G D) ≤ bodyGapAngle φ G :=
    le_csSup (body_costs_bdd_above hG φ) ⟨D, hD, rfl⟩
  have hδ := delta_chromatic_le_graph hG hχ φ
  unfold deltaBodyAngle at hδ
  have hlow : d ≤ sInf (listCosts G D) := by
    apply le_csInf (list_costs_nonempty (G := G) (fun x => (hD x).1))
    rintro _ ⟨L, hL, rfl⟩
    by_contra! hsmall
    have hd₀ : 0 ≤ d := (max_edge_gap_nonneg hG L).trans hsmall.le
    let B := fun (i : Fin q) (x : I) => missedTests T (angle x) g (L (e (i, x)))
    have hsize : ∀ i x, b ≤ (B i x).card := by
      intro i x
      apply hmiss (angle x)
      simpa [D] using hL (e (i, x))
    have hsub : ∀ i x, B i x ⊆ T := by
      intro i x s hs
      exact (missed_mem.mp hs).1
    have hsep : ∀ i j : Fin q, i ≠ j → ∀ x y : I, ∀ s t : ℝ,
        s ∈ B i x → t ∈ B j y →
        g - d ≤ |(angle x + s) - (angle y + t)| := by
      intro i j hij x y s t hs ht
      by_contra! hclose
      have hgap := misses_force_gap hg' (show
          |(angle x + s) - (angle y + t)| ≤ g by linarith)
        (missed_mem.mp hs).2 (missed_mem.mp ht).2
      have hmax := edge_gap_le_max (L := L) ((hadj (i, x) (j, y)).mpr hij)
      linarith
    have hcover : ∀ x : I, ∀ s ∈ T, ∃ i, s ∈ B i x := by
      intro x
      apply saturated_tests hcard (fun i => B i x) (fun i => hsub i x)
        (fun i => hsize i x)
      intro i j hij
      apply Finset.disjoint_left.mpr
      intro s hi hj
      have h := hsep i j hij x x s s hi hj
      simp only [sub_self, abs_zero] at h
      linarith
    have hstep : ∀ i x y s, s ∈ B i x → |angle x - angle y| < g - d →
        s ∈ B i y := by
      intro i x y s hs hxy
      obtain ⟨j, hj⟩ := hcover y s (hsub i x hs)
      by_cases hij : i = j
      · exact hij.symm ▸ hj
      · have h := hsep i j hij x y s s hs hj
        rw [add_sub_add_right_eq_sub] at h
        linarith
    let i : Fin q := ⟨0, by omega⟩
    let j : Fin q := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_of_lt_of_le hb (hsize i z))
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (lt_of_lt_of_le hb (hsize j z))
    have hsT := hsub i z hs
    have htT := hsub j z ht
    let path : Fin (N + 1) → I := fun k => (⟨s, hsT⟩, ⟨t, htT⟩, k)
    have hpath : ∀ k : ℕ, ∀ hk : k ≤ N, s ∈ B i (path ⟨k, by omega⟩) := by
      intro k
      induction k with
      | zero =>
        intro hk
        apply hstep i z _ s hs
        simp [angle, path, z, sub_pos.mpr hd]
      | succ k ih =>
        intro hk
        apply hstep i _ _ s (ih (by omega))
        have he :
            angle (path ⟨k, by omega⟩) - angle (path ⟨k + 1, by omega⟩) =
              (s - t) / (N : ℝ) := by
          simp only [angle, path, Nat.cast_add, Nat.cast_one]
          ring
        rw [he, abs_div, abs_of_pos hNp]
        apply (div_lt_iff₀ hNp).mpr
        rw [mul_comm]
        apply lt_of_le_of_lt _ hN'
        exact abs_le.mpr ⟨by linarith [(hT s hsT).1, (hT t htT).2],
          by linarith [(hT s hsT).2, (hT t htT).1]⟩
    have hlast : angle (path ⟨N, by omega⟩) = t - s := by
      change (t - s) * (N : ℝ) / (N : ℝ) = t - s
      exact mul_div_cancel_right₀ _ hNp.ne'
    have h := hsep i j hij _ z s t (hpath N le_rfl) ht
    rw [hlast, hz, sub_add_cancel, zero_add, sub_self, abs_zero] at h
    linarith
  linarith

private lemma hits_card {P : Finset ℝ} {a w : ℝ} {L : Finset (Euc 2)}
    (hrange : ∀ p ∈ P, 0 ≤ p ∧ p + w ≤ 360)
    (hsep : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + w ≤ q ∨ q + w ≤ p)
    (hhit : ∀ p ∈ P, ∃ u ∈ L, u ∈ openArcDeg (a + p) w) :
    ∃ A : Finset (Euc 2), A ⊆ L ∧ A.card = P.card ∧
      ∀ u ∈ A, ∃ p ∈ P, u ∈ openArcDeg (a + p) w := by
  choose! f hf hf' using hhit
  refine ⟨P.image f, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact hf p hp
  · apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hne
    have hd := separated_arcs (a := a) (hrange p hp).1 (hrange p hp).2
      (hrange q hq).1 (hrange q hq).2 (hsep p hp q hq hne)
    exact Set.disjoint_left.mp hd (hf' p hp) (he.symm ▸ hf' q hq)
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact ⟨p, hp, hf' p hp⟩

private lemma count_missed {P T : Finset ℝ} {a w g : ℝ} {L : Finset (Euc 2)}
    (hp : ∀ p ∈ P, 0 ≤ p ∧ p + w ≤ 360)
    (ht : ∀ t ∈ T, 0 ≤ t ∧ t + g ≤ 360)
    (hpp : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + w ≤ q ∨ q + w ≤ p)
    (htt : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s + g ≤ t ∨ t + g ≤ s)
    (hpt : ∀ p ∈ P, ∀ t ∈ T, p + w ≤ t ∨ t + g ≤ p)
    (hhit : ∀ p ∈ P, ∃ u ∈ L, u ∈ openArcDeg (a + p) w) :
    P.card + T.card ≤ L.card + (missedTests T a g L).card := by
  let M := missedTests T a g L
  let H := T \ M
  have hsub : M ⊆ T := fun _ hs => (missed_mem.mp hs).1
  have hH : H ⊆ T := Finset.sdiff_subset
  have hhit' : ∀ t ∈ H, ∃ u ∈ L, u ∈ openArcDeg (a + t) g := by
    intro t htH
    obtain ⟨htT, htM⟩ := Finset.mem_sdiff.mp htH
    by_contra! h
    exact htM (missed_mem.mpr ⟨htT, Set.disjoint_left.mpr fun u hu hv => h u hu hv⟩)
  obtain ⟨A, hA, hAc, hAu⟩ := hits_card hp hpp hhit
  obtain ⟨B, hB, hBc, hBu⟩ := hits_card
    (fun t htH => ht t (hH htH))
    (fun s hs t ht' => htt s (hH hs) t (hH ht')) hhit'
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨p, hpP, hup⟩ := hAu u hu
    obtain ⟨t, htH, hut⟩ := hBu u hv
    have htT := hH htH
    exact Set.disjoint_left.mp (separated_arcs (hp p hpP).1 (hp p hpP).2
      (ht t htT).1 (ht t htT).2 (hpt p hpP t htT)) hup hut
  have hle := Finset.card_le_card (Finset.union_subset hA hB)
  rw [Finset.card_union_of_disjoint hd, hAc, hBc] at hle
  have hc : H.card = T.card - M.card := Finset.card_sdiff_of_subset hsub
  have hm : M.card ≤ T.card := Finset.card_le_card hsub
  change P.card + T.card ≤ L.card + M.card
  omega

private def ForcedPair (C : Set (Euc 2)) (a b w : ℝ) : Prop :=
  ∀ L : Finset (Euc 2), IlluminatesSet C L (frontier C) →
    (∃ u ∈ L, u ∈ openArcDeg a w) ∧ (∃ u ∈ L, u ∈ openArcDeg b w)

private lemma norm_ball_angle {C : Set (Euc 2)} {w : ℝ}
    (hw : 0 < w) (hw' : w ≤ 90)
    (hC : IsConvexBody C)
    (hin : Metric.ball (0 : Euc 2) (Real.sin (degToRad (w / 2))) ⊆ C)
    (hout : C ⊆ Metric.closedBall (0 : Euc 2) 1) :
    HasMinLightAngle C w := by
  intro x hx
  let r := Real.sin (degToRad (w / 2))
  let c := Real.cos (degToRad (w / 2))
  have hr : 0 < r := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · simpa [deg_zero] using deg_strict (show 0 < w / 2 by linarith)
    · simpa [degToRad_180] using deg_strict (show w / 2 < 180 by linarith)
  have hc : 0 < c := by
    have h := cos_deg_strict (show 0 ≤ w / 2 by linarith)
      (show w / 2 < 90 by linarith) (by norm_num : (90 : ℝ) ≤ 180)
    rw [degToRad_90, Real.cos_pi_div_two] at h
    exact h
  have hbi : Metric.ball (0 : Euc 2) r ⊆ interior C :=
    interior_maximal hin Metric.isOpen_ball
  have hxne : x ≠ 0 := by
    intro he
    have hxint : x ∈ interior C := hbi (by simpa [he] using hr)
    exact ((hC.frontier_eq_sdiff ▸ hx : x ∈ C \ interior C).2 hxint)
  have hxpos := norm_pos_iff.mpr hxne
  have hxle : ‖x‖ ≤ 1 := by
    simpa [Metric.mem_closedBall] using hout (hC.frontier_subset hx)
  have hunit : ‖(-(‖x‖⁻¹)) • x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr hxpos)]
    exact inv_mul_cancel₀ hxpos.ne'
  obtain ⟨θ, _, hθ⟩ := exists_angle_unitVecDeg hunit
  have hxrep : x = (-‖x‖) • unitVecDeg θ := by
    rw [← hθ, smul_smul, neg_mul_neg, mul_inv_cancel₀ hxpos.ne', one_smul]
  refine ⟨θ - w / 2, ?_⟩
  rintro u ⟨t, ⟨ht, ht'⟩, rfl⟩
  have hcos : c < Real.cos (degToRad (θ - t)) := by
    rw [← cos_deg_abs]
    exact cos_deg_strict (abs_nonneg _) (abs_lt.mpr ⟨by linarith, by linarith⟩)
      (by linarith)
  let s := ‖x‖ * c
  have hs : 0 < s := mul_pos hxpos hc
  have hinner : inner ℝ x (unitVecDeg t) < -s := by
    calc
      inner ℝ x (unitVecDeg t) =
          (-‖x‖) * Real.cos (degToRad (θ - t)) := by
            conv_lhs => rw [hxrep]
            simp [inner_smul_left, unitVecDeg_inner]
      _ < -s := by
        dsimp [s]
        nlinarith [mul_lt_mul_of_pos_left hcos hxpos]
  have hid : ‖x‖ ^ 2 = s ^ 2 + ‖x‖ ^ 2 * r ^ 2 := by
    have htrig : r ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    dsimp [s]
    nlinarith [congrArg (fun v : ℝ => ‖x‖ ^ 2 * v) htrig]
  have hsq : ‖x + s • unitVecDeg t‖ ^ 2 < r ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs, unitVecDeg_norm]
    have hle : ‖x‖ ^ 2 * r ^ 2 ≤ r ^ 2 := by
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [norm_nonneg x])
    nlinarith [mul_lt_mul_of_pos_left hinner hs]
  refine ⟨unitVecDeg_norm _, ?_, s, hs, hbi ?_⟩
  · intro he
    have hn := unitVecDeg_norm t
    rw [he, norm_zero] at hn
    norm_num at hn
  · rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg (x + s • unitVecDeg t)]

private lemma tip_forces_arc {C : Set (Euc 2)} (hC : IsConvexBody C)
    {a w : ℝ} (hw : 0 < w) (hw' : w ≤ 90)
    (hx : unitVecDeg (a + w / 2 + 180) ∈ C)
    (hsupport : ∀ k : ℝ, k = a + w + 90 ∨ k = a + 270 →
      ∀ y ∈ C, inner ℝ (unitVecDeg k) y ≤
        inner ℝ (unitVecDeg k) (unitVecDeg (a + w / 2 + 180))) :
    ∀ L : Finset (Euc 2), (∀ u ∈ L, ‖u‖ = 1) →
      IlluminatesSet C L (frontier C) → ∃ u ∈ L, u ∈ openArcDeg a w := by
  let x := unitVecDeg (a + w / 2 + 180)
  have hneg : ∀ u, Illuminates C u x →
      ∀ k : ℝ, k = a + w + 90 ∨ k = a + 270 →
        inner ℝ (unitVecDeg k) u < 0 := by
    intro u hu k hk
    obtain ⟨_, s, hs, hy⟩ := hu
    have h := hsupport k hk _ (interior_subset hy)
    change inner ℝ (unitVecDeg k) (x + s • u) ≤ inner ℝ (unitVecDeg k) x at h
    rw [inner_add_right, inner_smul_right] at h
    have hle : inner ℝ (unitVecDeg k) u ≤ 0 := by
      by_contra! hpos
      linarith [mul_pos hs hpos]
    by_contra! hzero
    have he := le_antisymm hle hzero
    have hopen := isOpen_interior.mem_nhds hy
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hopen
    have hy' : x + s • u + (ε / 2) • unitVecDeg k ∈ interior C := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2), unitVecDeg_norm]
      linarith
    have h' := hsupport k hk _ (interior_subset hy')
    change inner ℝ (unitVecDeg k) (x + s • u + (ε / 2) • unitVecDeg k) ≤
      inner ℝ (unitVecDeg k) x at h'
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      he, real_inner_self_eq_norm_sq, unitVecDeg_norm] at h'
    linarith
  have hfront : x ∈ frontier C := by
    rw [hC.frontier_eq_sdiff]
    refine ⟨hx, ?_⟩
    intro hint
    have hne : unitVecDeg (a + 270) ≠ 0 := by
      intro he
      have hn := unitVecDeg_norm (a + 270)
      rw [he, norm_zero] at hn
      norm_num at hn
    have h := hneg _ (illuminates_of_mem_interior hne hint) _ (Or.inr rfl)
    rw [real_inner_self_eq_norm_sq, unitVecDeg_norm] at h
    norm_num at h
  intro L hunit hL
  obtain ⟨u, hu, hil⟩ := hL x hfront
  have hcap : u ∈ closedArcDeg (a + w / 2 - 360 / 2) 360 := by
    rw [closedArcDeg_eq_inner_cap _ _ (by norm_num) (by norm_num)]
    refine ⟨hunit u hu, ?_⟩
    rw [show (360 : ℝ) / 2 = 180 by norm_num, degToRad_180, Real.cos_pi]
    obtain ⟨θ, _, rfl⟩ := exists_angle_unitVecDeg (hunit u hu)
    rw [unitVecDeg_inner]
    exact Real.neg_one_le_cos _
  obtain ⟨t, ⟨ht, ht'⟩, rfl⟩ := hcap
  have hlo : a < t := by
    by_contra! h
    have hn := hneg _ hil _ (Or.inr rfl)
    rw [show a + 270 = (a - 90) + 360 by ring, unitVecDeg_periodic,
      unitVecDeg_inner] at hn
    exact (not_lt_of_ge (cos_deg_nonneg (by linarith) (by linarith))) hn
  have hhi : t < a + w := by
    by_contra! h
    have hn := hneg _ hil _ (Or.inl rfl)
    rw [unitVecDeg_inner] at hn
    exact (not_lt_of_ge (cos_deg_nonneg (by linarith) (by linarith))) hn
  exact ⟨_, hu, t, ⟨hlo, hhi⟩, rfl⟩

private lemma two_tip_body {a b w : ℝ} (hw : 0 < w) (hw' : w ≤ 90)
    (hab : 180 - w ≤ b - a) (hab' : b - a ≤ 180 + w) :
    ∃ C : Set (Euc 2), IsConvexBody C ∧ HasMinLightAngle C w ∧
      ∀ L : Finset (Euc 2), (∀ u ∈ L, ‖u‖ = 1) →
        IlluminatesSet C L (frontier C) →
        (∃ u ∈ L, u ∈ openArcDeg a w) ∧ (∃ u ∈ L, u ∈ openArcDeg b w) := by
  let β := 90 - w / 2
  let r := Real.cos (degToRad β)
  let A := a + w / 2 + 180
  let B := b + w / 2 + 180
  let S : Set ℝ := {k | inner ℝ (unitVecDeg k) (unitVecDeg A) ≤ r ∧
    inner ℝ (unitVecDeg k) (unitVecDeg B) ≤ r}
  let H : Set (Euc 2) := {x | ∀ k ∈ S, inner ℝ (unitVecDeg k) x ≤ r}
  let C := Metric.closedBall (0 : Euc 2) 1 ∩ H
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hr : r = Real.sin (degToRad (w / 2)) := by
    dsimp [r, β]
    rw [degToRad_sub, degToRad_90, Real.cos_pi_div_two_sub]
  have hrpos : 0 < r := by
    rw [hr]
    apply Real.sin_pos_of_pos_of_lt_pi
    · simpa [deg_zero] using deg_strict (show 0 < w / 2 by linarith)
    · simpa [degToRad_180] using deg_strict (show w / 2 < 180 by linarith)
  have hrle : r ≤ 1 := Real.cos_le_one _
  have hin : Metric.ball (0 : Euc 2) r ⊆ C := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.le.trans hrle
    · intro k _
      calc
        inner ℝ (unitVecDeg k) x ≤ ‖unitVecDeg k‖ * ‖x‖ :=
          (le_abs_self _).trans (by
            rw [← Real.norm_eq_abs]
            exact norm_inner_le_norm _ _)
        _ ≤ r := by rw [unitVecDeg_norm, one_mul]; exact hx.le
  have hclosed : IsClosed H := by
    have he : H = ⋂ k ∈ S, {x : Euc 2 | inner ℝ (unitVecDeg k) x ≤ r} := by
      ext x
      simp [H]
    rw [he]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hconv : Convex ℝ H := by
    intro x hx y hy s t hs ht hst k hk
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc
      _ ≤ s * r + t * r :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k hk) hs)
          (mul_le_mul_of_nonneg_left (hy k hk) ht)
      _ = r := by rw [← add_mul, hst, one_mul]
  have hC : IsConvexBody C := by
    refine ⟨(convex_closedBall _ _).inter hconv,
      (isCompact_closedBall _ _).inter_right hclosed, ?_⟩
    exact ⟨0, interior_maximal hin Metric.isOpen_ball
      (Metric.mem_ball_self hrpos)⟩
  have hA : unitVecDeg A ∈ C := by
    refine ⟨?_, fun _ hk => hk.1⟩
    simp [Metric.mem_closedBall, unitVecDeg_norm]
  have hB : unitVecDeg B ∈ C := by
    refine ⟨?_, fun _ hk => hk.2⟩
    simp [Metric.mem_closedBall, unitVecDeg_norm]
  have hown : ∀ c k : ℝ, k = c + w + 90 ∨ k = c + 270 →
      inner ℝ (unitVecDeg k) (unitVecDeg (c + w / 2 + 180)) = r := by
    intro c k hk
    rw [unitVecDeg_inner]
    rcases hk with rfl | rfl
    · rw [show c + w + 90 - (c + w / 2 + 180) = -β by dsimp [β]; ring,
        cos_deg_neg]
    · rw [show c + 270 - (c + w / 2 + 180) = β by dsimp [β]; ring]
  have ha : ∀ k : ℝ, k = a + w + 90 ∨ k = a + 270 →
      ∀ y ∈ C, inner ℝ (unitVecDeg k) y ≤ inner ℝ (unitVecDeg k) (unitVecDeg A) := by
    intro k hk y hy
    have he : inner ℝ (unitVecDeg k) (unitVecDeg A) = r := hown a k hk
    rw [he]
    apply hy.2 k
    refine ⟨he.le, ?_⟩
    rw [unitVecDeg_inner, show k - B = -(B - k) by ring, cos_deg_neg]
    apply cos_deg_outside hβ
    · rcases hk with rfl | rfl <;> dsimp [β, B] <;> linarith
    · rcases hk with rfl | rfl <;> dsimp [β, B] <;> linarith
  have hb : ∀ k : ℝ, k = b + w + 90 ∨ k = b + 270 →
      ∀ y ∈ C, inner ℝ (unitVecDeg k) y ≤ inner ℝ (unitVecDeg k) (unitVecDeg B) := by
    intro k hk y hy
    have he : inner ℝ (unitVecDeg k) (unitVecDeg B) = r := hown b k hk
    rw [he]
    apply hy.2 k
    refine ⟨?_, he.le⟩
    rw [unitVecDeg_inner]
    apply cos_deg_outside hβ
    · rcases hk with rfl | rfl <;> dsimp [β, A] <;> linarith
    · rcases hk with rfl | rfl <;> dsimp [β, A] <;> linarith
  refine ⟨C, hC, norm_ball_angle hw hw' hC ?_ Set.inter_subset_left, ?_⟩
  · rw [← hr]
    exact hin
  · intro L hu hL
    exact ⟨tip_forces_arc hC hw hw' hA ha L hu hL,
      tip_forces_arc hC hw hw' hB hb L hu hL⟩

private lemma two_upper {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) :
    deltaChromatic 2 φ ≤ φ := by
  let T : Finset ℝ := {φ, 90 + φ, 180 + φ, 270 + φ}
  have hc : T.card = 2 * 2 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_singleton]
      linarith)]
    norm_num
  have ht : ∀ t ∈ T, 0 ≤ t ∧ t + (90 - φ) ≤ 360 := by
    intro t h
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  have htt : ∀ s ∈ T, ∀ t ∈ T, s ≠ t →
      s + (90 - φ) ≤ t ∨ t + (90 - φ) ≤ s := by
    intro s hs t ht' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht'
    rcases hs with rfl | rfl | rfl | rfl <;>
      rcases ht' with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  have h := finite_rotation_obstruction (q := 2) (b := 2) (by decide) (by decide) hc
    (fun t ht' => ⟨(ht t ht').1, by linarith [(ht t ht').2]⟩)
    (φ := φ) (g := 90 - φ) (by linarith) (by linarith)
  suffices deltaChromatic 2 φ ≤ 90 - (90 - φ) by linarith
  apply h
  intro a
  obtain ⟨C, hC, hw, hf⟩ := two_tip_body (a := a) (b := a + 180)
    hφ hφ' (by linarith) (by linarith)
  refine ⟨C, hC, hw, ?_⟩
  intro L hL
  obtain ⟨h₁, h₂⟩ := hf L hL.2.1 hL.2.2
  let P : Finset ℝ := {0, 180}
  have hp : ∀ p ∈ P, 0 ≤ p ∧ p + φ ≤ 360 := by
    intro p h
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> constructor <;> linarith
  have hpp : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + φ ≤ q ∨ q + φ ≤ p := by
    intro p hp' q hq hne
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp' hq
    rcases hp' with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  have hpt : ∀ p ∈ P, ∀ t ∈ T, p + φ ≤ t ∨ t + (90 - φ) ≤ p := by
    intro p hp' t ht'
    simp only [P, T, Finset.mem_insert, Finset.mem_singleton] at hp' ht'
    rcases hp' with rfl | rfl <;> rcases ht' with rfl | rfl | rfl | rfl <;>
      first | left; linarith | right; linarith
  have hhit : ∀ p ∈ P, ∃ u ∈ L, u ∈ openArcDeg (a + p) φ := by
    intro p hp'
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · simpa using h₁
    · exact h₂
  have hn := count_missed hp ht hpp htt hpt hhit
  have hpc : P.card = 2 := by norm_num [P]
  have hLc := hL.1
  rw [hpc, hc] at hn
  omega

private lemma three_upper_aux {w : ℝ} (hw : 45 ≤ w) (hw' : w ≤ 90) :
    deltaChromatic 3 w ≤ 2 * (w - 45) := by
  let τ := w - 45
  let g := 90 - 2 * τ
  let T : Finset ℝ := {45 + τ, 180 + τ, 270 + τ}
  have hτ : 0 ≤ τ := by dsimp [τ]; linarith
  have hτ' : τ ≤ 45 := by dsimp [τ]; linarith
  have hg : 0 ≤ g := by dsimp [g]; linarith
  have hg' : g ≤ 360 := by dsimp [g]; linarith
  have hwe : w = 45 + τ := by dsimp [τ]; ring
  have hc : T.card = 3 * 1 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by
      rw [Finset.mem_singleton]
      linarith)]
    norm_num
  have ht : ∀ t ∈ T, 0 ≤ t ∧ t + g ≤ 360 := by
    intro t h
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl <;> dsimp [g] <;> constructor <;> linarith
  have htt : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s + g ≤ t ∨ t + g ≤ s := by
    intro s hs t ht' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht'
    rcases hs with rfl | rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
      dsimp [g] <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  suffices deltaChromatic 3 w ≤ 90 - g by
    dsimp [g, τ] at this
    linarith
  apply finite_rotation_obstruction (q := 3) (b := 1) (by decide) (by decide) hc
    (fun t ht' => ⟨(ht t ht').1, by linarith [(ht t ht').2]⟩) hg hg'
  intro a
  obtain ⟨C, hC, hangle, hf⟩ := two_tip_body (a := a) (b := a + (180 - w))
    (show 0 < w by linarith) hw' (by linarith) (by linarith)
  refine ⟨C, hC, hangle, ?_⟩
  intro L hL
  obtain ⟨h₁, h₂⟩ := hf L hL.2.1 hL.2.2
  let P : Finset ℝ := {0, 180 - w}
  have hp : ∀ p ∈ P, 0 ≤ p ∧ p + w ≤ 360 := by
    intro p h
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> constructor <;> linarith
  have hpp : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + w ≤ q ∨ q + w ≤ p := by
    intro p hp' q hq hne
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp' hq
    rcases hp' with rfl | rfl <;> rcases hq with rfl | rfl <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  have hpt : ∀ p ∈ P, ∀ t ∈ T, p + w ≤ t ∨ t + g ≤ p := by
    intro p hp' t ht'
    simp only [P, T, Finset.mem_insert, Finset.mem_singleton] at hp' ht'
    rcases hp' with rfl | rfl <;> rcases ht' with rfl | rfl | rfl <;>
      dsimp [g] <;> first | left; linarith | right; linarith
  have hhit : ∀ p ∈ P, ∃ u ∈ L, u ∈ openArcDeg (a + p) w := by
    intro p hp'
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl
    · simpa using h₁
    · exact h₂
  have hn := count_missed hp ht hpp htt hpt hhit
  have hpc : P.card = 2 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; linarith)]
    simp
  have hLc := hL.1
  rw [hpc, hc] at hn
  omega

private lemma delta_mono {q : ℕ} (hq : 2 ≤ q) {p r : ℝ} (hpr : p ≤ r) :
    deltaChromatic q p ≤ deltaChromatic q r := by
  apply le_csInf (chromatic_costs_nonempty hq r)
  rintro _ ⟨m, G, hG, hχ, rfl⟩
  apply (delta_chromatic_le_graph hG hχ p).trans
  unfold deltaBodyAngle
  apply sub_le_sub_left
  apply body_gap_le_of_forall
  · change 0 ≤ sSup (bodyCosts p G)
    by_cases hne : (bodyCosts p G).Nonempty
    · obtain ⟨t, ht⟩ := hne
      have hle := le_csSup (body_costs_bdd_above hG p) ht
      obtain ⟨C, hC, rfl⟩ := ht
      apply le_trans _ hle
      apply le_csInf (list_costs_nonempty (G := G) (fun u => (hC u).1))
      rintro _ ⟨L, _, rfl⟩
      exact max_edge_gap_nonneg hG L
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · intro C hC
    exact le_csSup (body_costs_bdd_above hG p)
      ⟨C, fun u => ⟨(hC u).1, min_angle_mono (hC u).2 hpr⟩, rfl⟩

private lemma three_zero {φ : ℝ} (hφ : φ ≤ 45) : deltaChromatic 3 φ = 0 := by
  have h := three_upper_aux (w := 45) le_rfl (by norm_num)
  have hmono := delta_mono (q := 3) (by decide) hφ
  exact le_antisymm (by linarith) (delta_chromatic_nonneg 3 φ)

private lemma seven_sharp_small {φ : ℝ} (hφ : 0 < φ) (hφ' : φ < 45) :
    ∃ C₁ C₂ : Set (Euc 2), IsConvexBody C₁ ∧ IsConvexBody C₂ ∧
      HasMinLightAngle C₁ φ ∧ HasMinLightAngle C₂ φ ∧
      ∀ L : Finset (Euc 2), L.card ≤ 7 → (∀ u ∈ L, ‖u‖ = 1) →
        IlluminatesSet C₁ L (frontier C₁) → IlluminatesSet C₂ L (frontier C₂) →
        90 - 2 * φ ≤ circularGapDeg L := by
  obtain ⟨C₁, hc₁, ha₁, hf₁⟩ := two_tip_body (a := 0) (b := 180) hφ
    (by linarith) (by linarith) (by linarith)
  obtain ⟨C₂, hc₂, ha₂, hf₂⟩ := two_tip_body (a := φ) (b := 180 + φ) hφ
    (by linarith) (by linarith) (by linarith)
  refine ⟨C₁, C₂, hc₁, hc₂, ha₁, ha₂, ?_⟩
  intro L hcard hunit h₁ h₂
  obtain ⟨h₀, h₁₈₀⟩ := hf₁ L hunit h₁
  obtain ⟨hφ₀, hφ₁₈₀⟩ := hf₂ L hunit h₂
  let P : Finset ℝ := {0, φ, 180, 180 + φ}
  let T : Finset ℝ := {2 * φ, 90 + 2 * φ, 180 + 2 * φ, 270 + 2 * φ}
  let g := 90 - 2 * φ
  have hp : ∀ p ∈ P, 0 ≤ p ∧ p + φ ≤ 360 := by
    intro p h
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> constructor <;> linarith
  have ht : ∀ t ∈ T, 0 ≤ t ∧ t + g ≤ 360 := by
    intro t h
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> dsimp [g] <;> constructor <;> linarith
  have hpp : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → p + φ ≤ q ∨ q + φ ≤ p := by
    intro p hp' q hq hne
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp' hq
    rcases hp' with rfl | rfl | rfl | rfl <;>
      rcases hq with rfl | rfl | rfl | rfl <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  have htt : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → s + g ≤ t ∨ t + g ≤ s := by
    intro s hs t ht' hne
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs ht'
    rcases hs with rfl | rfl | rfl | rfl <;>
      rcases ht' with rfl | rfl | rfl | rfl <;> dsimp [g] <;>
      first | exact False.elim (hne rfl) | left; linarith | right; linarith
  have hpt : ∀ p ∈ P, ∀ t ∈ T, p + φ ≤ t ∨ t + g ≤ p := by
    intro p hp' t ht'
    simp only [P, T, Finset.mem_insert, Finset.mem_singleton] at hp' ht'
    rcases hp' with rfl | rfl | rfl | rfl <;>
      rcases ht' with rfl | rfl | rfl | rfl <;> dsimp [g] <;>
      first | left; linarith | right; linarith
  have hhit : ∀ p ∈ P, ∃ u ∈ L, u ∈ openArcDeg (0 + p) φ := by
    intro p hp'
    rw [zero_add]
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp'
    rcases hp' with rfl | rfl | rfl | rfl
    · exact h₀
    · exact hφ₀
    · exact h₁₈₀
    · exact hφ₁₈₀
  have hpc : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; linarith)]
    norm_num
  have htc : T.card = 4 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      push Not
      exact ⟨by linarith, by linarith⟩)]
    rw [Finset.card_insert_of_notMem (by rw [Finset.mem_singleton]; linarith)]
    norm_num
  have hn := count_missed hp ht hpp htt hpt hhit
  rw [hpc, htc] at hn
  have hne : 0 < (missedTests T 0 g L).card := by omega
  obtain ⟨t, ht'⟩ := Finset.card_pos.mp hne
  exact gap_ge_of_disjoint (g := g) (by dsimp [g]; linarith)
    (by dsimp [g]; linarith) (missed_mem.mp ht').2

private lemma seven_sharp {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) :
    ∃ C₁ C₂ : Set (Euc 2), IsConvexBody C₁ ∧ IsConvexBody C₂ ∧
      HasMinLightAngle C₁ φ ∧ HasMinLightAngle C₂ φ ∧
      ∀ L : Finset (Euc 2), L.card ≤ 7 → (∀ u ∈ L, ‖u‖ = 1) →
        IlluminatesSet C₁ L (frontier C₁) → IlluminatesSet C₂ L (frontier C₂) →
        90 - 2 * φ ≤ circularGapDeg L := by
  by_cases h : φ < 45
  · exact seven_sharp_small hφ h
  obtain ⟨C, hc, ha, _⟩ := two_tip_body (a := 0) (b := 180) hφ hφ'
    (by linarith) (by linarith)
  exact ⟨C, C, hc, hc, ha, ha, fun L _ _ _ _ =>
    le_trans (by linarith : 90 - 2 * φ ≤ 0) (gap_nonneg L)⟩

private def CommonSeven (φ : ℝ) : Prop :=
  ∀ C₁ C₂ : Set (Euc 2), IsConvexBody C₁ → IsConvexBody C₂ →
    HasMinLightAngle C₁ φ → HasMinLightAngle C₂ φ →
    ∃ L : Finset (Euc 2), L.card ≤ 7 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧
      IlluminatesSet C₁ L (frontier C₁) ∧ IlluminatesSet C₂ L (frontier C₂) ∧
      circularGapDeg L ≤ 90 - φ / 40

private lemma regular_seven :
    ∃ L : Finset (Euc 2), L.card ≤ 7 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧
      ∀ a t : ℝ, 360 / 7 < t → ∃ u ∈ L, u ∈ openArcDeg a t := by
  let f : ℕ → Euc 2 := fun i => unitVecDeg ((i : ℝ) * (360 / 7))
  let L := (Finset.range 7).image f
  refine ⟨L, ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact unitVecDeg_norm _
  · intro a t ht
    let k : ℤ := ⌊a / (360 / 7)⌋ + 1
    let i : ℕ := (k % 7).toNat
    have hi : i < 7 := by
      dsimp [i]
      omega
    have he : (k : ℝ) = (i : ℝ) + (↑(k / 7) : ℝ) * 7 := by
      exact_mod_cast (show k = (i : ℤ) + (k / 7) * 7 by
        dsimp [i]
        omega)
    have hk₀ : a / (360 / 7) < (k : ℝ) := by
      simp [k]
    have hk₁ : (k : ℝ) ≤ a / (360 / 7) + 1 := by
      have h := Int.floor_le (a / (360 / 7))
      simpa [k] using add_le_add_left h (1 : ℝ)
    refine ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩,
      (k : ℝ) * (360 / 7), ⟨by linarith, by linarith⟩, ?_⟩
    have he' : (k : ℝ) * (360 / 7) =
        (i : ℝ) * (360 / 7) + (↑(k / 7) : ℝ) * 360 := by
      linarith
    rw [he', periodic_ray]

private lemma common_seven_large {φ : ℝ} (hφ : 360 / 7 < φ) (hφ' : φ ≤ 90) :
    CommonSeven φ := by
  obtain ⟨L, hcard, hu, hhit⟩ := regular_seven
  have hserve : ∀ C : Set (Euc 2), HasMinLightAngle C φ →
      IlluminatesSet C L (frontier C) := by
    intro C hC z hz
    obtain ⟨a, ha⟩ := hC z hz
    obtain ⟨u, hul, hua⟩ := hhit a φ hφ
    exact ⟨u, hul, (ha hua).2⟩
  intro C₁ C₂ _ _ h₁ h₂
  refine ⟨L, hcard, hu, hserve C₁ h₁, hserve C₂ h₂, ?_⟩
  apply gap_le_of_hits
  intro a t ht _
  exact hhit a t (by linarith)

private lemma cos_deg_pos_of_Ioo {x : ℝ} (h1 : -90 < x) (h2 : x < 90) :
    0 < Real.cos (degToRad x) := by
  apply Real.cos_pos_of_mem_Ioo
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
    0 < a ∧ 0 < b ∧ 0 < c ∧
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
  exact ⟨ha, hb, hc, hvec⟩

private lemma openArcDeg_shift (a g : ℝ) (k : ℤ) :
    openArcDeg (a + 360 * (k : ℝ)) g = openArcDeg a g := by
  ext v; constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x - 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := periodic_ray (x - 360 * (k : ℝ)) k
    rw [show x - 360 * (k : ℝ) + (k : ℝ) * 360 = x by ring] at this
    exact this
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    refine ⟨x + 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := periodic_ray x k
    rw [mul_comm (k : ℝ) 360] at this
    exact this.symm

private def IsUnitNormal (C : Set (Euc 2)) (z : Euc 2) (θ : ℝ) : Prop :=
  ∀ y ∈ C, inner ℝ (unitVecDeg θ) y ≤ inner ℝ (unitVecDeg θ) z

private lemma exists_unitNormal_of_outward {C : Set (Euc 2)} {z : Euc 2}
    {N : Euc 2 →ₗ[ℝ] ℝ} (hN : IsOutwardNormal C z N) :
    ∃ (θ : ℝ) (c : ℝ), 0 < c ∧ IsUnitNormal C z θ ∧
      ∀ x : Euc 2, N x = c * inner ℝ (unitVecDeg θ) x := by
  let g : Euc 2 := (InnerProductSpace.toDual ℝ (Euc 2)).symm N.toContinuousLinearMap
  have hg_eq : ∀ x, inner ℝ g x = N x := fun x => by simp [g]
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
        rw [hcoeff]
        abel_nf
        rw [← add_smul, show s₂ / (s₁ + s₂) + s₁ / (s₁ + s₂) = 1 by field_simp [hs.ne']; ring,
          one_smul]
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
    let q : ℤ := ⌈(θ - (α + 270)) / 360⌉
    let θ' : ℝ := θ - 360 * (q : ℝ)
    have hq1 : (θ - (α + 270)) / 360 ≤ (q : ℝ) := Int.le_ceil _
    have hq2 : (q : ℝ) - 1 < (θ - (α + 270)) / 360 := by
      have := Int.ceil_lt_add_one ((θ - (α + 270)) / 360); linarith
    have hθ'1 : α - 90 < θ' := by dsimp [θ', q]; linarith
    have hθ'2 : θ' ≤ α + 270 := by dsimp [θ', q]; linarith
    have hvec : unitVecDeg θ' = unitVecDeg θ := by
      have := periodic_ray θ' q
      rw [show θ' + (q : ℝ) * 360 = θ by dsimp [θ']; ring] at this
      exact this.symm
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
      apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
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
    obtain ⟨ha_pos, hb_pos, hc_pos, hcomb⟩ := unitVecDeg_between_comb h1' h2' (by linarith)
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

private lemma unitNormal_not_mem_open_normal_arc {C : Set (Euc 2)} {z₁ z₂ : Euc 2}
    (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (hne : z₁ ≠ z₂)
    {a₁ b₁ θ₂ : ℝ} (hab₁ : a₁ < b₁) (hspan₁ : b₁ < a₁ + 180)
    (ha₁ : IsUnitNormal C z₁ a₁) (hb₁ : IsUnitNormal C z₁ b₁)
    (hθ₂ : IsUnitNormal C z₂ θ₂) :
    unitVecDeg θ₂ ∉ openArcDeg a₁ (b₁ - a₁) := by
  rintro ⟨θ₁, ⟨h11, h12⟩, heq⟩
  rw [add_sub_cancel] at h12
  obtain ⟨la, lb, lc, hcomb₁⟩ := unitVecDeg_between_comb h11 h12 hspan₁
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
  have hin0 : inner ℝ (unitVecDeg θ₁) (z₂ - z₁) = 0 := by
    rw [inner_sub_right]
    have h1 := hθ₁_n z₂ hz₂
    have h2 := hθ₂ z₁ hz₁
    rw [heq] at h2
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

private lemma open_normal_arcs_disjoint {C : Set (Euc 2)} {z₁ z₂ : Euc 2}
    (hz₁ : z₁ ∈ C) (hz₂ : z₂ ∈ C) (hne : z₁ ≠ z₂)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hspan₁ : b₁ < a₁ + 180)
    (hab₂ : a₂ < b₂) (hspan₂ : b₂ < a₂ + 180)
    (ha₁ : IsUnitNormal C z₁ a₁) (hb₁ : IsUnitNormal C z₁ b₁)
    (ha₂ : IsUnitNormal C z₂ a₂) (hb₂ : IsUnitNormal C z₂ b₂) :
    Disjoint (openArcDeg a₁ (b₁ - a₁)) (openArcDeg a₂ (b₂ - a₂)) := by
  rw [Set.disjoint_left]
  rintro v hv1 ⟨θ₂, ⟨h21, h22⟩, rfl⟩
  rw [add_sub_cancel] at h22
  obtain ⟨la2, lb2, lc2, hcomb₂⟩ := unitVecDeg_between_comb h21 h22 hspan₂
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
  exact unitNormal_not_mem_open_normal_arc hz₁ hz₂ hne hab₁ hspan₁ ha₁ hb₁ hθ₂_n hv1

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
        ∑ i ∈ Finset.univ.filter (fun j : Fin k => j.val ≤ m), l i ≤
          a ⟨m, hm⟩ - a ⟨0, by omega⟩ + l ⟨m, hm⟩ := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hfilt : Finset.univ.filter (fun j : Fin k => j.val ≤ 0) = {⟨0, hm⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro h; ext; exact Nat.eq_zero_of_le_zero h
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

private lemma sum_le_of_disjoint_openArcs {ι : Type*} (F : Finset ι)
    (a l : ι → ℝ) (hl : ∀ x ∈ F, 0 < l x ∧ l x < 360)
    (hdisj : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → Disjoint (openArcDeg (a x) (l x)) (openArcDeg (a y) (l y))) :
    (∑ x ∈ F, l x) ≤ 360 := by
  by_cases hF : F.card = 0
  · rw [Finset.card_eq_zero.mp hF, Finset.sum_empty]; norm_num
  obtain ⟨e, a', ha', hmono, _⟩ := sort_disjoint_openArcs F a l hl hdisj
  have hord := disjoint_openArcDeg_ordered (Nat.pos_of_ne_zero hF) a' (fun i => l (e i).1)
    (fun i => (hl _ (e i).2).1) (fun i => (hl _ (e i).2).2)
    (fun i => (ha' i).1) (fun i => (ha' i).2.1) hmono
    (fun i j hij => by
      rw [(ha' i).2.2, (ha' j).2.2]
      exact hdisj _ (e i).2 _ (e j).2 (fun h => hij (e.injective (Subtype.ext h))))
  have heq : (∑ x ∈ F, l x) = ∑ i : Fin F.card, l (e i).1 := by
    rw [← Finset.sum_attach F l]
    exact (Fintype.sum_equiv e (fun i => l (e i).1) (fun x => l x.1) (fun _ => rfl)).symm
  rw [heq]
  exact hord.2.2

private lemma exists_uncovered_in_Ioo {ι : Type*} (S : Finset ι) (u v : ι → ℝ) :
    ∀ a b : ℝ, a < b → (∀ j ∈ S, u j ≤ v j) → (∑ j ∈ S, (v j - u j)) < b - a →
      ∃ x ∈ Set.Ioo a b, ∀ j ∈ S, ¬ (u j ≤ x ∧ x ≤ v j) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    intro a b hab huv hsum
    let F := S.filter (fun j => a < v j)
    by_cases hF : F.Nonempty
    · by_cases hcov : ∃ j ∈ F, u j ≤ a
      · obtain ⟨j, hjF, hjle⟩ := hcov
        have hjS : j ∈ S := (Finset.mem_filter.mp hjF).1
        have hjlt : a < v j := (Finset.mem_filter.mp hjF).2
        have hsum' : (∑ k ∈ S.erase j, (v k - u k)) < b - v j := by
          have hs := Finset.add_sum_erase S (fun k => v k - u k) hjS
          linarith
        have hnonneg : 0 ≤ ∑ k ∈ S.erase j, (v k - u k) :=
          Finset.sum_nonneg fun k hk => sub_nonneg.mpr (huv k (Finset.mem_of_mem_erase hk))
        have hcard : (S.erase j).card < n := by
          rw [← hn]; exact Finset.card_erase_lt_of_mem hjS
        obtain ⟨x, ⟨hx1, hx2⟩, hxav⟩ :=
          ih (S.erase j).card hcard (S.erase j) rfl (v j) b (by linarith)
            (fun k hk => huv k (Finset.mem_of_mem_erase hk)) hsum'
        refine ⟨x, ⟨lt_trans hjlt hx1, hx2⟩, ?_⟩
        intro k hk
        by_cases hkj : k = j
        · subst hkj; intro h; linarith
        · exact hxav k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
      · push Not at hcov
        let m := F.inf' hF u
        have hm : a < m := (Finset.lt_inf'_iff hF).mpr hcov
        let x := (a + min m b) / 2
        have hx1 : a < x := by
          have : a < min m b := lt_min hm hab
          dsimp [x]; linarith
        have hx2 : x < min m b := by
          have : a < min m b := lt_min hm hab
          dsimp [x]; linarith
        refine ⟨x, ⟨hx1, hx2.trans_le (min_le_right _ _)⟩, ?_⟩
        intro k hk
        by_cases hkF : k ∈ F
        · have hle : m ≤ u k := Finset.inf'_le u hkF
          have : x < u k := hx2.trans_le ((min_le_left _ _).trans hle)
          intro h; linarith
        · have : v k ≤ a := by
            by_contra! hlt
            exact hkF (Finset.mem_filter.mpr ⟨hk, hlt⟩)
          intro h; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      intro k hk h
      have hvk : v k ≤ a := by
        by_contra! hlt
        have : k ∈ F := Finset.mem_filter.mpr ⟨hk, hlt⟩
        rw [hF] at this; exact Finset.notMem_empty k this
      linarith

private lemma exists_avoiding_mod90 {k : ℕ} (c l : Fin k → ℝ)
    (hsum : (∑ i : Fin k, max 0 (l i)) < 90) :
    ∃ a : ℝ, ∀ (i : Fin k) (m : ℤ), ¬ (c i ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ c i + l i) := by
  let S : Finset (Fin k × Bool) := Finset.univ
  let c' : Fin k → ℝ := fun i => c i - 90 * ((⌊c i / 90⌋ : ℤ) : ℝ)
  have hc'0 : ∀ i, 0 ≤ c' i := fun i => by
    have := Int.floor_le (c i / 90); dsimp [c']; linarith
  have hc'90 : ∀ i, c' i < 90 := fun i => by
    have := Int.lt_floor_add_one (c i / 90); dsimp [c']; linarith
  let u : Fin k × Bool → ℝ := fun p =>
    if p.2 then c' p.1 else 0
  let v : Fin k × Bool → ℝ := fun p =>
    if p.2 then min 90 (c' p.1 + max 0 (l p.1))
    else max 0 (c' p.1 + max 0 (l p.1) - 90)
  have huv : ∀ p ∈ S, u p ≤ v p := by
    intro ⟨i, b⟩ _
    cases b <;> dsimp [u, v]
    · exact le_max_left _ _
    · exact le_min (hc'90 i).le (by linarith [le_max_left (0 : ℝ) (l i)])
  have hlen : ∀ i : Fin k, (v (i, true) - u (i, true)) + (v (i, false) - u (i, false)) = max 0 (l i) := by
    intro i
    simp only [u, v, Bool.false_eq_true, ↓reduceIte]
    generalize hM : max 0 (l i) = M
    by_cases h : c' i + M ≤ 90
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring
    · push Not at h
      rw [min_eq_left h.le, max_eq_right (by linarith)]
      ring
  have hsum' : (∑ p ∈ S, (v p - u p)) < 90 - 0 := by
    have he : (∑ p ∈ S, (v p - u p)) = ∑ i : Fin k, ((v (i, true) - u (i, true)) + (v (i, false) - u (i, false))) := by
      dsimp [S]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Fintype.sum_bool]
    rw [he]
    simp_rw [hlen]
    linarith
  obtain ⟨a, ⟨ha0, ha90⟩, hav⟩ := exists_uncovered_in_Ioo S u v 0 90 (by norm_num) huv hsum'
  refine ⟨a, ?_⟩
  intro i m ⟨hm1, hm2⟩
  have hli : 0 ≤ l i := by linarith
  have hmaxl : max 0 (l i) = l i := max_eq_right hli
  have hl90 : l i < 90 := by
    have hle : max 0 (l i) ≤ ∑ j : Fin k, max 0 (l j) :=
      Finset.single_le_sum (fun j _ => le_max_left (0 : ℝ) (l j)) (Finset.mem_univ i)
    linarith
  let q : ℤ := m - ⌊c i / 90⌋
  have hq : c' i ≤ a + 90 * (q : ℝ) ∧ a + 90 * (q : ℝ) ≤ c' i + l i := by
    dsimp [c', q]; push_cast; constructor <;> linarith
  have hq0 : 0 ≤ q := by
    have : (-1 : ℝ) < (q : ℝ) := by linarith [hc'0 i]
    have : (-1 : ℤ) < q := by exact_mod_cast this
    omega
  have hq1 : q ≤ 1 := by
    have : (q : ℝ) < 2 := by linarith [hc'90 i]
    have : q < (2 : ℤ) := by exact_mod_cast this
    omega
  rcases (show q = 0 ∨ q = 1 by omega) with hq0' | hq1'
  · rw [hq0'] at hq; push_cast at hq
    apply hav (i, true) (Finset.mem_univ _)
    dsimp [u, v]; rw [hmaxl]
    exact ⟨by linarith, le_min ha90.le (by linarith)⟩
  · rw [hq1'] at hq; push_cast at hq
    apply hav (i, false) (Finset.mem_univ _)
    dsimp [u, v]; rw [hmaxl]
    exact ⟨ha0.le, le_max_of_le_right (by linarith)⟩

private lemma greedy_stab_Ioo {ι : Type*} :
    ∀ (m : ℕ) (F : Finset ι) (a b : ι → ℝ),
      (∀ i ∈ F, a i < b i) →
      (∀ G : Finset ι, G ⊆ F →
        (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) → G.card ≤ m) →
      ∃ P : Finset ℝ, P.card ≤ m ∧ ∀ i ∈ F, ∃ p ∈ P, p ∈ Set.Ioo (a i) (b i) := by
  intro m
  induction m with
  | zero =>
    intro F a b _ hno
    have hF : F = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := hno {i} (Finset.singleton_subset_iff.mpr hi) (by
        intro x hx y hy hxy
        rw [Finset.mem_singleton] at hx hy; exact (hxy (hx.trans hy.symm)).elim)
      simp at this
    exact ⟨∅, le_rfl, fun i hi => by rw [hF] at hi; exact (Finset.notMem_empty i hi).elim⟩
  | succ m ih =>
    intro F a b hab hno
    by_cases hne : F.Nonempty
    · obtain ⟨i₀, hi₀, hmin⟩ := F.exists_min_image b hne
      let H := F.filter (fun j => a j < b i₀)
      have hi₀H : i₀ ∈ H := Finset.mem_filter.mpr ⟨hi₀, hab i₀ hi₀⟩
      have hHne : H.Nonempty := ⟨i₀, hi₀H⟩
      let amax := H.sup' hHne a
      have hamax_lt : amax < b i₀ := (Finset.sup'_lt_iff hHne).mpr fun j hj =>
        (Finset.mem_filter.mp hj).2
      let p := (amax + b i₀) / 2
      have hp_hit : ∀ j ∈ H, p ∈ Set.Ioo (a j) (b j) := by
        intro j hj
        have hjF : j ∈ F := (Finset.mem_filter.mp hj).1
        have hle1 : a j ≤ amax := Finset.le_sup' a hj
        have hle2 : b i₀ ≤ b j := hmin j hjF
        exact ⟨by dsimp [p]; linarith, by dsimp [p]; linarith⟩
      let F' := F.filter (fun j => ¬ (a j < b i₀))
      have hF'sub : F' ⊆ F := Finset.filter_subset _ _
      have hno' : ∀ G : Finset ι, G ⊆ F' →
          (∀ i ∈ G, ∀ j ∈ G, i ≠ j → b i ≤ a j ∨ b j ≤ a i) → G.card ≤ m := by
        intro G hG hdisj
        have hi₀_not : i₀ ∉ G := by
          intro h
          have := (Finset.mem_filter.mp (hG h)).2
          exact this (hab i₀ hi₀)
        have hcard := hno (insert i₀ G)
          (Finset.insert_subset hi₀ (hG.trans hF'sub)) (by
            intro x hx y hy hxy
            rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact (hxy rfl).elim
            · left; have := (Finset.mem_filter.mp (hG hy')).2; linarith
            · right; have := (Finset.mem_filter.mp (hG hx')).2; linarith
            · exact hdisj x hx' y hy' hxy)
        rw [Finset.card_insert_of_notMem hi₀_not] at hcard
        omega
      obtain ⟨P', hP'c, hP'hit⟩ := ih F' a b (fun i hi => hab i (hF'sub hi)) hno'
      refine ⟨insert p P', (Finset.card_insert_le p P').trans (by omega), ?_⟩
      intro i hi
      by_cases hlt : a i < b i₀
      · exact ⟨p, Finset.mem_insert_self p P', hp_hit i (Finset.mem_filter.mpr ⟨hi, hlt⟩)⟩
      · obtain ⟨q, hqP, hqi⟩ := hP'hit i (Finset.mem_filter.mpr ⟨hi, hlt⟩)
        exact ⟨q, Finset.mem_insert_of_mem hqP, hqi⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨∅, Nat.zero_le _, fun i hi => by rw [hne] at hi; exact (Finset.notMem_empty i hi).elim⟩

private lemma body_short_arcs {C : Set (Euc 2)} (hC : IsConvexBody C)
    {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) (hmin : HasMinLightAngle C φ) :
    ∃ (k : ℕ) (c d : Fin k → ℝ), k ≤ 3 ∧
      (∀ i, φ ≤ d i ∧ d i < 90) ∧
      (k = 3 → 180 ≤ (∑ i : Fin k, d i) ∧ ∀ i j : Fin k, i ≠ j → 90 < d i + d j) ∧
      ∀ L : Finset (Euc 2),
        (∀ a : ℝ, ∃ u ∈ L, u ∈ openArcDeg a 90) →
        (∀ i : Fin k, ∃ u ∈ L, u ∈ openArcDeg (c i) (d i)) →
        IlluminatesSet C L (frontier C) := by
  have harc : ∀ z : ↥(frontier C), ∃ ab : ℝ × ℝ,
      ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ 180 - φ ∧
      IsUnitNormal C z.1 ab.1 ∧ IsUnitNormal C z.1 ab.2 ∧
      openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1} := by
    intro z
    obtain ⟨a, b, hab, hlen, ha, hb, _, hill⟩ :=
      exists_normal_arc_of_minLightAngle hC hφ hφ' hmin z.2
    exact ⟨(a, b), hab, hlen, ha, hb, hill⟩
  choose ab hab_le hab_len hab_a hab_b hab_ill using harc
  let aZ : ↥(frontier C) → ℝ := fun z => (ab z).1
  let bZ : ↥(frontier C) → ℝ := fun z => (ab z).2
  let lZ : ↥(frontier C) → ℝ := fun z => bZ z - aZ z
  let shortSet : Set ↥(frontier C) := {z | 90 < lZ z}
  have hdisj_short : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ shortSet →
      (∑ z ∈ F, lZ z) ≤ 360 := by
    intro F hF
    exact sum_le_of_disjoint_openArcs F aZ lZ
      (fun z hz => ⟨by have := hF hz; dsimp [shortSet] at this; linarith,
        by have := hab_len z; dsimp [lZ, aZ, bZ]; linarith⟩)
      (fun z₁ hz₁ z₂ hz₂ hne => by
        have h1 : 90 < lZ z₁ := hF hz₁
        have h2 : 90 < lZ z₂ := hF hz₂
        exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
          (fun h => hne (Subtype.ext h))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len z₁; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len z₂; dsimp [aZ, bZ]; linarith)
          (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
  have hcard_le3 : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ shortSet → F.card ≤ 3 := by
    intro F hF
    have hsum := hdisj_short F hF
    by_contra! hgt
    have hlt : (F.card : ℝ) * 90 < ∑ z ∈ F, lZ z := by
      have hconst : (F.card : ℝ) * 90 = ∑ _z ∈ F, (90 : ℝ) := by simp
      rw [hconst]
      apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
      intro z hz; exact hF hz
    have h4 : (4 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hgt
    linarith
  have hfin : shortSet.Finite := by
    by_contra hinf
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf 4
    have := hcard_le3 F hFsub
    omega
  let S : Finset ↥(frontier C) := hfin.toFinset
  have hSmem : ∀ z, z ∈ S ↔ 90 < lZ z := fun z => hfin.mem_toFinset
  have hScard : S.card ≤ 3 := hcard_le3 S (fun z hz => (hSmem z).mp hz)
  have hSsum : (∑ z ∈ S, lZ z) ≤ 360 := hdisj_short S (fun z hz => (hSmem z).mp hz)
  let e : Fin S.card ≃ ↥S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let c : Fin S.card → ℝ := fun i => bZ (e i).1 + 90
  let d : Fin S.card → ℝ := fun i => 180 - lZ (e i).1
  refine ⟨S.card, c, d, hScard, ?_, ?_, ?_⟩
  · intro i
    have h1 : 90 < lZ (e i).1 := (hSmem _).mp (e i).2
    have h2 : lZ (e i).1 ≤ 180 - φ := hab_len _
    exact ⟨by dsimp [d]; linarith, by dsimp [d]; linarith⟩
  · intro hk3
    have hlsum : (∑ i : Fin S.card, lZ (e i).1) ≤ 360 := by
      have heq : (∑ i : Fin S.card, lZ (e i).1) = ∑ z ∈ S, lZ z := by
        rw [← Finset.sum_attach S lZ]
        exact Fintype.sum_equiv e (fun i => lZ (e i).1) (fun z => lZ z.1) (fun _ => rfl)
      rw [heq]; exact hSsum
    have hdsum : (∑ i : Fin S.card, d i) = (S.card : ℝ) * 180 - ∑ i : Fin S.card, lZ (e i).1 := by
      simp [d, Finset.sum_sub_distrib]
    have hcard3 : (S.card : ℝ) = 3 := by exact_mod_cast hk3
    refine ⟨?_, ?_⟩
    · rw [hdsum, hcard3]; linarith
    · intro i j hij
      have hthird : ∃ r : Fin S.card, r ≠ i ∧ r ≠ j := by
        have hlt : ({i, j} : Finset (Fin S.card)).card < (Finset.univ : Finset (Fin S.card)).card := by
          have h1 := Finset.card_insert_le i ({j} : Finset (Fin S.card))
          simp [hk3] at h1 ⊢; omega
        obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        exact ⟨r, hr.1, hr.2⟩
      obtain ⟨r, hri, hrj⟩ := hthird
      have hsub : ({i, j, r} : Finset (Fin S.card)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x : Fin S.card => lZ (e x).1) hsub
        (fun x _ _ => by have := (hSmem (e x).1).mp (e x).2; linarith)
      rw [Finset.sum_insert (by simp [hij, hri.symm]),
        Finset.sum_insert (by simp [hrj.symm]), Finset.sum_singleton] at hle
      have hr90 : 90 < lZ (e r).1 := (hSmem _).mp (e r).2
      dsimp [d]; linarith
  · intro L h90 hshort x hx
    let z : ↥(frontier C) := ⟨x, hx⟩
    by_cases hz : z ∈ S
    · let i := e.symm ⟨z, hz⟩
      have hei : (e i).1 = z := by simp [i]
      obtain ⟨u, huL, hua⟩ := hshort i
      dsimp [c, d] at hua
      rw [hei] at hua
      exact ⟨u, huL, (hab_ill z hua).2⟩
    · have hle : lZ z ≤ 90 := by
        have := mt (hSmem z).mpr hz; push Not at this; exact this
      obtain ⟨u, huL, hua⟩ := h90 (bZ z + 90)
      exact ⟨u, huL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hle; linarith) hua)).2⟩

private lemma pick_avoiding_mod90 {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 360 / 7)
    (c : ℝ) (S : Finset ℝ) (hScard : S.card ≤ 3) :
    ∃ x ∈ Set.Ioo c (c + φ), ∀ y ∈ S, ∀ m : ℤ, φ / 10 < |x - y - 90 * (m : ℝ)| := by
  let pts : Fin 4 → ℝ := fun r => c + (3 / 25 + (r.val : ℝ) / 4) * φ
  have hpts_mem : ∀ r : Fin 4, pts r ∈ Set.Ioo c (c + φ) := by
    intro r; fin_cases r <;> dsimp [pts] <;> constructor <;> linarith
  by_contra! hbad
  have hex : ∀ r : Fin 4, ∃ y : ↥S, ∃ m : ℤ, |pts r - y.1 - 90 * (m : ℝ)| ≤ φ / 10 := by
    intro r
    obtain ⟨y, hyS, m, hm⟩ := hbad (pts r) (hpts_mem r)
    exact ⟨⟨y, hyS⟩, m, hm⟩
  choose f m hm using hex
  have hcard : Fintype.card ↥S < Fintype.card (Fin 4) := by
    simp; omega
  obtain ⟨r₁, r₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hdiff_le : |(pts r₁ - pts r₂) - 90 * ((m r₁ - m r₂ : ℤ) : ℝ)| ≤ φ / 5 := by
    have heq : (pts r₁ - pts r₂) - 90 * ((m r₁ - m r₂ : ℤ) : ℝ) =
        (pts r₁ - (f r₁).1 - 90 * (m r₁ : ℝ)) - (pts r₂ - (f r₂).1 - 90 * (m r₂ : ℝ)) := by
      rw [hfeq]; push_cast; ring
    rw [heq]
    have htri := abs_sub (pts r₁ - (f r₁).1 - 90 * (m r₁ : ℝ)) (pts r₂ - (f r₂).1 - 90 * (m r₂ : ℝ))
    linarith [hm r₁, hm r₂]
  have hpts_diff : |pts r₁ - pts r₂| = |((r₁.val : ℤ) - (r₂.val : ℤ) : ℝ)| / 4 * φ := by
    have heq : pts r₁ - pts r₂ = ((r₁.val : ℤ) - (r₂.val : ℤ) : ℝ) / 4 * φ := by
      dsimp [pts]; push_cast; ring
    rw [heq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hφ]
  have hr_abs_lo : (1 : ℝ) ≤ |((r₁.val : ℤ) - (r₂.val : ℤ) : ℝ)| := by
    have hne' : (r₁.val : ℤ) - (r₂.val : ℤ) ≠ 0 := by
      intro h; apply hne; ext; omega
    have h1 : (1 : ℤ) ≤ |(r₁.val : ℤ) - (r₂.val : ℤ)| := Int.one_le_abs hne'
    exact_mod_cast h1
  have hr_abs_hi : |((r₁.val : ℤ) - (r₂.val : ℤ) : ℝ)| ≤ 3 := by
    have h1 : |(r₁.val : ℤ) - (r₂.val : ℤ)| ≤ 3 := by
      have := r₁.isLt; have := r₂.isLt; exact abs_le.mpr ⟨by omega, by omega⟩
    exact_mod_cast h1
  have hpts_lo : φ / 4 ≤ |pts r₁ - pts r₂| := by rw [hpts_diff]; nlinarith
  have hpts_hi : |pts r₁ - pts r₂| ≤ 3 * φ / 4 := by rw [hpts_diff]; nlinarith
  by_cases hmeq : m r₁ = m r₂
  · rw [hmeq, sub_self] at hdiff_le; push_cast at hdiff_le; rw [mul_zero, sub_zero] at hdiff_le
    linarith
  · have hm_abs : (1 : ℝ) ≤ |((m r₁ - m r₂ : ℤ) : ℝ)| := by
      have hne0 : m r₁ - m r₂ ≠ 0 := sub_ne_zero.mpr hmeq
      have h1 : (1 : ℤ) ≤ |m r₁ - m r₂| := Int.one_le_abs hne0
      exact_mod_cast h1
    have h90 : 90 ≤ |90 * ((m r₁ - m r₂ : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 90)]; linarith
    have htri : |90 * ((m r₁ - m r₂ : ℤ) : ℝ)| ≤
        |pts r₁ - pts r₂| + |(pts r₁ - pts r₂) - 90 * ((m r₁ - m r₂ : ℤ) : ℝ)| := by
      have := abs_sub_le (90 * ((m r₁ - m r₂ : ℤ) : ℝ)) (pts r₁ - pts r₂) 0
      simp only [sub_zero] at this
      rw [abs_sub_comm (90 * ((m r₁ - m r₂ : ℤ) : ℝ)) (pts r₁ - pts r₂)] at this
      linarith
    linarith

set_option maxHeartbeats 1200000 in
private lemma common_seven_small_case1 {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 360 / 7)
    (c d : Fin 4 → ℝ) (hd : ∀ i, φ ≤ d i) :
    ∃ L : Finset (Euc 2), L.card ≤ 7 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧
      (∀ i : Fin 4, ∃ u ∈ L, u ∈ openArcDeg (c i) (d i)) ∧
      circularGapDeg L ≤ 90 - φ / 40 := by
  obtain ⟨θ₀, hθ₀, _⟩ := pick_avoiding_mod90 hφ hφ' (c 0) ∅ (by simp)
  obtain ⟨θ₁, hθ₁, hav₁⟩ := pick_avoiding_mod90 hφ hφ' (c 1) {θ₀} (by simp)
  obtain ⟨θ₂, hθ₂, hav₂⟩ := pick_avoiding_mod90 hφ hφ' (c 2) {θ₀, θ₁}
    ((Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨θ₃, hθ₃, hav₃⟩ := pick_avoiding_mod90 hφ hφ' (c 3) {θ₀, θ₁, θ₂}
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1))
  let θ : Fin 4 → ℝ := ![θ₀, θ₁, θ₂, θ₃]
  have hθ_in : ∀ i : Fin 4, θ i ∈ Set.Ioo (c i) (c i + d i) := by
    intro i; fin_cases i
    · change θ₀ ∈ Set.Ioo (c 0) (c 0 + d 0); exact ⟨hθ₀.1, by linarith [hθ₀.2, hd 0]⟩
    · change θ₁ ∈ Set.Ioo (c 1) (c 1 + d 1); exact ⟨hθ₁.1, by linarith [hθ₁.2, hd 1]⟩
    · change θ₂ ∈ Set.Ioo (c 2) (c 2 + d 2); exact ⟨hθ₂.1, by linarith [hθ₂.2, hd 2]⟩
    · change θ₃ ∈ Set.Ioo (c 3) (c 3 + d 3); exact ⟨hθ₃.1, by linarith [hθ₃.2, hd 3]⟩
  have hθ_sep : ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, φ / 10 < |θ i - θ j - 90 * (m : ℝ)| := by
    intro i j hij m
    have hsym : ∀ a b : ℝ, (∀ m : ℤ, φ / 10 < |a - b - 90 * (m : ℝ)|) →
        ∀ m : ℤ, φ / 10 < |b - a - 90 * (m : ℝ)| := by
      intro a b h k
      have := h (-k)
      rw [show b - a - 90 * (k : ℝ) = -(a - b - 90 * ((-k : ℤ) : ℝ)) by push_cast; ring, abs_neg]
      exact this
    fin_cases i <;> fin_cases j <;> dsimp [θ]
    · exact (hij rfl).elim
    · exact hsym θ₁ θ₀ (hav₁ θ₀ (by simp)) m
    · exact hsym θ₂ θ₀ (hav₂ θ₀ (by simp)) m
    · exact hsym θ₃ θ₀ (hav₃ θ₀ (by simp)) m
    · exact hav₁ θ₀ (by simp) m
    · exact (hij rfl).elim
    · exact hsym θ₂ θ₁ (hav₂ θ₁ (by simp)) m
    · exact hsym θ₃ θ₁ (hav₃ θ₁ (by simp)) m
    · exact hav₂ θ₀ (by simp) m
    · exact hav₂ θ₁ (by simp) m
    · exact (hij rfl).elim
    · exact hsym θ₃ θ₂ (hav₃ θ₂ (by simp)) m
    · exact hav₃ θ₀ (by simp) m
    · exact hav₃ θ₁ (by simp) m
    · exact hav₃ θ₂ (by simp) m
    · exact (hij rfl).elim
  let red : Fin 4 → ℝ := fun i => θ i - 360 * ((⌊θ i / 360⌋ : ℤ) : ℝ)
  have hred0 : ∀ i, 0 ≤ red i := fun i => by
    have := Int.floor_le (θ i / 360); dsimp [red]; linarith
  have hred360 : ∀ i, red i < 360 := fun i => by
    have := Int.lt_floor_add_one (θ i / 360); dsimp [red]; linarith
  have hred_ray : ∀ i, unitVecDeg (red i) = unitVecDeg (θ i) := fun i => by
    have := periodic_ray (red i) ⌊θ i / 360⌋
    rw [show red i + (⌊θ i / 360⌋ : ℝ) * 360 = θ i by dsimp [red]; ring] at this
    exact this.symm
  have hred_sep : ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, φ / 10 < |red i - red j - 90 * (m : ℝ)| := by
    intro i j hij m
    have := hθ_sep i j hij (m + 4 * (⌊θ i / 360⌋ - ⌊θ j / 360⌋))
    convert this using 2; dsimp [red]; push_cast; ring
  have hred_inj : Function.Injective red := by
    intro i j heq
    by_contra hne
    have := hred_sep i j hne 0
    rw [heq, sub_self] at this; push_cast at this; simp at this; linarith
  let img := (Finset.univ : Finset (Fin 4)).image red
  have hcard : img.card = 4 := by
    rw [Finset.card_image_of_injective _ hred_inj]; simp
  let emb : Fin 4 ↪o ℝ := img.orderEmbOfFin hcard
  have hex : ∀ i : Fin 4, ∃ j : Fin 4, red j = emb i := by
    intro i
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (img.orderEmbOfFin_mem hcard i)
    exact ⟨j, hj⟩
  choose perm hperm using hex
  have hperm_inj : Function.Injective perm := fun i j h =>
    emb.injective (by rw [← hperm i, ← hperm j, h])
  have hperm_surj : Function.Surjective perm :=
    (Fintype.bijective_iff_injective_and_card perm).mpr ⟨hperm_inj, rfl⟩ |>.2
  let ψ : Fin 4 → ℝ := fun i => emb i
  have hψ_lt : ∀ i j : Fin 4, i < j → ψ i < ψ j := fun i j h => emb.strictMono h
  have hψ0 : 0 ≤ ψ 0 := by dsimp [ψ]; rw [← hperm 0]; exact hred0 _
  have hψ3 : ψ 3 < 360 := by dsimp [ψ]; rw [← hperm 3]; exact hred360 _
  have hψ_sep : ∀ i j : Fin 4, i ≠ j → ∀ m : ℤ, φ / 10 < |ψ i - ψ j - 90 * (m : ℝ)| := by
    intro i j hij m
    dsimp [ψ]; rw [← hperm i, ← hperm j]
    exact hred_sep _ _ (fun h => hij (hperm_inj h)) m
  let nxt : Fin 4 → ℝ := fun i =>
    if h : i.val + 1 < 4 then ψ ⟨i.val + 1, h⟩ else ψ 0 + 360
  let g : Fin 4 → ℝ := fun i => nxt i - ψ i
  have hg_pos : ∀ i : Fin 4, 0 < g i := by
    intro i; fin_cases i
    · exact sub_pos.mpr (hψ_lt 0 1 (by decide))
    · exact sub_pos.mpr (hψ_lt 1 2 (by decide))
    · exact sub_pos.mpr (hψ_lt 2 3 (by decide))
    · dsimp [g, nxt]; linarith [hψ0, hψ3]
  have hg_lt360 : ∀ i : Fin 4, g i < 360 := by
    intro i; fin_cases i
    · dsimp [g, nxt]; linarith [hψ0, hψ_lt 1 3 (by decide), hψ3]
    · dsimp [g, nxt]; linarith [hψ0, hψ_lt 0 1 (by decide), hψ_lt 2 3 (by decide), hψ3]
    · dsimp [g, nxt]; linarith [hψ0, hψ_lt 0 2 (by decide), hψ3]
    · dsimp [g, nxt]; linarith [hψ_lt 0 3 (by decide)]
  have hg_sum : (∑ i : Fin 4, g i) = 360 := by
    rw [Fin.sum_univ_four]; dsimp [g, nxt]; ring
  have hg_sep : ∀ i : Fin 4, ∀ m : ℤ, φ / 10 < |g i - 90 * (m : ℝ)| := by
    intro i m; fin_cases i
    · exact hψ_sep 1 0 (by decide) m
    · exact hψ_sep 2 1 (by decide) m
    · exact hψ_sep 3 2 (by decide) m
    · have := hψ_sep 0 3 (by decide) (m - 4)
      convert this using 2; dsimp [g, nxt]; push_cast; ring
  let q : Fin 4 → ℕ := fun i => ⌊g i / 90⌋.toNat
  let m : Fin 4 → ℕ := fun i => q i + 1
  have hq_cast : ∀ i : Fin 4, ((q i : ℕ) : ℝ) = (⌊g i / 90⌋ : ℤ) := by
    intro i
    have hnn : 0 ≤ ⌊g i / 90⌋ := Int.floor_nonneg.mpr (by linarith [hg_pos i])
    exact_mod_cast Int.toNat_of_nonneg hnn
  have hq_le3 : ∀ i : Fin 4, q i ≤ 3 := by
    intro i
    have hle : (⌊g i / 90⌋ : ℝ) ≤ g i / 90 := Int.floor_le _
    have hlt : (⌊g i / 90⌋ : ℝ) < 4 := by linarith [hg_lt360 i]
    have hltZ : ⌊g i / 90⌋ < 4 := by exact_mod_cast hlt
    have hnn : 0 ≤ ⌊g i / 90⌋ := Int.floor_nonneg.mpr (by linarith [hg_pos i])
    dsimp [q]; omega
  have hm_le4 : ∀ i : Fin 4, m i ≤ 4 := fun i => by dsimp [m]; have := hq_le3 i; omega
  have hm_pos : ∀ i : Fin 4, 0 < m i := fun i => Nat.succ_pos _
  have hq_strict : ∀ i : Fin 4, (q i : ℝ) * 90 < g i := by
    intro i
    have hle : (q i : ℝ) * 90 ≤ g i := by rw [hq_cast i]; linarith [Int.floor_le (g i / 90)]
    have hsep := hg_sep i (q i : ℤ)
    rw [show g i - 90 * ((q i : ℤ) : ℝ) = g i - (q i : ℝ) * 90 by push_cast; ring,
      abs_of_nonneg (by linarith)] at hsep
    linarith
  have hm_gap : ∀ i : Fin 4, g i < (m i : ℝ) * 90 - φ / 10 := by
    intro i
    have hlt : g i < (m i : ℝ) * 90 := by
      dsimp [m]; push_cast; rw [hq_cast i]; linarith [Int.lt_floor_add_one (g i / 90)]
    have hsep := hg_sep i (m i : ℤ)
    rw [show g i - 90 * ((m i : ℤ) : ℝ) = -((m i : ℝ) * 90 - g i) by push_cast; ring,
      abs_neg, abs_of_pos (by linarith)] at hsep
    linarith
  have hq_sum_le3 : (∑ i : Fin 4, q i) ≤ 3 := by
    have hlt : (∑ i : Fin 4, (q i : ℝ)) * 90 < 360 := by
      rw [Finset.sum_mul, ← hg_sum]
      exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hq_strict i
    have hlt4 : (∑ i : Fin 4, q i : ℝ) < 4 := by linarith
    have hlt4' : (∑ i : Fin 4, q i) < 4 := by exact_mod_cast hlt4
    omega
  let piece : Fin 4 → Finset (Euc 2) := fun i =>
    (Finset.range (m i)).image fun j : ℕ => unitVecDeg (ψ i + (j : ℝ) * (g i / (m i : ℝ)))
  let L : Finset (Euc 2) := Finset.univ.biUnion piece
  have hL_card : L.card ≤ 7 := by
    calc L.card ≤ ∑ i : Fin 4, (piece i).card := Finset.card_biUnion_le
      _ ≤ ∑ i : Fin 4, m i := Finset.sum_le_sum fun i _ =>
          Finset.card_image_le.trans (by simp)
      _ = (∑ i : Fin 4, q i) + 4 := by simp [m, Finset.sum_add_distrib]
      _ ≤ 7 := by omega
  have hL_unit : ∀ u ∈ L, ‖u‖ = 1 := by
    intro u hu
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact unitVecDeg_norm _
  have hψ_mem : ∀ i : Fin 4, unitVecDeg (ψ i) ∈ L := by
    intro i
    apply Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ?_⟩
    apply Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (hm_pos i), ?_⟩
    simp
  have hnxt_mem : ∀ i : Fin 4, unitVecDeg (nxt i) ∈ L := by
    intro i; fin_cases i
    · exact hψ_mem 1
    · exact hψ_mem 2
    · exact hψ_mem 3
    · dsimp [nxt]; rw [unitVecDeg_periodic]; exact hψ_mem 0
  refine ⟨L, hL_card, hL_unit, ?_, ?_⟩
  · intro r
    obtain ⟨i, hi⟩ := hperm_surj r
    refine ⟨unitVecDeg (ψ i), hψ_mem i, θ r, hθ_in r, ?_⟩
    rw [← hred_ray r, ← hi, hperm i]
  · apply gap_le_of_hits
    intro a t ht _
    let k : ℤ := ⌊(a - ψ 0) / 360⌋
    let a' := a - 360 * (k : ℝ)
    have ha'_lo : ψ 0 ≤ a' := by have := Int.floor_le ((a - ψ 0) / 360); dsimp [a', k]; linarith
    have ha'_hi : a' < ψ 0 + 360 := by
      have := Int.lt_floor_add_one ((a - ψ 0) / 360); dsimp [a', k]; linarith
    have hsh : openArcDeg a' t = openArcDeg a t := by
      have := openArcDeg_shift a t (-k); convert this using 1; dsimp [a']; push_cast; ring
    rw [← hsh]
    have hseg : ∃ i : Fin 4, ψ i ≤ a' ∧ a' < nxt i := by
      by_cases h1 : a' < ψ 1
      · exact ⟨0, ha'_lo, h1⟩
      by_cases h2 : a' < ψ 2
      · exact ⟨1, le_of_not_gt h1, h2⟩
      by_cases h3 : a' < ψ 3
      · exact ⟨2, le_of_not_gt h2, h3⟩
      · exact ⟨3, le_of_not_gt h3, ha'_hi⟩
    obtain ⟨i, hi1, hi2⟩ := hseg
    let step := g i / (m i : ℝ)
    have hmR : (0 : ℝ) < (m i : ℝ) := by exact_mod_cast hm_pos i
    have hmR4 : (m i : ℝ) ≤ 4 := by exact_mod_cast hm_le4 i
    have hstep_pos : 0 < step := div_pos (hg_pos i) hmR
    have hstep_lt : step < t := by
      have h1 : step < 90 - φ / (10 * (m i : ℝ)) := by
        dsimp [step]
        rw [div_lt_iff₀ hmR]
        have h2 := hm_gap i
        have h3 : φ / (10 * (m i : ℝ)) * (m i : ℝ) = φ / 10 := by field_simp [hmR.ne']
        linarith
      have h2 : φ / 40 ≤ φ / (10 * (m i : ℝ)) :=
        div_le_div_of_nonneg_left hφ.le (by positivity) (by linarith)
      linarith
    let r0 : ℕ := ⌊(a' - ψ i) / step⌋.toNat
    let r : ℕ := r0 + 1
    have hr0_cast : (r0 : ℝ) = (⌊(a' - ψ i) / step⌋ : ℤ) := by
      have hnn : 0 ≤ ⌊(a' - ψ i) / step⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hstep_pos.le)
      dsimp [r0]; exact_mod_cast Int.toNat_of_nonneg hnn
    have hr_gt : a' < ψ i + (r : ℝ) * step := by
      have h1 := Int.lt_floor_add_one ((a' - ψ i) / step)
      have h2 : (r : ℝ) = (r0 : ℝ) + 1 := by dsimp [r]; push_cast; ring
      rw [h2, hr0_cast]
      have h3 : (a' - ψ i) / step < ((⌊(a' - ψ i) / step⌋ : ℤ) : ℝ) + 1 := h1
      have := (div_lt_iff₀ hstep_pos).mp h3
      linarith
    have hr_le : ψ i + (r : ℝ) * step ≤ a' + step := by
      have h1 := Int.floor_le ((a' - ψ i) / step)
      have h2 : (r : ℝ) = (r0 : ℝ) + 1 := by dsimp [r]; push_cast; ring
      rw [h2, hr0_cast]
      have := (le_div_iff₀ hstep_pos).mp h1
      linarith
    have hr_bound : r ≤ m i := by
      have h1 : (a' - ψ i) / step < (m i : ℝ) := by
        rw [div_lt_iff₀ hstep_pos]
        dsimp [step]; rw [mul_div_cancel₀ _ hmR.ne']; dsimp [g]; linarith
      have h2 : (⌊(a' - ψ i) / step⌋ : ℝ) < (m i : ℝ) := (Int.floor_le _).trans_lt h1
      have h3 : ⌊(a' - ψ i) / step⌋ < (m i : ℤ) := by exact_mod_cast h2
      have hnn : 0 ≤ ⌊(a' - ψ i) / step⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith) hstep_pos.le)
      dsimp [r, r0]; omega
    rcases hr_bound.eq_or_lt with heq | hlt
    · refine ⟨unitVecDeg (nxt i), hnxt_mem i, nxt i, ⟨?_, ?_⟩, rfl⟩
      · exact hi2
      · have hnxt_eq : nxt i = ψ i + (r : ℝ) * step := by
          rw [heq]; dsimp [step, g]; rw [mul_div_cancel₀ _ hmR.ne']; ring
        rw [hnxt_eq]; linarith
    · refine ⟨unitVecDeg (ψ i + (r : ℝ) * step), ?_, ψ i + (r : ℝ) * step, ⟨hr_gt, by linarith⟩, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hlt, rfl⟩⟩

set_option maxHeartbeats 1200000 in
private lemma common_seven_small {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 360 / 7) :
    CommonSeven φ := by
  intro C₁ C₂ hC₁ hC₂ hmin₁ hmin₂
  obtain ⟨k₁, c₁, d₁, hk₁, hd₁, h3₁, hserve₁⟩ := body_short_arcs hC₁ hφ (by linarith) hmin₁
  obtain ⟨k₂, c₂, d₂, hk₂, hd₂, h3₂, hserve₂⟩ := body_short_arcs hC₂ hφ (by linarith) hmin₂
  by_cases hle4 : k₁ + k₂ ≤ 4
  · -- Case 1: at most 4 short intervals total
    let c : Fin 4 → ℝ := fun i =>
      if h1 : i.val < k₁ then c₁ ⟨i.val, h1⟩
      else if h2 : i.val - k₁ < k₂ then c₂ ⟨i.val - k₁, h2⟩
      else 0
    let d : Fin 4 → ℝ := fun i =>
      if h1 : i.val < k₁ then d₁ ⟨i.val, h1⟩
      else if h2 : i.val - k₁ < k₂ then d₂ ⟨i.val - k₁, h2⟩
      else φ
    have hd : ∀ i, φ ≤ d i := by
      intro i; dsimp [d]
      split_ifs with h1 h2
      · exact (hd₁ _).1
      · exact (hd₂ _).1
      · exact le_rfl
    obtain ⟨L, hLc, hLu, hLhit, hLgap⟩ := common_seven_small_case1 hφ hφ' c d hd
    have h90 : ∀ a : ℝ, ∃ u ∈ L, u ∈ openArcDeg a 90 := by
      intro a
      by_contra! hno
      have hge := gap_ge_of_disjoint (L := L) (a := a) (g := 90) (by norm_num) (by norm_num)
        (Set.disjoint_left.mpr fun u hu hua => hno u hu hua)
      linarith
    refine ⟨L, hLc, hLu, hserve₁ L h90 ?_, hserve₂ L h90 ?_, hLgap⟩
    · intro i
      have hi4 : i.val < 4 := by omega
      have h := hLhit ⟨i.val, hi4⟩
      simpa only [c, d, i.isLt, ↓reduceDIte] using h
    · intro i
      have hi4 : k₁ + i.val < 4 := by omega
      have h := hLhit ⟨k₁ + i.val, hi4⟩
      have hnot : ¬ (k₁ + i.val < k₁) := by omega
      have hlt : k₁ + i.val - k₁ < k₂ := by omega
      simpa only [c, d, hnot, hlt, i.isLt, ↓reduceDIte, Nat.add_sub_cancel_left] using h
  · -- Case 2: 5 or 6 short intervals across C₁, C₂
    have hk5 : 5 ≤ k₁ + k₂ := by omega
    let ξ := φ / 10
    have hξ : 0 < ξ := by dsimp [ξ]; linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (720 / ξ)
    have hNpos : 0 < N := by
      by_contra! h0
      have h0' : N = 0 := by omega
      subst h0'; simp at hN; linarith [div_pos (by norm_num : (0 : ℝ) < 720) hξ]
    have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hmesh : 360 / (N : ℝ) < ξ / 2 := by
      rw [div_lt_iff₀ hNR]
      have := (div_lt_iff₀ hξ).mp hN
      linarith
    -- Combined index type `Sum (Sum (Fin k₁) (Fin k₂)) (Fin N)`
    let idx := (Fin k₁ ⊕ Fin k₂) ⊕ Fin N
    let ca : idx → ℝ := fun x => match x with
      | Sum.inl (Sum.inl i) => c₁ i
      | Sum.inl (Sum.inr j) => c₂ j
      | Sum.inr r => (r.val : ℝ) * (360 / (N : ℝ))
    let la : idx → ℝ := fun x => match x with
      | Sum.inl (Sum.inl i) => d₁ i
      | Sum.inl (Sum.inr j) => d₂ j
      | Sum.inr _ => 90 - ξ
    have hla : ∀ x : idx, 0 < la x ∧ la x < 90 := by
      intro x; rcases x with (i | j) | r <;> dsimp [la]
      · exact ⟨lt_of_lt_of_le hφ (hd₁ i).1, (hd₁ i).2⟩
      · exact ⟨lt_of_lt_of_le hφ (hd₂ j).1, (hd₂ j).2⟩
      · exact ⟨by dsimp [ξ]; linarith, by linarith⟩
    -- Key claim: no 7 arcs in the combined family are pairwise disjoint
    have hno7 : ∀ G : Finset idx,
        (∀ x ∈ G, ∀ y ∈ G, x ≠ y → Disjoint (openArcDeg (ca x) (la x)) (openArcDeg (ca y) (la y))) →
        G.card ≤ 6 := by
      intro G hdisj
      by_contra! hgt
      have hsum360 : (∑ x ∈ G, la x) ≤ 360 :=
        sum_le_of_disjoint_openArcs G ca la (fun x _ => ⟨(hla x).1, (hla x).2.trans (by norm_num)⟩)
          (fun x hx y hy hxy => hdisj x hx y hy hxy)
      let G₁ := G.filter fun x => match x with | Sum.inl (Sum.inl _) => true | _ => false
      let G₂ := G.filter fun x => match x with | Sum.inl (Sum.inr _) => true | _ => false
      let G₃ := G.filter fun x => match x with | Sum.inr _ => true | _ => false
      have hpart_card : G.card = G₁.card + G₂.card + G₃.card := by
        have h12 : Disjoint G₁ G₂ := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases x with (i | j) | r <;> simp [G₁, G₂] at h1 h2
        have h123 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases x with (i | j) | r <;> simp [G₁, G₂, G₃] at h1 h2
        have hunion : G = (G₁ ∪ G₂) ∪ G₃ := by
          ext x; rcases x with (i | j) | r <;> simp [G₁, G₂, G₃]
        rw [hunion, Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12]
      have hpart_sum : (∑ x ∈ G, la x) = (∑ x ∈ G₁, la x) + (∑ x ∈ G₂, la x) + (∑ x ∈ G₃, la x) := by
        have h12 : Disjoint G₁ G₂ := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases x with (i | j) | r <;> simp [G₁, G₂] at h1 h2
        have h123 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_left.mpr fun x h1 h2 => by
          rcases x with (i | j) | r <;> simp [G₁, G₂, G₃] at h1 h2
        have hunion : G = (G₁ ∪ G₂) ∪ G₃ := by
          ext x; rcases x with (i | j) | r <;> simp [G₁, G₂, G₃]
        rw [hunion, Finset.sum_union h123, Finset.sum_union h12]
      have hG₁_le : G₁.card ≤ k₁ := by
        have hsub : G₁ ⊆ Finset.univ.image (fun i : Fin k₁ => (Sum.inl (Sum.inl i) : idx)) := by
          intro x hx; rcases x with (i | j) | r
          · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          · simp [G₁] at hx
          · simp [G₁] at hx
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hG₂_le : G₂.card ≤ k₂ := by
        have hsub : G₂ ⊆ Finset.univ.image (fun j : Fin k₂ => (Sum.inl (Sum.inr j) : idx)) := by
          intro x hx; rcases x with (i | j) | r
          · simp [G₂] at hx
          · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          · simp [G₂] at hx
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hG₁_lb : (G₁.card : ℝ) * φ ≤ ∑ x ∈ G₁, la x := by
        have hconst : (G₁.card : ℝ) * φ = ∑ _x ∈ G₁, φ := by simp
        rw [hconst]
        apply Finset.sum_le_sum; intro x hx; rcases x with (i | j) | r
        · exact (hd₁ i).1
        · simp [G₁] at hx
        · simp [G₁] at hx
      have hG₂_lb : (G₂.card : ℝ) * φ ≤ ∑ x ∈ G₂, la x := by
        have hconst : (G₂.card : ℝ) * φ = ∑ _x ∈ G₂, φ := by simp
        rw [hconst]
        apply Finset.sum_le_sum; intro x hx; rcases x with (i | j) | r
        · simp [G₂] at hx
        · exact (hd₂ j).1
        · simp [G₂] at hx
      have hG₃_eq : (∑ x ∈ G₃, la x) = (G₃.card : ℝ) * (90 - ξ) := by
        have hconst : ∑ _x ∈ G₃, (90 - ξ) = (G₃.card : ℝ) * (90 - ξ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [← hconst]
        apply Finset.sum_congr rfl; intro x hx; rcases x with (i | j) | r
        · simp [G₃] at hx
        · simp [G₃] at hx
        · rfl
      have hG₁_two : k₁ = 3 → 2 ≤ G₁.card → 90 < ∑ x ∈ G₁, la x := by
        intro hk13 h2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < G₁.card)
        rcases x with (i | j) | r
        · rcases y with (i' | j') | r'
          · have hii' : i ≠ i' := fun h => hxy (by rw [h])
            have hsub : ({Sum.inl (Sum.inl i), Sum.inl (Sum.inl i')} : Finset idx) ⊆ G₁ :=
              Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (hla z).1.le)
            rw [Finset.sum_pair hxy] at hle
            exact lt_of_lt_of_le ((h3₁ hk13).2 i i' hii') hle
          · simp [G₁] at hy
          · simp [G₁] at hy
        · simp [G₁] at hx
        · simp [G₁] at hx
      have hG₂_two : k₂ = 3 → 2 ≤ G₂.card → 90 < ∑ x ∈ G₂, la x := by
        intro hk23 h2
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < G₂.card)
        rcases x with (i | j) | r
        · simp [G₂] at hx
        · rcases y with (i' | j') | r'
          · simp [G₂] at hy
          · have hjj' : j ≠ j' := fun h => hxy (by rw [h])
            have hsub : ({Sum.inl (Sum.inr j), Sum.inl (Sum.inr j')} : Finset idx) ⊆ G₂ :=
              Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (hla z).1.le)
            rw [Finset.sum_pair hxy] at hle
            exact lt_of_lt_of_le ((h3₂ hk23).2 j j' hjj') hle
          · simp [G₂] at hy
        · simp [G₂] at hx
      have hG₁_three : k₁ = 3 → G₁.card = 3 → 180 ≤ ∑ x ∈ G₁, la x := by
        intro hk13 h3
        let emb1 : Fin k₁ → idx := fun i => Sum.inl (Sum.inl i)
        have heq : G₁ = Finset.univ.image emb1 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; rcases x with (i | j) | r
            · exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
            · simp [G₁] at hx
            · simp [G₁] at hx
          · rw [Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h'),
              Finset.card_univ, Fintype.card_fin, hk13, h3]
        rw [heq, Finset.sum_image (fun a _ b _ h => by injection h with h'; injection h')]
        exact (h3₁ hk13).1
      have hG₂_three : k₂ = 3 → G₂.card = 3 → 180 ≤ ∑ x ∈ G₂, la x := by
        intro hk23 h3
        let emb2 : Fin k₂ → idx := fun j => Sum.inl (Sum.inr j)
        have heq : G₂ = Finset.univ.image emb2 := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx; rcases x with (i | j) | r
            · simp [G₂] at hx
            · exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
            · simp [G₂] at hx
          · rw [Finset.card_image_of_injective _ (fun a b h => by injection h with h'; injection h'),
              Finset.card_univ, Fintype.card_fin, hk23, h3]
        rw [heq, Finset.sum_image (fun a _ b _ h => by injection h with h'; injection h')]
        exact (h3₂ hk23).1
      have hshort_le : G₁.card + G₂.card ≤ 6 := by omega
      have h7 : 7 ≤ G₁.card + G₂.card + G₃.card := by omega
      have hG₃_ge : (7 - (G₁.card + G₂.card) : ℝ) ≤ (G₃.card : ℝ) := by
        have : 7 - (G₁.card + G₂.card) ≤ G₃.card := by omega
        have h1 : ((7 - (G₁.card + G₂.card) : ℕ) : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at h1; push_cast at h1; linarith
      rcases (show G₁.card + G₂.card = 0 ∨ G₁.card + G₂.card = 1 ∨ G₁.card + G₂.card = 2 ∨
          G₁.card + G₂.card = 3 ∨ G₁.card + G₂.card = 4 ∨ G₁.card + G₂.card = 5 ∨
          G₁.card + G₂.card = 6 by omega) with h0 | h1 | h2 | h3 | h4 | h5 | h6
      · have h3c : (7 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 7 ≤ G₃.card by omega)
        dsimp [ξ] at hG₃_eq; nlinarith
      · have h3c : (6 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 6 ≤ G₃.card by omega)
        have h12c : (G₁.card : ℝ) + (G₂.card : ℝ) = 1 := by exact_mod_cast h1
        dsimp [ξ] at hG₃_eq; nlinarith
      · have h3c : (5 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 5 ≤ G₃.card by omega)
        have h12c : (G₁.card : ℝ) + (G₂.card : ℝ) = 2 := by exact_mod_cast h2
        dsimp [ξ] at hG₃_eq; nlinarith
      · have h3c : (4 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 4 ≤ G₃.card by omega)
        have h12c : (G₁.card : ℝ) + (G₂.card : ℝ) = 3 := by exact_mod_cast h3
        dsimp [ξ] at hG₃_eq; nlinarith
      · have h3c : (3 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 3 ≤ G₃.card by omega)
        dsimp [ξ] at hG₃_eq
        by_cases hc1 : k₁ = 3 ∧ 2 ≤ G₁.card
        · have hbig := hG₁_two hc1.1 hc1.2
          have h2c : (1 : ℝ) ≤ (G₂.card : ℝ) := by exact_mod_cast (show 1 ≤ G₂.card by omega)
          nlinarith
        · have hc2 : k₂ = 3 ∧ 2 ≤ G₂.card := by omega
          have hbig := hG₂_two hc2.1 hc2.2
          have h1c : (1 : ℝ) ≤ (G₁.card : ℝ) := by exact_mod_cast (show 1 ≤ G₁.card by omega)
          nlinarith
      · have h3c : (2 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 2 ≤ G₃.card by omega)
        dsimp [ξ] at hG₃_eq
        by_cases hc1 : k₁ = 3 ∧ G₁.card = 3
        · have hbig := hG₁_three hc1.1 hc1.2
          have h2c : (2 : ℝ) ≤ (G₂.card : ℝ) := by exact_mod_cast (show 2 ≤ G₂.card by omega)
          nlinarith
        · have hc2 : k₂ = 3 ∧ G₂.card = 3 := by omega
          have hbig := hG₂_three hc2.1 hc2.2
          have h1c : (2 : ℝ) ≤ (G₁.card : ℝ) := by exact_mod_cast (show 2 ≤ G₁.card by omega)
          nlinarith
      · have h3c : (1 : ℝ) ≤ (G₃.card : ℝ) := by exact_mod_cast (show 1 ≤ G₃.card by omega)
        have hbig1 := hG₁_three (by omega) (by omega)
        have hbig2 := hG₂_three (by omega) (by omega)
        dsimp [ξ] at hG₃_eq; nlinarith
    -- Delete all arcs containing `unitVecDeg 0` and cut `S¹` at `0`
    let F := (Finset.univ : Finset idx).filter (fun x => unitVecDeg 0 ∉ openArcDeg (ca x) (la x))
    let aF : idx → ℝ := fun x => ca x - 360 * ((⌊ca x / 360⌋ : ℤ) : ℝ)
    let bF : idx → ℝ := fun x => aF x + la x
    have haF0 : ∀ x, 0 ≤ aF x := fun x => by
      have := Int.floor_le (ca x / 360); dsimp [aF]; linarith
    have haF360 : ∀ x, aF x < 360 := fun x => by
      have := Int.lt_floor_add_one (ca x / 360); dsimp [aF]; linarith
    have hF_arc : ∀ x, openArcDeg (aF x) (la x) = openArcDeg (ca x) (la x) := fun x => by
      have := openArcDeg_shift (ca x) (la x) (-⌊ca x / 360⌋)
      convert this using 1; dsimp [aF]; push_cast; ring
    have hbF_le : ∀ x ∈ F, bF x ≤ 360 := by
      intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      rw [← hF_arc x] at hnot
      by_contra! hgt
      apply hnot
      exact ⟨360, ⟨haF360 x, hgt⟩, by simpa using (unitVecDeg_periodic 0).symm⟩
    have hno7_Ioo : ∀ G : Finset idx, G ⊆ F →
        (∀ x ∈ G, ∀ y ∈ G, x ≠ y → bF x ≤ aF y ∨ bF y ≤ aF x) → G.card ≤ 6 := by
      intro G hGF hsep
      apply hno7 G
      intro x hx y hy hxy
      rw [← hF_arc x, ← hF_arc y]
      have h1 := separated_arcs (a := 0) (haF0 x) (hbF_le x (hGF hx))
        (haF0 y) (hbF_le y (hGF hy)) (hsep x hx y hy hxy)
      simpa only [zero_add] using h1
    obtain ⟨P, hPc, hPhit⟩ := greedy_stab_Ioo 6 F aF bF
      (fun x _ => by dsimp [bF]; linarith [(hla x).1]) hno7_Ioo
    let L : Finset (Euc 2) := insert (unitVecDeg 0) (P.image unitVecDeg)
    have hL_card : L.card ≤ 7 :=
      (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_image_le.trans hPc) 1)
    have hL_unit : ∀ u ∈ L, ‖u‖ = 1 := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact unitVecDeg_norm 0
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hu'; exact unitVecDeg_norm p
    have hL_hits_all : ∀ x : idx, ∃ u ∈ L, u ∈ openArcDeg (ca x) (la x) := by
      intro x
      by_cases hx0 : unitVecDeg 0 ∈ openArcDeg (ca x) (la x)
      · exact ⟨unitVecDeg 0, Finset.mem_insert_self _ _, hx0⟩
      · obtain ⟨p, hpP, hpin⟩ := hPhit x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
        refine ⟨unitVecDeg p, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨p, hpP, rfl⟩), ?_⟩
        rw [← hF_arc x]; exact ⟨p, hpin, rfl⟩
    have hL_gap : circularGapDeg L ≤ 90 - φ / 40 := by
      apply gap_le_of_hits
      intro a t ht _
      let k : ℤ := ⌊a / (360 / (N : ℝ))⌋ + 1
      let r : ℕ := (k % (N : ℤ)).toNat
      have hr_lt : r < N := by
        have h1 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
        have h2 : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k (by omega)
        dsimp [r]; omega
      have hk_lo : a < (k : ℝ) * (360 / (N : ℝ)) := by
        have := Int.lt_floor_add_one (a / (360 / (N : ℝ)))
        have hstep : 0 < 360 / (N : ℝ) := div_pos (by norm_num) hNR
        have hlt := (div_lt_iff₀ hstep).mp this
        dsimp [k]; push_cast; linarith
      have hk_hi : (k : ℝ) * (360 / (N : ℝ)) ≤ a + 360 / (N : ℝ) := by
        have := Int.floor_le (a / (360 / (N : ℝ)))
        have hstep : 0 < 360 / (N : ℝ) := div_pos (by norm_num) hNR
        have hle := (le_div_iff₀ hstep).mp this
        dsimp [k]; push_cast; linarith
      have hdiv : k = (r : ℤ) + (k / (N : ℤ)) * (N : ℤ) := by
        have h1 : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k (by omega)
        have h2 : (r : ℤ) = k % (N : ℤ) := Int.toNat_of_nonneg h1
        rw [h2, mul_comm]; exact (Int.emod_add_mul_ediv k (N : ℤ)).symm
      have hshift_eq : (k : ℝ) * (360 / (N : ℝ)) =
          (r : ℝ) * (360 / (N : ℝ)) + 360 * ((k / (N : ℤ) : ℤ) : ℝ) := by
        have hdivR : (k : ℝ) = (r : ℝ) + ((k / (N : ℤ) : ℤ) : ℝ) * (N : ℝ) := by exact_mod_cast hdiv
        rw [hdivR]; field_simp [hNR.ne']
      obtain ⟨u, huL, hua⟩ := hL_hits_all (Sum.inr ⟨r, hr_lt⟩)
      dsimp [ca, la] at hua
      rw [← openArcDeg_shift ((r : ℝ) * (360 / (N : ℝ))) (90 - ξ) (k / (N : ℤ)), ← hshift_eq] at hua
      refine ⟨u, huL, arc_mono hk_lo.le ?_ hua⟩
      dsimp [ξ] at hmesh ⊢; linarith
    have h90 : ∀ a : ℝ, ∃ u ∈ L, u ∈ openArcDeg a 90 := by
      intro a
      by_contra! hno
      have hge := gap_ge_of_disjoint (L := L) (a := a) (g := 90) (by norm_num) (by norm_num)
        (Set.disjoint_left.mpr fun u hu hua => hno u hu hua)
      linarith
    exact ⟨L, hL_card, hL_unit,
      hserve₁ L h90 (fun i => hL_hits_all (Sum.inl (Sum.inl i))),
      hserve₂ L h90 (fun j => hL_hits_all (Sum.inl (Sum.inr j))),
      hL_gap⟩

private lemma common_seven {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90) :
    CommonSeven φ := by
  rcases le_or_gt φ (360 / 7) with h | h
  · exact common_seven_small hφ h
  · exact common_seven_large h hφ'

private def ServedIn (C : Set (Euc 2)) (η : ℝ) (U : Set ℝ) : Prop :=
  ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
    ∀ s : ℝ, IsMissedStartGain L η s → s ∈ U

private def ThreeSaving (φ η : ℝ) (C : Set (Euc 2)) : Prop :=
  ∃ U V : Set ℝ, IsWorkingSetGain φ η U ∧ IsWorkingSetGain φ η V ∧
    Disjoint U V ∧
    ∃ L : Finset (Euc 2), L.Nonempty ∧ L.card ≤ 3 ∧
      (∀ d ∈ L, ‖d‖ = 1) ∧ IlluminatesSet C L (frontier C) ∧
      ∀ s : ℝ, IsMissedStartGain L η s → s ∉ V

private def PairAlternative (φ η : ℝ) : Prop :=
  ∀ u : Euc 2, ‖u‖ = 1 →
    ∃ (U V : Set ℝ) (ε : ℝ), 0 < ε ∧
      IsOpenCircleSet U ∧ IsOpenCircleSet V ∧ Disjoint U V ∧
      (∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
        ¬ ThreeSaving φ η C → ServedIn C η U ∧ ServedIn C η V) ∧
      ∀ d e : Euc 2, ‖d‖ = 1 → ‖e‖ = 1 →
        ‖d - u‖ < ε → ‖e - (-u)‖ < ε →
        ∀ s : ℝ, IsMissedStartGain {d, e} η s → s ∉ V

private def periodicBand (a w : ℝ) : Set ℝ :=
  {s | ∃ k : ℤ, s + (k : ℝ) * 360 ∈ Set.Ioo a (a + w)}

private lemma periodicBand_open (a w : ℝ) : IsOpenCircleSet (periodicBand a w) := by
  constructor
  · have he : periodicBand a w =
        ⋃ k : ℤ, (fun s : ℝ => s + (k : ℝ) * 360) ⁻¹' Set.Ioo a (a + w) := by
      ext s
      simp only [periodicBand, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
    rw [he]
    exact isOpen_iUnion fun k =>
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
  · intro θ
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [show θ + ((↑(k + 1) : ℝ) * 360) =
        θ + 360 + (k : ℝ) * 360 by push_cast; ring]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      rw [show θ + 360 + ((↑(k - 1) : ℝ) * 360) =
        θ + (k : ℝ) * 360 by push_cast; ring]
      exact hk

private lemma periodicBand_ray {a w s : ℝ} (hs : s ∈ periodicBand a w) :
    unitVecDeg s ∈ openArcDeg a w := by
  obtain ⟨k, hk⟩ := hs
  exact ⟨_, hk, (periodic_ray s k).symm⟩

private lemma four_ray_gap_and_missed {ψ₀ ψ₁ ψ₂ ψ₃ : ℝ}
    (h01 : ψ₀ < ψ₁) (h12 : ψ₁ < ψ₂) (h23 : ψ₂ < ψ₃) (h30 : ψ₃ < ψ₀ + 360) :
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

private lemma cross_hits_recorded_of_avoids {a a_i b_i β : ℝ}
    (hlen : b_i - a_i ≤ 180) (hβ : 0 < β)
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
    rw [hj_cast]; exact (Int.mul_ediv_add_emod (q + 2) 4).symm
  have hdivR : (q : ℝ) + 2 = 4 * (t : ℝ) + (j : ℝ) := by exact_mod_cast hdiv
  have hδj := abs_lt.mp (hδ j)
  refine ⟨j, a + 90 * (q : ℝ) + 180 + δ j, ⟨by linarith, by linarith⟩, ?_⟩
  have heq : a + 90 * (q : ℝ) + 180 + δ j = (a + 90 * (j : ℝ) + δ j) + (t : ℝ) * 360 := by
    linarith
  rw [heq, periodic_ray]

private lemma junction_minus_rays {β a₁ w₁ g₁ a₂ w₂ g₂ a₃ w₃ g₃ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (ha₂ : a₂ = a₁ + 90 + w₁ + g₁)
    (ha₃ : a₃ = a₂ + 90 + w₂ + g₂)
    (hsum : (w₁ + g₁) + (w₂ + g₂) + (w₃ + g₃) = 90)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃)
    (hw₁g₁_hi : w₁ + g₁ < 90 - β)
    (hw₂_hi : w₂ < 90 - β)
    (hw₁g₁_lo : β < w₁ + g₁)
    (hw₂g₂_lo : β < w₂ + g₂) :
    ∃ L : Finset (Euc 2),
      L.card ≤ 4 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₁ + 90 + w₁ + 90) (90 - w₁)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₂ + 90 + w₂ + 90) (90 - w₂)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₃ + 90 + w₃ + 90) (90 - w₃)) ∧
      (∀ s : ℝ, IsMissedStartGain L (β / 4) s →
        ∃ k : ℤ, a₂ - β ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < a₂ + β) := by
  let σ := β / 2
  have hfour := four_ray_gap_and_missed
    (ψ₀ := a₂ - 2 * σ) (ψ₁ := a₂ + 90 + σ) (ψ₂ := a₂ + 180) (ψ₃ := a₂ + 270 - σ)
    (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
    (by dsimp [σ]; linarith)
  refine ⟨_, hfour.1, hfour.2.1,
    hfour.2.2.1 (90 + 2 * β) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith),
    ?_, ?_, ?_, ?_⟩
  · refine ⟨unitVecDeg (a₂ + 90 + σ), by simp, a₂ + 90 + σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, rfl⟩
  · refine ⟨unitVecDeg (a₂ + 270 - σ), by simp, a₂ + 270 - σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, rfl⟩
  · refine ⟨unitVecDeg (a₂ - 2 * σ), by simp, a₂ + 360 - 2 * σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, ?_⟩
    have := unitVecDeg_periodic (a₂ - 2 * σ)
    convert this.symm using 1; ring
  · intro s hs
    obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 (β / 4) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith) s hs
    exact ⟨k, by dsimp [σ] at hk1; linarith, by dsimp [σ] at hk2; linarith⟩

private lemma junction_plus_rays {β a₁ w₁ g₁ a₂ w₂ g₂ a₃ w₃ g₃ : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1)
    (ha₂ : a₂ = a₁ + 90 + w₁ + g₁)
    (ha₃ : a₃ = a₂ + 90 + w₂ + g₂)
    (hsum : (w₁ + g₁) + (w₂ + g₂) + (w₃ + g₃) = 90)
    (hg₁ : 0 ≤ g₁) (hg₂ : 0 ≤ g₂) (hg₃ : 0 ≤ g₃)
    (hw₁g₁_hi : w₁ + g₁ < 90 - β)
    (hw₂_hi : w₂ < 90 - β)
    (hw₁g₁_lo : β < w₁ + g₁)
    (hw₂g₂_lo : β < w₂ + g₂) :
    ∃ L : Finset (Euc 2),
      L.card ≤ 4 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₁ + 90 + w₁ + 90) (90 - w₁)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₂ + 90 + w₂ + 90) (90 - w₂)) ∧
      (∃ v ∈ L, v ∈ openArcDeg (a₃ + 90 + w₃ + 90) (90 - w₃)) ∧
      (∀ s : ℝ, IsMissedStartGain L (β / 4) s →
        ∃ k : ℤ, a₂ + 270 - β ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < a₂ + 270 + 2 * β) := by
  let σ := β / 2
  have hfour := four_ray_gap_and_missed
    (ψ₀ := a₂ + 270 - σ) (ψ₁ := a₂ + 360 + 2 * σ) (ψ₂ := a₂ + 450 + σ) (ψ₃ := a₂ + 540)
    (by dsimp [σ]; linarith) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
    (by dsimp [σ]; linarith)
  refine ⟨_, hfour.1, hfour.2.1,
    hfour.2.2.1 (90 + 2 * β) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith) (by dsimp [σ]; linarith),
    ?_, ?_, ?_, ?_⟩
  · refine ⟨unitVecDeg (a₂ + 450 + σ), by simp, a₂ + 90 + σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, ?_⟩
    have := unitVecDeg_periodic (a₂ + 90 + σ)
    convert this using 1; ring
  · refine ⟨unitVecDeg (a₂ + 270 - σ), by simp, a₂ + 270 - σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, rfl⟩
  · refine ⟨unitVecDeg (a₂ + 360 + 2 * σ), by simp, a₂ + 360 + 2 * σ, ⟨by dsimp [σ]; linarith, by dsimp [σ]; linarith⟩, rfl⟩
  · intro s hs
    obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 (β / 4) (by dsimp [σ]; linarith) (by dsimp [σ]; linarith)
      (by dsimp [σ]; linarith) s hs
    exact ⟨k, by dsimp [σ] at hk1; linarith, by dsimp [σ] at hk2; linarith⟩

private lemma periodicBand_mem_of_Ioo {a w s : ℝ} (k : ℤ)
    (h1 : a < s + 360 * (k : ℝ)) (h2 : s + 360 * (k : ℝ) < a + w) :
    s ∈ periodicBand a w :=
  ⟨k, by rw [mul_comm (k : ℝ) 360]; exact ⟨h1, h2⟩⟩

private lemma exists_shift_mod90_in_Ioo {b L a : ℝ} (hL : 90 < L) :
    ∃ m : ℤ, b < a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) < b + L := by
  let m : ℤ := ⌊(b - a) / 90⌋ + 1
  have h1 := Int.lt_floor_add_one ((b - a) / 90)
  have h2 := Int.floor_le ((b - a) / 90)
  refine ⟨m, ?_, ?_⟩ <;> dsimp [m] <;> push_cast <;> linarith

private lemma exists_six_point_in_band {A0 A1 A2 W0 W1 W2 G0 G1 G2 b L : ℝ}
    (hA1 : A1 = A0 + 90 + W0 + G0) (hA2 : A2 = A1 + 90 + W1 + G1)
    (hsum : (W0 + G0) + (W1 + G1) + (W2 + G2) = 90)
    (h0 : 0 ≤ W0 + G0) (h1 : 0 ≤ W1 + G1) (h2 : 0 ≤ W2 + G2)
    (hL : 90 < L) :
    (∃ k : ℤ, b < A0 + 360 * (k : ℝ) ∧ A0 + 360 * (k : ℝ) < b + L) ∨
    (∃ k : ℤ, b < (A1 + 270) + 360 * (k : ℝ) ∧ (A1 + 270) + 360 * (k : ℝ) < b + L) ∨
    (∃ k : ℤ, b < A1 + 360 * (k : ℝ) ∧ A1 + 360 * (k : ℝ) < b + L) ∨
    (∃ k : ℤ, b < (A2 + 270) + 360 * (k : ℝ) ∧ (A2 + 270) + 360 * (k : ℝ) < b + L) ∨
    (∃ k : ℤ, b < A2 + 360 * (k : ℝ) ∧ A2 + 360 * (k : ℝ) < b + L) ∨
    (∃ k : ℤ, b < (A0 + 270) + 360 * (k : ℝ) ∧ (A0 + 270) + 360 * (k : ℝ) < b + L) := by
  let k : ℤ := ⌊(b - A0) / 360⌋
  let b' := b - 360 * (k : ℝ)
  have hb'0 : A0 ≤ b' := by have := Int.floor_le ((b - A0) / 360); dsimp [b', k]; linarith
  have hb'1 : b' < A0 + 360 := by have := Int.lt_floor_add_one ((b - A0) / 360); dsimp [b', k]; linarith
  by_cases c1 : b' < A1 - 90
  · right; left; exact ⟨k - 1, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩
  by_cases c2 : b' < A1
  · right; right; left; exact ⟨k, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩
  by_cases c3 : b' < A2 - 90
  · right; right; right; left; exact ⟨k - 1, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩
  by_cases c4 : b' < A2
  · right; right; right; right; left; exact ⟨k, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩
  by_cases c5 : b' < A0 + 270
  · right; right; right; right; right; exact ⟨k, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩
  · left; exact ⟨k + 1, by dsimp [b'] at *; push_cast; linarith, by dsimp [b'] at *; push_cast; linarith⟩

set_option maxHeartbeats 1200000 in
private lemma three_band_single :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : ℝ, 45 < φ → φ ≤ 90 →
      ∃ η : ℝ, a * (φ - 45) ≤ η ∧ η < 90 ∧
        ∀ b : ℝ, ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
          ServedIn C η (periodicBand b 120) := by
  refine ⟨1 / 200, by norm_num, ?_⟩
  intro φ hφ hφ'
  let τ := φ - 45
  let β := τ / 50
  let η := β / 4
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτ' : τ ≤ 45 := by dsimp [τ]; linarith
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  refine ⟨η, by dsimp [η, β, τ]; linarith, by dsimp [η, β, τ]; linarith, ?_⟩
  intro b C hC hmin
  have harc : ∀ z : ↥(frontier C), ∃ ab : ℝ × ℝ,
      ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ 180 - φ ∧
      IsUnitNormal C z.1 ab.1 ∧ IsUnitNormal C z.1 ab.2 ∧
      openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1} := by
    intro z
    obtain ⟨a, b', hab, hlen, ha, hb, _, hill⟩ :=
      exists_normal_arc_of_minLightAngle hC (by linarith) hφ' hmin z.2
    exact ⟨(a, b'), hab, hlen, ha, hb, hill⟩
  choose ab hab_le hab_len hab_a hab_b hab_ill using harc
  let aZ : ↥(frontier C) → ℝ := fun z => (ab z).1
  let bZ : ↥(frontier C) → ℝ := fun z => (ab z).2
  let lZ : ↥(frontier C) → ℝ := fun z => bZ z - aZ z
  let recSet : Set ↥(frontier C) := {z | 90 - 2 * β ≤ lZ z}
  have hrec_card : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ recSet → F.card ≤ 4 := by
    intro F hF
    have hsum := sum_le_of_disjoint_openArcs F aZ lZ
      (fun z hz => ⟨by have := hF hz; dsimp [recSet] at this; linarith,
        by have := hab_len z; dsimp [lZ, aZ, bZ]; linarith⟩)
      (fun z₁ hz₁ z₂ hz₂ hne => by
        have h1 : 90 - 2 * β ≤ lZ z₁ := hF hz₁
        have h2 : 90 - 2 * β ≤ lZ z₂ := hF hz₂
        exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
          (fun h => hne (Subtype.ext h))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len z₁; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len z₂; dsimp [aZ, bZ]; linarith)
          (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
    by_contra! hgt
    have hge : (F.card : ℝ) * (90 - 2 * β) ≤ ∑ z ∈ F, lZ z := by
      have hconst : ∑ _z ∈ F, (90 - 2 * β) = (F.card : ℝ) * (90 - 2 * β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum fun z hz => hF hz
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
  have hfree_cross : ∀ a : ℝ,
      (∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β)) →
      ServedIn C η (periodicBand b 120) := by
    intro a hav
    obtain ⟨m₀, hm₀1, hm₀2⟩ := exists_shift_mod90_in_Ioo (b := b + 4 * β) (L := 120 - 8 * β) (a := a) (by linarith)
    let a' := a + 90 * (m₀ : ℝ)
    have hav' : ∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a' + 90 * (m : ℝ) ∧ a' + 90 * (m : ℝ) ≤ bZ z - 90 + β) := by
      intro z hz m h
      apply hav z hz (m₀ + m)
      push_cast; dsimp [a'] at h; constructor <;> linarith [h.1, h.2]
    have hfour := four_ray_gap_and_missed
      (ψ₀ := a' - 3 * β / 4) (ψ₁ := a' + 90 + 3 * β / 4) (ψ₂ := a' + 180 + β / 4) (ψ₃ := a' + 270 - β / 4)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨_, ⟨hfour.1, hfour.2.1, ?_⟩, ?_⟩
    · intro x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ recFin
      · let δ : Fin 4 → ℝ := ![-3 * β / 4, 3 * β / 4, β / 4, -β / 4]
        have hδ : ∀ j : Fin 4, |δ j| < β := by
          intro j; fin_cases j
          · change |-3 * β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |3 * β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |-β / 4| < β; rw [abs_lt]; constructor <;> linarith
        obtain ⟨j, hj⟩ := cross_hits_recorded_of_avoids (by have := hab_len z; dsimp [aZ, bZ]; linarith)
          hβ (hav' z hz) hδ
        have hmem : unitVecDeg (a' + 90 * (j : ℝ) + δ j) ∈
            ({unitVecDeg (a' - 3 * β / 4), unitVecDeg (a' + 90 + 3 * β / 4),
              unitVecDeg (a' + 180 + β / 4), unitVecDeg (a' + 270 - β / 4)} : Finset (Euc 2)) := by
          fin_cases j <;> simp [δ] <;> ring_nf <;> simp
        exact ⟨_, hmem, (hab_ill z hj).2⟩
      · have hlt : lZ z < 90 - 2 * β := by
          have := mt (hrec_mem z).mpr hz; push Not at this; exact this
        obtain ⟨v, hvL, hvarc⟩ := hfour.2.2.1 (90 + 2 * β)
          (by linarith) (by linarith) (by linarith) (by linarith) (bZ z + 90)
        exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 η (by dsimp [η]; linarith) (by dsimp [η]; linarith)
        (by dsimp [η]; linarith) s hs
      exact periodicBand_mem_of_Ioo k (by dsimp [a', η] at *; linarith) (by dsimp [a', η] at *; linarith)
  by_cases hfree : ∃ a : ℝ, ∀ z ∈ recFin, ∀ m : ℤ,
      ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β)
  · obtain ⟨a, hav⟩ := hfree; exact hfree_cross a hav
  push Not at hfree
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
  let w' : Fin recFin.card → ℝ := fun i => lZ (e i).1 - 90
  have hw'_lo : ∀ i, -2 * β ≤ w' i := fun i => by
    have := (hrec_mem (e i).1).mp (e i).2; dsimp [w']; linarith
  have hw'_hi : ∀ i, w' i ≤ 45 - τ := fun i => by
    have := hab_len (e i).1; dsimp [w', lZ, aZ, bZ, τ]; linarith
  have hcov : ∀ a : ℝ, ∃ i : Fin recFin.card, ∃ m : ℤ,
      a' i - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ (a' i - β) + (w' i + 2 * β) := by
    intro a
    obtain ⟨z, hz, m, hm1, hm2⟩ := hfree a
    let i := e.symm ⟨z, hz⟩
    have hei : (e i).1 = z := by simp [i]
    obtain ⟨q, hq⟩ := hq_ex i
    refine ⟨i, m + 4 * q, ?_, ?_⟩
    · rw [hq, hei]; push_cast; linarith
    · rw [hq]; dsimp [w', lZ, aZ, bZ]; rw [hei]; push_cast; linarith
  have hsum_ge90 : 90 ≤ ∑ i : Fin recFin.card, max 0 (w' i + 2 * β) := by
    by_contra! hlt
    obtain ⟨a, hav⟩ := exists_avoiding_mod90 (fun i => a' i - β) (fun i => w' i + 2 * β) hlt
    obtain ⟨i, m, hm1, hm2⟩ := hcov a
    exact hav i m ⟨hm1, hm2⟩
  have hmax_eq : ∀ i, max 0 (w' i + 2 * β) = w' i + 2 * β := fun i =>
    max_eq_right (by linarith [hw'_lo i])
  simp_rw [hmax_eq] at hsum_ge90
  rcases (show recFin.card = 0 ∨ recFin.card = 1 ∨ recFin.card = 2 ∨ recFin.card = 3 ∨ recFin.card = 4
      by omega) with hc0 | hc1 | hc2 | hc3 | hc4
  · obtain ⟨i, _⟩ := hcov 0; exact (Nat.not_lt_zero i.val (hc0 ▸ i.isLt)).elim
  · have hsum_le : (∑ i : Fin recFin.card, (w' i + 2 * β)) ≤ 45 - τ + 2 * β := by
      calc _ ≤ ∑ _i : Fin recFin.card, (45 - τ + 2 * β) := Finset.sum_le_sum fun i _ => by linarith [hw'_hi i]
        _ = (recFin.card : ℝ) * (45 - τ + 2 * β) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 45 - τ + 2 * β := by rw [hc1]; norm_num
    dsimp [β] at *; linarith
  · have hsum_le : (∑ i : Fin recFin.card, (w' i + 2 * β)) ≤ 2 * (45 - τ + 2 * β) := by
      calc _ ≤ ∑ _i : Fin recFin.card, (45 - τ + 2 * β) := Finset.sum_le_sum fun i _ => by linarith [hw'_hi i]
        _ = (recFin.card : ℝ) * (45 - τ + 2 * β) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 2 * (45 - τ + 2 * β) := by rw [hc2]; norm_num
    dsimp [β] at *; linarith
  · -- `k = 3`: the 6 candidate junction starts work!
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
    have hWsum : 90 - 6 * β ≤ W0 + W1 + W2 := by
      have huniv : (Finset.univ : Finset (Fin recFin.card)) = {i0, i1, i2} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h3_idx i
      rw [huniv, Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
        Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]), Finset.sum_singleton] at hsum_ge90
      dsimp [W0, W1, W2]; linarith
    have hGsum : G0 + G1 + G2 ≤ 6 * β := by linarith
    have hW0_le : W0 ≤ 45 - τ := hw'_hi i0
    have hW1_le : W1 ≤ 45 - τ := hw'_hi i1
    have hW2_le : W2 ≤ 45 - τ := hw'_hi i2
    have hW0_lo : β < W0 := by dsimp [β] at *; linarith
    have hW1_lo : β < W1 := by dsimp [β] at *; linarith
    have hW2_lo : β < W2 := by dsimp [β] at *; linarith
    have hW0_hi : W0 < 90 - β := by dsimp [β] at *; linarith
    have hW1_hi : W1 < 90 - β := by dsimp [β] at *; linarith
    have hW2_hi : W2 < 90 - β := by dsimp [β] at *; linarith
    have hfinish : ∀ (L : Finset (Euc 2)),
        L.card ≤ 4 → (∀ v ∈ L, ‖v‖ = 1) →
        (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) →
        (∃ v ∈ L, v ∈ openArcDeg (A0 + 90 + W0 + 90) (90 - W0)) →
        (∃ v ∈ L, v ∈ openArcDeg (A1 + 90 + W1 + 90) (90 - W1)) →
        (∃ v ∈ L, v ∈ openArcDeg (A2 + 90 + W2 + 90) (90 - W2)) →
        (∀ s : ℝ, IsMissedStartGain L η s → s ∈ periodicBand b 120) →
        ServedIn C η (periodicBand b 120) := by
      intro L hLc hLu hLgap hL0 hL1 hL2 hLmiss
      have hill_i : ∀ i : Fin recFin.card,
          (∃ v ∈ L, v ∈ openArcDeg (a' i + 90 + w' i + 90) (90 - w' i)) →
          ∃ v ∈ L, Illuminates C v (e i).1.1 := by
        intro i ⟨v, hvL, hvarc⟩
        obtain ⟨q, hq⟩ := hq_ex i
        have harc_eq : openArcDeg (a' i + 90 + w' i + 90) (90 - w' i) =
            openArcDeg (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) := by
          have := openArcDeg_shift (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) q
          convert this using 1
          · rw [hq]; dsimp [w', lZ, aZ, bZ]; ring
        rw [harc_eq] at hvarc
        exact ⟨v, hvL, (hab_ill (e i).1 hvarc).2⟩
      refine ⟨L, ⟨hLc, hLu, ?_⟩, hLmiss⟩
      intro x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ recFin
      · let i := e.symm ⟨z, hz⟩
        have hei : (e i).1 = z := by simp [i]
        rw [show x = (e i).1.1 by rw [hei]]
        rcases h3_idx i with h | h | h
        · rw [h]; exact hill_i i0 hL0
        · rw [h]; exact hill_i i1 hL1
        · rw [h]; exact hill_i i2 hL2
      · have hlt : lZ z < 90 - 2 * β := by
          have := mt (hrec_mem z).mpr hz; push Not at this; exact this
        obtain ⟨v, hvL, hvarc⟩ := hLgap (bZ z + 90)
        exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
    have hshift_arc : ∀ X Y : ℝ, openArcDeg (X + 360 + 90 + Y + 90) (90 - Y) =
        openArcDeg (X + 90 + Y + 90) (90 - Y) := fun X Y => by
      have := openArcDeg_shift (X + 90 + Y + 90) (90 - Y) 1
      convert this using 1; push_cast; ring
    rcases exists_six_point_in_band hA1 hA2 hWG_sum (by linarith) (by linarith) (by linarith)
        (b := b + 4 * β) (L := 120 - 8 * β) (by linarith) with
        ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
    · -- A0 (List Minus around A0 + 360)
      obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
        junction_minus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
          (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) hW0_hi (by linarith) (by linarith)
      rw [hshift_arc] at hL0' hL1'
      refine hfinish L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k - 1) (by push_cast; linarith) (by push_cast; linarith)
    · -- A1 + 270 (List Plus around A1)
      obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
        junction_plus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2 (by dsimp [β] at *; linarith) hW1_hi (by linarith) (by linarith)
      refine hfinish L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
    · -- A1 (List Minus around A1)
      obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
        junction_minus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2 (by dsimp [β] at *; linarith) hW1_hi (by linarith) (by linarith)
      refine hfinish L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
    · -- A2 + 270 (List Plus around A2)
      obtain ⟨L, hLc, hLu, hLg, hL1, hL2, hL0', hLm⟩ :=
        junction_plus_rays (w₃ := W0) hβ hβ1 hA2 hA0_360 (by linarith) hG1 hG2 hG0 (by dsimp [β] at *; linarith) hW2_hi (by linarith) (by linarith)
      rw [hshift_arc] at hL0'
      refine hfinish L hLc hLu hLg hL0' hL1 hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
    · -- A2 (List Minus around A2)
      obtain ⟨L, hLc, hLu, hLg, hL1, hL2, hL0', hLm⟩ :=
        junction_minus_rays (w₃ := W0) hβ hβ1 hA2 hA0_360 (by linarith) hG1 hG2 hG0 (by dsimp [β] at *; linarith) hW2_hi (by linarith) (by linarith)
      rw [hshift_arc] at hL0'
      refine hfinish L hLc hLu hLg hL0' hL1 hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
    · -- A0 + 270 (List Plus around A0 + 360)
      obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
        junction_plus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
          (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) hW0_hi (by linarith) (by linarith)
      rw [hshift_arc] at hL0' hL1'
      refine hfinish L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
      obtain ⟨m, hm1, hm2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (m + k - 1) (by push_cast; linarith) (by push_cast; linarith)
  · -- `k = 4`: sum of `lZ` is ≤ 360, so sum of `w' i + 2β` is ≤ 8β < 90, contradiction!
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
    have hsum_eq : (∑ i : Fin recFin.card, (w' i + 2 * β)) =
        (∑ i : Fin recFin.card, lZ (e i).1) - (recFin.card : ℝ) * (90 - 2 * β) := by
      simp [w', Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hc4R : (recFin.card : ℝ) = 4 := by exact_mod_cast hc4
    rw [hsum_eq, hc4R] at hsum_ge90
    linarith [hord.2.2]

private lemma three_bands :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : ℝ, 45 < φ → φ ≤ 90 →
      ∃ η : ℝ, a * (φ - 45) ≤ η ∧ η < 90 ∧ Bands 3 φ η := by
  obtain ⟨a, ha, h⟩ := three_band_single
  refine ⟨a, ha, ?_⟩
  intro φ hφ hφ'
  obtain ⟨η, hη, hη', hs⟩ := h φ hφ hφ'
  have hη₀ := lt_of_lt_of_le (mul_pos ha (sub_pos.mpr hφ)) hη
  let b : Fin 3 → ℝ := fun i => 120 * (i.val : ℝ)
  refine ⟨η, hη, hη', fun i => periodicBand (b i) 120, ?_, ?_⟩
  · intro i
    exact ⟨hη₀, hη', periodicBand_open _ _, hs (b i)⟩
  · intro i j hij
    have hr : ∀ k : Fin 3, 0 ≤ b k ∧ b k + 120 ≤ 360 := by
      intro k
      fin_cases k <;> norm_num [b]
    have hsep : b i + 120 ≤ b j ∨ b j + 120 ≤ b i := by
      fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hij rfl) | norm_num [b]
    have hd := separated_arcs (a := 0) (hr i).1 (hr i).2
      (hr j).1 (hr j).2 hsep
    rw [zero_add, zero_add] at hd
    exact Set.disjoint_left.mpr fun _ hi hj =>
      Set.disjoint_left.mp hd (periodicBand_ray hi) (periodicBand_ray hj)

private def periodicBand180 (a w : ℝ) : Set ℝ :=
  {s | ∃ k : ℤ, s + (k : ℝ) * 180 ∈ Set.Ioo a (a + w)}

private lemma periodicBand180_open (a w : ℝ) : IsOpenCircleSet (periodicBand180 a w) := by
  constructor
  · have he : periodicBand180 a w =
        ⋃ k : ℤ, (fun s : ℝ => s + (k : ℝ) * 180) ⁻¹' Set.Ioo a (a + w) := by
      ext s
      simp only [periodicBand180, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage]
    rw [he]
    exact isOpen_iUnion fun k =>
      isOpen_Ioo.preimage (continuous_id.add continuous_const)
  · intro θ
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k + 2, ?_⟩
      rw [show θ + ((↑(k + 2) : ℝ) * 180) = θ + 360 + (k : ℝ) * 180 by push_cast; ring]
      exact hk
    · rintro ⟨k, hk⟩
      refine ⟨k - 2, ?_⟩
      rw [show θ + 360 + ((↑(k - 2) : ℝ) * 180) = θ + (k : ℝ) * 180 by push_cast; ring]
      exact hk

private lemma periodicBand180_mem_of_Ioo {a w s : ℝ} (k : ℤ)
    (h1 : a < s + 180 * (k : ℝ)) (h2 : s + 180 * (k : ℝ) < a + w) :
    s ∈ periodicBand180 a w :=
  ⟨k, by rw [mul_comm (k : ℝ) 180]; exact ⟨h1, h2⟩⟩

private lemma periodicBand180_disjoint (θ η : ℝ) (hη : 0 < η) (hη' : η < 22) :
    Disjoint (periodicBand180 (θ + 2 * η) (90 - 4 * η))
      (periodicBand180 (θ - 90 + 2 * η) (90 - 4 * η)) := by
  rw [Set.disjoint_left]
  rintro s ⟨k₁, h11, h12⟩ ⟨k₂, h21, h22⟩
  have hlo : (0 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith
  have hhi : ((k₁ - k₂ : ℤ) : ℝ) < 1 := by push_cast; linarith
  have hloZ : (0 : ℤ) < k₁ - k₂ := by exact_mod_cast hlo
  have hhiZ : k₁ - k₂ < (1 : ℤ) := by exact_mod_cast hhi
  omega

private lemma periodicBand_disjoint_of_span {a w₁ b w₂ : ℝ}
    (h1 : a + w₁ ≤ b) (h2 : b + w₂ ≤ a + 360) :
    Disjoint (periodicBand a w₁) (periodicBand b w₂) := by
  rw [Set.disjoint_left]
  rintro s ⟨k₁, h11, h12⟩ ⟨k₂, h21, h22⟩
  have hlo : (-1 : ℝ) < ((k₁ - k₂ : ℤ) : ℝ) := by push_cast; linarith
  have hhi : ((k₁ - k₂ : ℤ) : ℝ) < 0 := by push_cast; linarith
  have hloZ : (-1 : ℤ) < k₁ - k₂ := by exact_mod_cast hlo
  have hhiZ : k₁ - k₂ < (0 : ℤ) := by exact_mod_cast hhi
  omega

private lemma unitVecDeg_add_180 (θ : ℝ) : unitVecDeg (θ + 180) = -unitVecDeg θ := by
  ext i
  fin_cases i
  · change Real.cos (degToRad (θ + 180)) = -Real.cos (degToRad θ)
    rw [degToRad_add, degToRad_180, Real.cos_add_pi]
  · change Real.sin (degToRad (θ + 180)) = -Real.sin (degToRad θ)
    rw [degToRad_add, degToRad_180, Real.sin_add_pi]

private lemma antipodal_pair_avoids_V (θ η : ℝ) (hη : 0 < η) (hη' : η < 22) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ d e : Euc 2, ‖d‖ = 1 → ‖e‖ = 1 →
        ‖d - unitVecDeg θ‖ < ε → ‖e - (-unitVecDeg θ)‖ < ε →
        ∀ s : ℝ, IsMissedStartGain {d, e} η s → s ∉ periodicBand180 (θ - 90 + 2 * η) (90 - 4 * η) := by
  have hcos_lt : Real.cos (degToRad (η / 2)) < 1 := by
    simpa [deg_zero] using cos_deg_strict (le_refl (0 : ℝ)) (by linarith) (by linarith)
  let ε := Real.sqrt (2 * (1 - Real.cos (degToRad (η / 2))))
  have hε : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  refine ⟨ε, hε, ?_⟩
  intro d e hd he hdu heu s ⟨δ, hδ, hdisj⟩ hsV
  have hclose_arc : ∀ (v : Euc 2) (α : ℝ), ‖v‖ = 1 → ‖v - unitVecDeg α‖ < ε →
      ∃ t ∈ Set.Icc (α - η / 2) (α + η / 2), v = unitVecDeg t := by
    intro v α hv hdist
    have hsq : ‖v - unitVecDeg α‖ ^ 2 < 2 * (1 - Real.cos (degToRad (η / 2))) := by
      calc ‖v - unitVecDeg α‖ ^ 2 < ε ^ 2 := by nlinarith [norm_nonneg (v - unitVecDeg α)]
        _ = 2 * (1 - Real.cos (degToRad (η / 2))) := Real.sq_sqrt (by linarith)
    have hnorm : ‖v - unitVecDeg α‖ ^ 2 = 2 - 2 * inner ℝ v (unitVecDeg α) := by
      rw [norm_sub_sq_real, hv, unitVecDeg_norm]; ring
    have hcap : v ∈ closedArcDeg (α - η / 2) η := by
      rw [closedArcDeg_eq_inner_cap α η (by linarith) (by linarith)]
      refine ⟨hv, ?_⟩
      linarith
    obtain ⟨t, ⟨ht1, ht2⟩, hvt⟩ := hcap
    exact ⟨t, ⟨ht1, by linarith⟩, hvt⟩
  obtain ⟨αd, ⟨hd1, hd2⟩, hdeq⟩ := hclose_arc d θ hd hdu
  obtain ⟨αe, ⟨he1, he2⟩, heeq⟩ := hclose_arc e (θ + 180) he (by rwa [unitVecDeg_add_180])
  obtain ⟨k, hk1, hk2⟩ := hsV
  let s' := s + (k : ℝ) * 180
  rcases Int.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hsh : openArcDeg s' (90 - η + δ) = openArcDeg s (90 - η + δ) := by
      have := openArcDeg_shift s (90 - η + δ) t
      convert this using 1; dsimp [s']; rw [ht]; push_cast; ring
    rw [← hsh] at hdisj
    exact Set.disjoint_left.mp hdisj (Finset.mem_insert_self d {e})
      ⟨αd, ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩, hdeq⟩
  · have hsh : openArcDeg (s' + 180) (90 - η + δ) = openArcDeg s (90 - η + δ) := by
      have := openArcDeg_shift s (90 - η + δ) (t + 1)
      convert this using 1; dsimp [s']; rw [ht]; push_cast; ring
    rw [← hsh] at hdisj
    exact Set.disjoint_left.mp hdisj (Finset.mem_insert_of_mem (Finset.mem_singleton_self e))
      ⟨αe, ⟨by dsimp [s']; linarith, by dsimp [s']; linarith⟩, heeq⟩

private lemma three_ray_missed {ψ₀ ψ₁ ψ₂ η : ℝ}
    (_h01 : ψ₀ < ψ₁) (_h12 : ψ₁ < ψ₂) (_h20 : ψ₂ < ψ₀ + 360)
    (hg1 : ψ₂ - ψ₁ ≤ 90 - η) :
    let L : Finset (Euc 2) := {unitVecDeg ψ₀, unitVecDeg ψ₁, unitVecDeg ψ₂}
    L.Nonempty ∧ L.card ≤ 3 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
    ∀ s : ℝ, IsMissedStartGain L η s →
      (∃ k : ℤ, ψ₀ ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) + (90 - η) < ψ₁) ∨
      (∃ k : ℤ, ψ₂ ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) + (90 - η) < ψ₀ + 360) := by
  intro L
  have hne : L.Nonempty := ⟨unitVecDeg ψ₀, by simp [L]⟩
  have hcard : L.card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)
  have hunit : ∀ v ∈ L, ‖v‖ = 1 := by
    intro v hv; simp only [L, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> exact unitVecDeg_norm _
  have hmem0 : unitVecDeg ψ₀ ∈ L := by simp [L]
  have hmem1 : unitVecDeg ψ₁ ∈ L := by simp [L]
  have hmem2 : unitVecDeg ψ₂ ∈ L := by simp [L]
  refine ⟨hne, hcard, hunit, ?_⟩
  intro s ⟨δ, hδ, hdisj⟩
  let q : ℤ := ⌊(s - ψ₀) / 360⌋
  let s' := s - 360 * (q : ℝ)
  have hs'lo : ψ₀ ≤ s' := by have := Int.floor_le ((s - ψ₀) / 360); dsimp [s', q]; linarith
  have hs'hi : s' < ψ₀ + 360 := by have := Int.lt_floor_add_one ((s - ψ₀) / 360); dsimp [s', q]; linarith
  have hsh : openArcDeg s' (90 - η + δ) = openArcDeg s (90 - η + δ) := by
    have := openArcDeg_shift s (90 - η + δ) (-q); convert this using 1; dsimp [s']; push_cast; ring
  rw [← hsh] at hdisj
  by_cases c1 : s' < ψ₁
  · left
    have hlt : s' + (90 - η) < ψ₁ := by
      by_contra! hge
      exact Set.disjoint_left.mp hdisj hmem1 ⟨ψ₁, ⟨c1, by linarith⟩, rfl⟩
    exact ⟨-q, by dsimp [s'] at hs'lo; push_cast; linarith, by dsimp [s'] at hlt; push_cast; linarith⟩
  · push Not at c1
    have hge2 : ψ₂ ≤ s' := by
      by_contra! hlt2
      exact Set.disjoint_left.mp hdisj hmem2 ⟨ψ₂, ⟨hlt2, by linarith⟩, rfl⟩
    right
    have hlt : s' + (90 - η) < ψ₀ + 360 := by
      by_contra! hge
      exact Set.disjoint_left.mp hdisj hmem0 ⟨ψ₀ + 360, ⟨hs'hi, by linarith⟩, (unitVecDeg_periodic ψ₀).symm⟩
    exact ⟨-q, by dsimp [s'] at hge2; push_cast; linarith, by dsimp [s'] at hlt; push_cast; linarith⟩

set_option maxHeartbeats 1200000 in
private lemma two_touching_large_arcs_F2a_and_F1
    {C : Set (Euc 2)} (hC : IsConvexBody C)
    {p : ℝ} (hp : 0 < p) (hp30 : p ≤ 30)
    (ab : ↥(frontier C) → ℝ × ℝ)
    (hab_le : ∀ z, (ab z).1 ≤ (ab z).2)
    (hab_between : ∀ z, ∀ θ ∈ Set.Icc (ab z).1 (ab z).2, IsUnitNormal C z.1 θ)
    (hab_ill : ∀ z, openArcDeg ((ab z).2 + 90) (180 - ((ab z).2 - (ab z).1)) ⊆
      {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1})
    {z₀ z₁ : ↥(frontier C)} {a₀ b₀ a₁ b₁ : ℝ}
    (h0_lt : a₀ < b₀) (h0_len : b₀ - a₀ ≤ 180 - p)
    (h0_a : IsUnitNormal C z₀.1 a₀) (h0_b : IsUnitNormal C z₀.1 b₀)
    (h0_ill : openArcDeg (b₀ + 90) (180 - (b₀ - a₀)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z₀.1})
    (h1_lt : a₁ < b₁) (h1_len : b₁ - a₁ ≤ 180 - p)
    (h1_a : IsUnitNormal C z₁.1 a₁) (h1_b : IsUnitNormal C z₁.1 b₁)
    (h1_ill : openArcDeg (b₁ + 90) (180 - (b₁ - a₁)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z₁.1})
    (hb0a1 : b₀ ≤ a₁) (hG0 : a₁ - b₀ ≤ 9 * (p / 200)) (hb1a0 : b₁ ≤ a₀ + 360)
    (hd_sum : (180 - (b₀ - a₀)) + (180 - (b₁ - a₁)) ≤ 90 + 28 * (p / 200))
    (hrest : ∀ z : ↥(frontier C), z ≠ z₀ → z ≠ z₁ → (ab z).2 - (ab z).1 ≤ 90 + 10 * (p / 200)) :
    let η := p / 800
    (∃ w₀ : ℝ, ∃ L : Finset (Euc 2), L.Nonempty ∧ L.card ≤ 3 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
      IlluminatesSet C L (frontier C) ∧
      ∀ s : ℝ, IsMissedStartGain L η s → s ∈ periodicBand w₀ (180 + p / 2)) ∧
    (∀ b : ℝ, ServedIn C η (periodicBand b (180 - p / 2))) := by
  intro η
  let β := p / 200
  let γ := p / 20
  let G₀ := a₁ - b₀
  let c := b₀ + 90
  let d₁ := 180 - (b₀ - a₀)
  let d₂ := 180 - (b₁ - a₁)
  have hβ : 0 < β := by dsimp [β]; linarith
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hG0_lo : 0 ≤ G₀ := by dsimp [G₀]; linarith
  have hG0_hi : G₀ ≤ 9 * β := hG0
  have hd1_lo : p ≤ d₁ := by dsimp [d₁]; linarith
  have hd2_lo : p ≤ d₂ := by dsimp [d₂]; linarith
  have hd1_hi : d₁ ≤ 90 - 172 * β := by dsimp [d₁, d₂, β] at *; linarith
  have hd2_hi : d₂ ≤ 90 - 172 * β := by dsimp [d₁, d₂, β] at *; linarith
  -- Every other boundary point's shifted normal arc lies in `[b₀, a₁]` or `[b₁, a₀ + 360]`
  have hother_pos : ∀ z : ↥(frontier C), z ≠ z₀ → z ≠ z₁ →
      ∃ a' b' : ℝ, a' ≤ b' ∧ b' - a' ≤ 90 + 10 * β ∧
        openArcDeg (b' + 90) (180 - (b' - a')) =
          openArcDeg ((ab z).2 + 90) (180 - ((ab z).2 - (ab z).1)) ∧
        ((b₀ ≤ a' ∧ b' ≤ a₁) ∨ (b₁ ≤ a' ∧ b' ≤ a₀ + 360)) := by
    intro z hnz0 hnz1
    let q : ℤ := ⌊((ab z).1 - b₀) / 360⌋
    let a' := (ab z).1 - 360 * (q : ℝ)
    let b' := (ab z).2 - 360 * (q : ℝ)
    have ha'lo : b₀ ≤ a' := by have := Int.floor_le (((ab z).1 - b₀) / 360); dsimp [a', q]; linarith
    have ha'hi : a' < b₀ + 360 := by
      have := Int.lt_floor_add_one (((ab z).1 - b₀) / 360); dsimp [a', q]; linarith
    have hab' : a' ≤ b' := by dsimp [a', b']; linarith [hab_le z]
    have hlen' : b' - a' ≤ 90 + 10 * β := by dsimp [a', b', β]; linarith [hrest z hnz0 hnz1]
    have hnorm : ∀ θ ∈ Set.Icc a' b', IsUnitNormal C z.1 θ := by
      intro θ ⟨h1, h2⟩
      have hn := hab_between z (θ + 360 * (q : ℝ)) ⟨by dsimp [a'] at h1; linarith, by dsimp [b'] at h2; linarith⟩
      intro y hy
      have hvec : unitVecDeg (θ + 360 * (q : ℝ)) = unitVecDeg θ := by
        rw [mul_comm 360 (q : ℝ)]; exact periodic_ray θ q
      rw [← hvec]; exact hn y hy
    have hnot0 : ∀ θ ∈ Set.Icc a' b', unitVecDeg θ ∉ openArcDeg a₀ (b₀ - a₀) := fun θ hθ =>
      unitNormal_not_mem_open_normal_arc (hC.frontier_subset z₀.2) (hC.frontier_subset z.2)
        (fun h => hnz0 (Subtype.ext h.symm)) h0_lt (by linarith) h0_a h0_b (hnorm θ hθ)
    have hnot1 : ∀ θ ∈ Set.Icc a' b', unitVecDeg θ ∉ openArcDeg a₁ (b₁ - a₁) := fun θ hθ =>
      unitNormal_not_mem_open_normal_arc (hC.frontier_subset z₁.2) (hC.frontier_subset z.2)
        (fun h => hnz1 (Subtype.ext h.symm)) h1_lt (by linarith) h1_a h1_b (hnorm θ hθ)
    have harc_eq : openArcDeg (b' + 90) (180 - (b' - a')) =
        openArcDeg ((ab z).2 + 90) (180 - ((ab z).2 - (ab z).1)) := by
      have := openArcDeg_shift ((ab z).2 + 90) (180 - ((ab z).2 - (ab z).1)) (-q)
      convert this using 1; dsimp [a', b']; push_cast; ring
    refine ⟨a', b', hab', hlen', harc_eq, ?_⟩
    by_cases hc : a' ≤ a₁
    · left; refine ⟨ha'lo, ?_⟩
      by_contra! hgt
      let θ := (a₁ + min b' b₁) / 2
      have hmin1 : a₁ < min b' b₁ := lt_min hgt h1_lt
      have hθin : θ ∈ Set.Icc a' b' := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith [min_le_left b' b₁]⟩
      exact hnot1 θ hθin ⟨θ, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith [min_le_right b' b₁]⟩, rfl⟩
    · push Not at hc
      have hge1 : b₁ ≤ a' := by
        by_contra! hlt
        exact hnot1 a' ⟨le_rfl, hab'⟩ ⟨a', ⟨hc, by linarith⟩, rfl⟩
      have ha'le : a' ≤ a₀ + 360 := by
        by_contra! hgt
        exact hnot0 a' ⟨le_rfl, hab'⟩ ⟨a' - 360, ⟨by linarith, by linarith⟩, by
          have := unitVecDeg_periodic (a' - 360); simpa [sub_add_cancel] using this⟩
      right; refine ⟨hge1, ?_⟩
      by_contra! hgt
      let θ := (a₀ + 360 + min b' (b₀ + 360)) / 2
      have hmin1 : a₀ + 360 < min b' (b₀ + 360) := lt_min hgt (by linarith)
      have hθin : θ ∈ Set.Icc a' b' := ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith [min_le_left b' (b₀ + 360)]⟩
      exact hnot0 θ hθin ⟨θ - 360, ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith [min_le_right b' (b₀ + 360)]⟩, by
        have := unitVecDeg_periodic (θ - 360); simpa [sub_add_cancel] using this⟩
  -- Helper: illuminating all of `frontier C` from hitting `z₀`, `z₁`, small gap, and big gap
  have hillum_of_hits : ∀ (L : Finset (Euc 2)),
      (∃ u ∈ L, u ∈ openArcDeg c d₁) →
      (∃ u ∈ L, u ∈ openArcDeg (c + 180 + G₀ - d₂) d₂) →
      (∃ u ∈ L, u ∈ openArcDeg (c + G₀) (180 - G₀)) →
      (∀ a' b' : ℝ, b₁ ≤ a' → a' ≤ b' → b' ≤ a₀ + 360 → b' - a' ≤ 90 + 10 * β →
        ∃ u ∈ L, u ∈ openArcDeg (b' + 90) (180 - (b' - a'))) →
      IlluminatesSet C L (frontier C) := by
    intro L hL0 hL1 hLsmall hLbig x hx
    let z : ↥(frontier C) := ⟨x, hx⟩
    by_cases hz0 : z = z₀
    · rw [show x = z₀.1 by rw [← hz0]]
      obtain ⟨u, huL, hua⟩ := hL0
      exact ⟨u, huL, (h0_ill hua).2⟩
    by_cases hz1 : z = z₁
    · rw [show x = z₁.1 by rw [← hz1]]
      obtain ⟨u, huL, hua⟩ := hL1
      have heq : c + 180 + G₀ - d₂ = b₁ + 90 := by dsimp [c, G₀, d₂]; ring
      rw [heq] at hua
      exact ⟨u, huL, (h1_ill hua).2⟩
    obtain ⟨a', b', hab', hlen', harc_eq, hsmall | hbig⟩ := hother_pos z hz0 hz1
    · obtain ⟨u, huL, hua⟩ := hLsmall
      have hsub : openArcDeg (c + G₀) (180 - G₀) ⊆ openArcDeg (b' + 90) (180 - (b' - a')) :=
        arc_mono (by dsimp [c, G₀]; linarith [hsmall.2]) (by dsimp [c, G₀]; linarith [hsmall.1])
      have hua' := hsub hua
      rw [harc_eq] at hua'
      exact ⟨u, huL, (hab_ill z hua').2⟩
    · obtain ⟨u, huL, hua⟩ := hLbig a' b' hbig.1 hab' hbig.2 hlen'
      rw [harc_eq] at hua
      exact ⟨u, huL, (hab_ill z hua).2⟩
  -- Helper: a single ray `r` in `(c + 180 + d₁, c + 360 + G₀ - d₂)` illuminates the entire big gap
  have hsingle_big : ∀ (L : Finset (Euc 2)) (r : ℝ),
      unitVecDeg r ∈ L → c + 180 + d₁ < r → r < c + 360 + G₀ - d₂ →
      ∀ a' b' : ℝ, b₁ ≤ a' → a' ≤ b' → b' ≤ a₀ + 360 → b' - a' ≤ 90 + 10 * β →
        ∃ u ∈ L, u ∈ openArcDeg (b' + 90) (180 - (b' - a')) := by
    intro L r hr hr1 hr2 a' b' h1 _ h2 _
    refine ⟨unitVecDeg r, hr, r, ⟨?_, ?_⟩, rfl⟩
    · dsimp [c, d₁] at hr1; linarith
    · dsimp [c, G₀, d₂] at hr2; linarith
  constructor
  · -- Part (a): 3-ray cover (F2a)
    have h3 := three_ray_missed (ψ₀ := c + γ) (ψ₁ := c + 180 + G₀ - γ) (ψ₂ := c + 270 - 2 * γ)
      (η := η) (by dsimp [γ, β] at *; linarith) (by dsimp [γ, β] at *; linarith)
      (by dsimp [γ, β] at *; linarith) (by dsimp [η, γ, β] at *; linarith)
    refine ⟨c + 270 - 3 * γ, _, h3.1, h3.2.1, h3.2.2.1, ?_, ?_⟩
    · apply hillum_of_hits
      · exact ⟨unitVecDeg (c + γ), by simp, c + γ, ⟨by linarith, by dsimp [γ, β] at *; linarith⟩, rfl⟩
      · exact ⟨unitVecDeg (c + 180 + G₀ - γ), by simp, c + 180 + G₀ - γ,
          ⟨by dsimp [γ, β] at *; linarith, by linarith⟩, rfl⟩
      · exact ⟨unitVecDeg (c + γ), by simp, c + γ, ⟨by dsimp [γ, β] at *; linarith, by dsimp [γ] at *; linarith⟩, rfl⟩
      · exact hsingle_big _ (c + 270 - 2 * γ) (by simp) (by dsimp [γ, β] at *; linarith)
          (by dsimp [γ, β] at *; linarith)
    · intro s hs
      rcases h3.2.2.2 s hs with ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
      · exact periodicBand_mem_of_Ioo (k + 1) (by push_cast; dsimp [γ, β, η] at *; linarith)
          (by push_cast; dsimp [γ, β, η] at *; linarith)
      · exact periodicBand_mem_of_Ioo k (by push_cast; dsimp [γ, β, η] at *; linarith)
          (by push_cast; dsimp [γ, β, η] at *; linarith)
  · -- Part (b): 4-ray F1 cover via Options A', B, C
    -- Option A': missed starts in `(c + 14γ, c + 90 - 14γ)`
    have hOptA : ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
        ∀ s : ℝ, IsMissedStartGain L η s →
          ∃ k : ℤ, c + 14 * γ < s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < c + 90 - 14 * γ := by
      let ψ₀ := c + 15 * γ
      let ψ₁ := c + 180 + G₀ - 15 * γ
      let ψ₂ := ψ₁ + 80
      let ψ₃ := ψ₀ + 280
      have h4 := four_ray_gap_and_missed (ψ₀ := ψ₀) (ψ₁ := ψ₁) (ψ₂ := ψ₂) (ψ₃ := ψ₃)
        (by dsimp [ψ₀, ψ₁, γ] at *; linarith) (by dsimp [ψ₂]; linarith)
        (by dsimp [ψ₀, ψ₁, ψ₂, ψ₃, γ, β] at *; linarith) (by dsimp [ψ₃]; linarith)
      refine ⟨_, ⟨h4.1, h4.2.1, ?_⟩, ?_⟩
      · apply hillum_of_hits
        · exact ⟨unitVecDeg ψ₀, by simp, ψ₀, ⟨by dsimp [ψ₀]; linarith, by dsimp [ψ₀, γ, β] at *; linarith⟩, rfl⟩
        · exact ⟨unitVecDeg ψ₁, by simp, ψ₁, ⟨by dsimp [ψ₁, γ, β] at *; linarith, by dsimp [ψ₁]; linarith⟩, rfl⟩
        · exact ⟨unitVecDeg ψ₀, by simp, ψ₀, ⟨by dsimp [ψ₀, γ, β] at *; linarith, by dsimp [ψ₀, γ] at *; linarith⟩, rfl⟩
        · intro a' b' h1 _ h2 hlen'
          have hb_hi : b' + 90 < ψ₀ + 360 := by dsimp [ψ₀, c, d₁, γ, β] at *; linarith
          have ha_lo : ψ₁ < a' + 270 := by dsimp [ψ₁, c, G₀, d₂, γ, β] at *; linarith
          have hwidth : 80 < (a' + 270) - (b' + 90) := by dsimp [β] at *; linarith
          by_cases c1 : b' + 90 < ψ₁
          · exact ⟨unitVecDeg ψ₁, by simp, ψ₁, ⟨c1, by linarith⟩, rfl⟩
          by_cases c2 : b' + 90 < ψ₂
          · exact ⟨unitVecDeg ψ₂, by simp, ψ₂, ⟨c2, by dsimp [ψ₂]; linarith⟩, rfl⟩
          by_cases c3 : b' + 90 < ψ₃
          · exact ⟨unitVecDeg ψ₃, by simp, ψ₃, ⟨c3, by dsimp [ψ₀, ψ₁, ψ₂, ψ₃, γ, β] at *; linarith⟩, rfl⟩
          · exact ⟨unitVecDeg ψ₀, by simp, ψ₀ + 360, ⟨hb_hi, by dsimp [ψ₃] at *; linarith⟩,
              (unitVecDeg_periodic ψ₀).symm⟩
      · intro s hs
        obtain ⟨k, hk1, hk2⟩ := h4.2.2.2 η (by dsimp [ψ₂, η, β] at *; linarith)
          (by dsimp [ψ₀, ψ₁, ψ₂, ψ₃, γ, β, η] at *; linarith) (by dsimp [ψ₃, η, β] at *; linarith) s hs
        exact ⟨k, by dsimp [ψ₀, γ] at *; linarith, by dsimp [ψ₁, γ, β, η] at *; linarith⟩
    -- Option B: missed starts in `(c + 270 - 3γ, c + 270 + 2γ)`
    have hOptB : ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
        ∀ s : ℝ, IsMissedStartGain L η s →
          ∃ k : ℤ, c + 270 - 3 * γ < s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < c + 270 + 2 * γ := by
      have h4 := four_ray_gap_and_missed
        (ψ₀ := c + 270 - 2 * γ) (ψ₁ := c + 360 + γ) (ψ₂ := c + 450 + γ - β) (ψ₃ := c + 540 + G₀ - γ)
        (by dsimp [γ]; linarith) (by dsimp [β]; linarith)
        (by dsimp [γ, β] at *; linarith) (by dsimp [γ, β] at *; linarith)
      refine ⟨_, ⟨h4.1, h4.2.1, ?_⟩, ?_⟩
      · apply hillum_of_hits
        · exact ⟨unitVecDeg (c + 360 + γ), by simp, c + γ,
            ⟨by linarith, by dsimp [γ, β] at *; linarith⟩, by
            have := unitVecDeg_periodic (c + γ); convert this using 1; ring⟩
        · exact ⟨unitVecDeg (c + 540 + G₀ - γ), by simp, c + 180 + G₀ - γ,
            ⟨by dsimp [γ, β] at *; linarith, by linarith⟩, by
            have := unitVecDeg_periodic (c + 180 + G₀ - γ); convert this using 1; ring⟩
        · exact ⟨unitVecDeg (c + 360 + γ), by simp, c + γ,
            ⟨by dsimp [γ, β] at *; linarith, by dsimp [γ] at *; linarith⟩, by
            have := unitVecDeg_periodic (c + γ); convert this using 1; ring⟩
        · exact hsingle_big _ (c + 270 - 2 * γ) (by simp) (by dsimp [γ, β] at *; linarith)
            (by dsimp [γ, β] at *; linarith)
      · intro s hs
        obtain ⟨k, hk1, hk2⟩ := h4.2.2.2 η (by dsimp [η, β] at *; linarith)
          (by dsimp [η, γ, β] at *; linarith) (by dsimp [η, γ, β] at *; linarith) s hs
        exact ⟨k, by dsimp [γ] at *; linarith, by dsimp [γ, η, β] at *; linarith⟩
    -- Option C: missed starts in `(c + 180 - 2γ, c + 180 + 3γ)`
    have hOptC : ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
        ∀ s : ℝ, IsMissedStartGain L η s →
          ∃ k : ℤ, c + 180 - 2 * γ < s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < c + 180 + 3 * γ := by
      have h4 := four_ray_gap_and_missed
        (ψ₀ := c + 180 + G₀ - γ) (ψ₁ := c + 270 + 2 * γ) (ψ₂ := c + 360 + γ) (ψ₃ := c + 450 + γ - β)
        (by dsimp [γ, β] at *; linarith) (by dsimp [γ] at *; linarith)
        (by dsimp [β] at *; linarith) (by dsimp [γ, β] at *; linarith)
      refine ⟨_, ⟨h4.1, h4.2.1, ?_⟩, ?_⟩
      · apply hillum_of_hits
        · exact ⟨unitVecDeg (c + 360 + γ), by simp, c + γ,
            ⟨by linarith, by dsimp [γ, β] at *; linarith⟩, by
            have := unitVecDeg_periodic (c + γ); convert this using 1; ring⟩
        · exact ⟨unitVecDeg (c + 180 + G₀ - γ), by simp, c + 180 + G₀ - γ,
            ⟨by dsimp [γ, β] at *; linarith, by linarith⟩, rfl⟩
        · exact ⟨unitVecDeg (c + 360 + γ), by simp, c + γ,
            ⟨by dsimp [γ, β] at *; linarith, by dsimp [γ] at *; linarith⟩, by
            have := unitVecDeg_periodic (c + γ); convert this using 1; ring⟩
        · exact hsingle_big _ (c + 270 + 2 * γ) (by simp) (by dsimp [γ, β] at *; linarith)
            (by dsimp [γ, β] at *; linarith)
      · intro s hs
        obtain ⟨k, hk1, hk2⟩ := h4.2.2.2 η (by dsimp [η, γ, β] at *; linarith)
          (by dsimp [η, β] at *; linarith) (by dsimp [η, γ, β] at *; linarith) s hs
        exact ⟨k, by dsimp [γ, β] at *; linarith, by dsimp [γ, η, β] at *; linarith⟩
    intro b
    let q : ℤ := ⌊(b - c) / 360⌋
    let b' := b - 360 * (q : ℝ)
    have hb'0 : c ≤ b' := by have := Int.floor_le ((b - c) / 360); dsimp [b', q]; linarith
    have hb'1 : b' < c + 360 := by have := Int.lt_floor_add_one ((b - c) / 360); dsimp [b', q]; linarith
    by_cases h1 : b' < c + 14 * γ
    · obtain ⟨L, hL, hLm⟩ := hOptA
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (k + q) (by dsimp [b', γ] at *; push_cast; linarith)
        (by dsimp [b', γ] at *; push_cast; linarith)
    by_cases h2 : b' < c + 180 - 2 * γ
    · obtain ⟨L, hL, hLm⟩ := hOptC
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (k + q) (by dsimp [b', γ] at *; push_cast; linarith)
        (by dsimp [b', γ] at *; push_cast; linarith)
    by_cases h3 : b' < c + 270 - 3 * γ
    · obtain ⟨L, hL, hLm⟩ := hOptB
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (k + q) (by dsimp [b', γ] at *; push_cast; linarith)
        (by dsimp [b', γ] at *; push_cast; linarith)
    · obtain ⟨L, hL, hLm⟩ := hOptA
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo (k + q + 1) (by dsimp [b', γ] at *; push_cast; linarith)
        (by dsimp [b', γ] at *; push_cast; linarith)

private lemma exists_pair_avoiding_mod90 {β b L R : ℝ}
    (hβ : 0 < β) (hβ1 : β < 1) (hLR : 4 * β < R - L) :
    ∃ a : ℝ, L < a ∧ a < R ∧
      ∀ m : ℤ, ¬ (b - 2 * β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ b + 3 * β / 4) := by
  let x₁ := L + β / 10
  let x₂ := L + 7 * β / 2
  by_cases h1 : ∀ m : ℤ, ¬ (b - 2 * β ≤ x₁ + 90 * (m : ℝ) ∧ x₁ + 90 * (m : ℝ) ≤ b + 3 * β / 4)
  · exact ⟨x₁, by dsimp [x₁]; linarith, by dsimp [x₁]; linarith, h1⟩
  by_cases h2 : ∀ m : ℤ, ¬ (b - 2 * β ≤ x₂ + 90 * (m : ℝ) ∧ x₂ + 90 * (m : ℝ) ≤ b + 3 * β / 4)
  · exact ⟨x₂, by dsimp [x₂]; linarith, by dsimp [x₂]; linarith, h2⟩
  push Not at h1 h2
  obtain ⟨m₁, hm11, hm12⟩ := h1
  obtain ⟨m₂, hm21, hm22⟩ := h2
  have hdiff : |(x₂ - x₁) + 90 * ((m₂ - m₁ : ℤ) : ℝ)| ≤ 11 * β / 4 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  have hx : x₂ - x₁ = 34 * β / 10 := by dsimp [x₁, x₂]; ring
  by_cases hm : m₂ = m₁
  · rw [hm, sub_self, hx] at hdiff; push_cast at hdiff; rw [mul_zero, add_zero, abs_of_pos (by linarith)] at hdiff
    linarith
  · have hne0 : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hm
    have h1Z : (1 : ℤ) ≤ |m₂ - m₁| := Int.one_le_abs hne0
    have h1R : (1 : ℝ) ≤ |((m₂ - m₁ : ℤ) : ℝ)| := by exact_mod_cast h1Z
    have h90 : 90 ≤ |90 * ((m₂ - m₁ : ℤ) : ℝ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 90)]; linarith
    have htri := abs_add_le ((x₂ - x₁) + 90 * ((m₂ - m₁ : ℤ) : ℝ)) (-(x₂ - x₁))
    rw [add_neg_cancel_comm, abs_neg, hx] at htri
    rw [abs_of_pos (by linarith : 0 < 34 * β / 10)] at htri
    rw [hx] at hdiff
    linarith

private lemma exists_three_junction_avoiding_mod90 {A0 A1 W0 G0 β b : ℝ}
    (hA1 : A1 = A0 + 90 + W0 + G0) (hβ : 0 < β)
    (hlo : 10 * β ≤ W0 + G0) (hhi : W0 + G0 ≤ 90 - 20 * β) :
    (∃ m : ℤ, b + 3 * β < A0 + 90 * (m : ℝ) ∧ A0 + 90 * (m : ℝ) < b + 90 - 3 * β) ∨
    (∃ m : ℤ, b + 3 * β < A1 + 90 * (m : ℝ) ∧ A1 + 90 * (m : ℝ) < b + 90 - 3 * β) := by
  let m₀ : ℤ := -⌊(A0 - (b - 3 * β)) / 90⌋
  let x₀ := A0 + 90 * (m₀ : ℝ)
  have hx0_lo : b - 3 * β ≤ x₀ := by
    have := Int.floor_le ((A0 - (b - 3 * β)) / 90); dsimp [x₀, m₀]; push_cast; linarith
  have hx0_hi : x₀ < b + 90 - 3 * β := by
    have := Int.lt_floor_add_one ((A0 - (b - 3 * β)) / 90); dsimp [x₀, m₀]; push_cast; linarith
  by_cases hc : b + 3 * β < x₀
  · left; exact ⟨m₀, hc, hx0_hi⟩
  · right; exact ⟨m₀ - 1, by dsimp [x₀] at *; push_cast; linarith, by dsimp [x₀] at *; push_cast; linarith⟩

set_option maxHeartbeats 1600000 in
private lemma classify_body_for_two_bands {φ : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90)
    {C : Set (Euc 2)} (hC : IsConvexBody C) (hmin : HasMinLightAngle C φ) :
    let p := min φ 30
    let η := p / 800
    (∀ b : ℝ, ServedIn C η (periodicBand b (180 - p / 2))) ∧
    ((∃ w₀ : ℝ, ∃ L : Finset (Euc 2), L.Nonempty ∧ L.card ≤ 3 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
        IlluminatesSet C L (frontier C) ∧
        ∀ s : ℝ, IsMissedStartGain L η s → s ∈ periodicBand w₀ (180 + p / 2)) ∨
      (∀ b : ℝ, ServedIn C η (periodicBand180 b (90 - 4 * η)))) := by
  intro p η
  have hp : 0 < p := lt_min hφ (by norm_num)
  have hp30 : p ≤ 30 := min_le_right _ _
  have hpφ : p ≤ φ := min_le_left _ _
  have hmin_p : HasMinLightAngle C p := min_angle_mono hmin hpφ
  let β := p / 200
  have hβ : 0 < β := by dsimp [β]; linarith
  have hβ1 : β < 1 := by dsimp [β]; linarith
  have hη_eq : η = β / 4 := by dsimp [η, β]; ring
  have harc : ∀ z : ↥(frontier C), ∃ ab : ℝ × ℝ,
      ab.1 ≤ ab.2 ∧ ab.2 - ab.1 ≤ 180 - p ∧
      (∀ θ ∈ Set.Icc ab.1 ab.2, IsUnitNormal C z.1 θ) ∧
      openArcDeg (ab.2 + 90) (180 - (ab.2 - ab.1)) ⊆ {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u z.1} := by
    intro z
    obtain ⟨a, b', hab, hlen, _, _, hbet, hill⟩ :=
      exists_normal_arc_of_minLightAngle hC hp (by linarith) hmin_p z.2
    exact ⟨(a, b'), hab, hlen, hbet, hill⟩
  choose ab hab_le hab_len hab_bet hab_ill using harc
  have hab_a : ∀ z, IsUnitNormal C z.1 (ab z).1 := fun z => hab_bet z _ ⟨le_rfl, hab_le z⟩
  have hab_b : ∀ z, IsUnitNormal C z.1 (ab z).2 := fun z => hab_bet z _ ⟨hab_le z, le_rfl⟩
  let aZ : ↥(frontier C) → ℝ := fun z => (ab z).1
  let bZ : ↥(frontier C) → ℝ := fun z => (ab z).2
  let lZ : ↥(frontier C) → ℝ := fun z => bZ z - aZ z
  let recSet : Set ↥(frontier C) := {z | 90 - 2 * β ≤ lZ z}
  have hrec_card : ∀ F : Finset ↥(frontier C), (F : Set ↥(frontier C)) ⊆ recSet → F.card ≤ 4 := by
    intro F hF
    have hsum := sum_le_of_disjoint_openArcs F aZ lZ
      (fun z hz => ⟨by have := hF hz; dsimp [recSet] at this; linarith,
        by have := hab_len z; dsimp [lZ, aZ, bZ]; linarith⟩)
      (fun z₁ hz₁ z₂ hz₂ hne => by
        have h1 : 90 - 2 * β ≤ lZ z₁ := hF hz₁
        have h2 : 90 - 2 * β ≤ lZ z₂ := hF hz₂
        exact open_normal_arcs_disjoint (hC.frontier_subset z₁.2) (hC.frontier_subset z₂.2)
          (fun h => hne (Subtype.ext h))
          (by dsimp [lZ, aZ, bZ] at h1; linarith) (by have := hab_len z₁; dsimp [aZ, bZ]; linarith)
          (by dsimp [lZ, aZ, bZ] at h2; linarith) (by have := hab_len z₂; dsimp [aZ, bZ]; linarith)
          (hab_a z₁) (hab_b z₁) (hab_a z₂) (hab_b z₂))
    by_contra! hgt
    have hge : (F.card : ℝ) * (90 - 2 * β) ≤ ∑ z ∈ F, lZ z := by
      have hconst : ∑ _z ∈ F, (90 - 2 * β) = (F.card : ℝ) * (90 - 2 * β) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hconst]
      exact Finset.sum_le_sum fun z hz => hF hz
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
  -- Helper: build a 4-ray list centered at any free cross angle `a'`
  have hfree_at : ∀ a' : ℝ,
      (∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a' + 90 * (m : ℝ) ∧ a' + 90 * (m : ℝ) ≤ bZ z - 90 + β)) →
      ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧
        ∀ s : ℝ, IsMissedStartGain L η s →
          ∃ k : ℤ, a' - 3 * β / 4 ≤ s + 360 * (k : ℝ) ∧ s + 360 * (k : ℝ) < a' + β := by
    intro a' hav'
    have hfour := four_ray_gap_and_missed
      (ψ₀ := a' - 3 * β / 4) (ψ₁ := a' + 90 + 3 * β / 4) (ψ₂ := a' + 180 + β / 4) (ψ₃ := a' + 270 - β / 4)
      (by linarith) (by linarith) (by linarith) (by linarith)
    refine ⟨_, ⟨hfour.1, hfour.2.1, ?_⟩, ?_⟩
    · intro x hx
      let z : ↥(frontier C) := ⟨x, hx⟩
      by_cases hz : z ∈ recFin
      · let δ : Fin 4 → ℝ := ![-3 * β / 4, 3 * β / 4, β / 4, -β / 4]
        have hδ : ∀ j : Fin 4, |δ j| < β := by
          intro j; fin_cases j
          · change |-3 * β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |3 * β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |β / 4| < β; rw [abs_lt]; constructor <;> linarith
          · change |-β / 4| < β; rw [abs_lt]; constructor <;> linarith
        obtain ⟨j, hj⟩ := cross_hits_recorded_of_avoids (by have := hab_len z; dsimp [aZ, bZ]; linarith)
          hβ (hav' z hz) hδ
        have hmem : unitVecDeg (a' + 90 * (j : ℝ) + δ j) ∈
            ({unitVecDeg (a' - 3 * β / 4), unitVecDeg (a' + 90 + 3 * β / 4),
              unitVecDeg (a' + 180 + β / 4), unitVecDeg (a' + 270 - β / 4)} : Finset (Euc 2)) := by
          fin_cases j <;> simp [δ] <;> ring_nf <;> simp
        exact ⟨_, hmem, (hab_ill z hj).2⟩
      · have hlt : lZ z < 90 - 2 * β := by
          have := mt (hrec_mem z).mpr hz; push Not at this; exact this
        obtain ⟨v, hvL, hvarc⟩ := hfour.2.2.1 (90 + 2 * β)
          (by linarith) (by linarith) (by linarith) (by linarith) (bZ z + 90)
        exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
    · intro s hs
      obtain ⟨k, hk1, hk2⟩ := hfour.2.2.2 η (by rw [hη_eq]; linarith) (by rw [hη_eq]; linarith)
        (by rw [hη_eq]; linarith) s hs
      exact ⟨k, hk1, by rw [hη_eq] at hk2; linarith⟩
  -- Helper: from a free cross avoiding `[b - 2β, b + 3β/4]` mod 90 (for all `b`), get BOTH (1) and (2)
  have hfree_both :
      (∀ b : ℝ, ∃ a : ℝ,
        (∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β)) ∧
        (∀ m : ℤ, ¬ (b - 2 * β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ b + 3 * β / 4))) →
      (∀ b : ℝ, ServedIn C η (periodicBand b (180 - p / 2))) ∧
      ((∃ w₀ : ℝ, ∃ L : Finset (Euc 2), L.Nonempty ∧ L.card ≤ 3 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
          IlluminatesSet C L (frontier C) ∧
          ∀ s : ℝ, IsMissedStartGain L η s → s ∈ periodicBand w₀ (180 + p / 2)) ∨
        (∀ b : ℝ, ServedIn C η (periodicBand180 b (90 - 4 * η)))) := by
    intro hall
    constructor
    · intro b
      obtain ⟨a, hav, _⟩ := hall b
      obtain ⟨m₀, hm₀1, hm₀2⟩ := exists_shift_mod90_in_Ioo
        (b := b + 4 * β) (L := 180 - p / 2 - 8 * β) (a := a) (by dsimp [β]; linarith)
      obtain ⟨L, hL, hLm⟩ := hfree_at (a + 90 * (m₀ : ℝ)) (fun z hz m h => by
        apply hav z hz (m₀ + m); push_cast; constructor <;> linarith [h.1, h.2])
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand_mem_of_Ioo k (by linarith) (by linarith)
    · right; intro b
      obtain ⟨a, hav, havb⟩ := hall b
      let m₀ : ℤ := -⌊(a - (b + 3 * β / 4)) / 90⌋
      let a' := a + 90 * (m₀ : ℝ)
      have ha'lo : b + 3 * β / 4 ≤ a' := by
        have := Int.floor_le ((a - (b + 3 * β / 4)) / 90); dsimp [a', m₀]; push_cast; linarith
      have ha'hi : a' < b + 90 + 3 * β / 4 := by
        have := Int.lt_floor_add_one ((a - (b + 3 * β / 4)) / 90); dsimp [a', m₀]; push_cast; linarith
      have ha'strict1 : b + 3 * β / 4 < a' := by
        rcases ha'lo.eq_or_lt with h | h
        · exfalso; exact havb m₀ ⟨by dsimp [a'] at h; linarith, by dsimp [a'] at h; linarith⟩
        · exact h
      have ha'strict2 : a' < b + 90 - 2 * β := by
        by_contra! hge
        exact havb (m₀ - 1) ⟨by dsimp [a'] at hge; push_cast; linarith,
          by dsimp [a'] at ha'hi; push_cast; linarith⟩
      obtain ⟨L, hL, hLm⟩ := hfree_at a' (fun z hz m h => by
        apply hav z hz (m₀ + m); push_cast; dsimp [a'] at h; constructor <;> linarith [h.1, h.2])
      refine ⟨L, hL, fun s hs => ?_⟩
      obtain ⟨k, hk1, hk2⟩ := hLm s hs
      exact periodicBand180_mem_of_Ioo (2 * k) (by push_cast; linarith) (by rw [hη_eq]; push_cast; linarith)
  -- Sort `recFin`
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
  let w' : Fin recFin.card → ℝ := fun i => lZ (e i).1 - 90
  have hw'_lo : ∀ i, -2 * β ≤ w' i := fun i => by
    have := (hrec_mem (e i).1).mp (e i).2; dsimp [w']; linarith
  have hw'_hi : ∀ i, w' i ≤ 90 - p := fun i => by
    have := hab_len (e i).1; dsimp [w', lZ, aZ, bZ]; linarith
  -- Helper: avoiding `a' i` mod 90 implies avoiding `aZ z` mod 90 for all `z ∈ recFin`
  have hav_of_sorted : ∀ a : ℝ,
      (∀ i : Fin recFin.card, ∀ m : ℤ, ¬ (a' i - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ a' i + w' i + β)) →
      ∀ z ∈ recFin, ∀ m : ℤ, ¬ (aZ z - β ≤ a + 90 * (m : ℝ) ∧ a + 90 * (m : ℝ) ≤ bZ z - 90 + β) := by
    intro a hav z hz m ⟨h1, h2⟩
    let i := e.symm ⟨z, hz⟩
    have hei : (e i).1 = z := by simp [i]
    obtain ⟨q, hq⟩ := hq_ex i
    apply hav i (m + 4 * q)
    rw [hq]; dsimp [w', lZ, aZ, bZ]; rw [hei]; push_cast; constructor <;> linarith
  -- Helper: if `∑ (w' i + 2β) + 11β/4 < 90`, `hfree_both` applies immediately!
  have hfree_of_sum : (∑ i : Fin recFin.card, (w' i + 2 * β)) + 11 * β / 4 < 90 →
      (∀ b : ℝ, ServedIn C η (periodicBand b (180 - p / 2))) ∧
      ((∃ w₀ : ℝ, ∃ L : Finset (Euc 2), L.Nonempty ∧ L.card ≤ 3 ∧ (∀ v ∈ L, ‖v‖ = 1) ∧
          IlluminatesSet C L (frontier C) ∧
          ∀ s : ℝ, IsMissedStartGain L η s → s ∈ periodicBand w₀ (180 + p / 2)) ∨
        (∀ b : ℝ, ServedIn C η (periodicBand180 b (90 - 4 * η)))) := by
    intro hsum_lt
    apply hfree_both
    intro b
    let cF : Fin (recFin.card + 1) → ℝ := fun j =>
      if h : j.val < recFin.card then a' ⟨j.val, h⟩ - β else b - 2 * β
    let lF : Fin (recFin.card + 1) → ℝ := fun j =>
      if h : j.val < recFin.card then w' ⟨j.val, h⟩ + 2 * β else 11 * β / 4
    have hsum_F : (∑ j : Fin (recFin.card + 1), max 0 (lF j)) < 90 := by
      rw [Fin.sum_univ_castSucc]
      have h1 : (∑ j : Fin recFin.card, max 0 (lF j.castSucc)) = ∑ i : Fin recFin.card, (w' i + 2 * β) := by
        apply Finset.sum_congr rfl; intro i _
        simp only [lF, Fin.val_castSucc, i.isLt, ↓reduceDIte]
        exact max_eq_right (by linarith [hw'_lo i])
      have h2 : max 0 (lF (Fin.last recFin.card)) = 11 * β / 4 := by
        simp only [lF, Fin.val_last, lt_irrefl, ↓reduceDIte]
        exact max_eq_right (by linarith)
      rw [h1, h2]; exact hsum_lt
    obtain ⟨a, hav⟩ := exists_avoiding_mod90 cF lF hsum_F
    refine ⟨a, hav_of_sorted a (fun i m ⟨h1, h2⟩ => ?_), fun m ⟨h1, h2⟩ => ?_⟩
    · have h := hav i.castSucc m
      simp only [cF, lF, Fin.val_castSucc, i.isLt, ↓reduceDIte] at h
      exact h ⟨h1, by linarith⟩
    · have h := hav (Fin.last recFin.card) m
      simp only [cF, lF, Fin.val_last, lt_irrefl, ↓reduceDIte] at h
      exact h ⟨h1, by linarith⟩
  -- Helper: shifted normal-arc data for `e i`
  have hnorm_e : ∀ i : Fin recFin.card,
      a' i < a' i + 90 + w' i ∧ (a' i + 90 + w' i) - a' i ≤ 180 - p ∧
      IsUnitNormal C (e i).1.1 (a' i) ∧ IsUnitNormal C (e i).1.1 (a' i + 90 + w' i) ∧
      openArcDeg ((a' i + 90 + w' i) + 90) (180 - ((a' i + 90 + w' i) - a' i)) ⊆
        {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u (e i).1.1} := by
    intro i
    obtain ⟨q, hq⟩ := hq_ex i
    have hvec1 : unitVecDeg (a' i) = unitVecDeg (aZ (e i).1) := by
      rw [hq, mul_comm 360 (q : ℝ)]; exact periodic_ray _ q
    have hvec2 : unitVecDeg (a' i + 90 + w' i) = unitVecDeg (bZ (e i).1) := by
      have heq : a' i + 90 + w' i = bZ (e i).1 + (q : ℝ) * 360 := by
        rw [hq]; dsimp [w', lZ, aZ, bZ]; ring
      rw [heq]; exact periodic_ray _ q
    have harc_eq : openArcDeg ((a' i + 90 + w' i) + 90) (180 - ((a' i + 90 + w' i) - a' i)) =
        openArcDeg (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) := by
      have := openArcDeg_shift (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) q
      convert this using 1; rw [hq]; dsimp [w', lZ, aZ, bZ]; ring
    refine ⟨by linarith [hw'_lo i], by linarith [hw'_hi i],
      fun y hy => by rw [hvec1]; exact hab_a (e i).1 y hy,
      fun y hy => by rw [hvec2]; exact hab_b (e i).1 y hy,
      by rw [harc_eq]; exact hab_ill (e i).1⟩
  have hnorm_e_360 : ∀ i : Fin recFin.card,
      a' i + 360 < a' i + 360 + 90 + w' i ∧ (a' i + 360 + 90 + w' i) - (a' i + 360) ≤ 180 - p ∧
      IsUnitNormal C (e i).1.1 (a' i + 360) ∧ IsUnitNormal C (e i).1.1 (a' i + 360 + 90 + w' i) ∧
      openArcDeg ((a' i + 360 + 90 + w' i) + 90) (180 - ((a' i + 360 + 90 + w' i) - (a' i + 360))) ⊆
        {u : Euc 2 | ‖u‖ = 1 ∧ Illuminates C u (e i).1.1} := by
    intro i
    obtain ⟨h1, h2, h3, h4, h5⟩ := hnorm_e i
    refine ⟨by linarith, by linarith,
      fun y hy => by rw [unitVecDeg_periodic]; exact h3 y hy,
      fun y hy => by
        rw [show a' i + 360 + 90 + w' i = (a' i + 90 + w' i) + 360 by ring, unitVecDeg_periodic]
        exact h4 y hy,
      by
        have hsh : openArcDeg ((a' i + 360 + 90 + w' i) + 90)
            (180 - ((a' i + 360 + 90 + w' i) - (a' i + 360))) =
            openArcDeg ((a' i + 90 + w' i) + 90) (180 - ((a' i + 90 + w' i) - a' i)) := by
          have := openArcDeg_shift ((a' i + 90 + w' i) + 90) (180 - ((a' i + 90 + w' i) - a' i)) 1
          convert this using 1; push_cast; ring
        rw [hsh]; exact h5⟩
  -- Split on `recFin.card ∈ {0, 1, 2, 3, 4}`
  rcases (show recFin.card = 0 ∨ recFin.card = 1 ∨ recFin.card = 2 ∨ recFin.card = 3 ∨ recFin.card = 4
      by omega) with hc0 | hc1 | hc2 | hc3 | hc4
  · apply hfree_of_sum
    have h0 : (∑ i : Fin recFin.card, (w' i + 2 * β)) = 0 :=
      Finset.sum_eq_zero fun i _ => (Nat.not_lt_zero i.val (hc0 ▸ i.isLt)).elim
    rw [h0]; linarith
  · apply hfree_of_sum
    have hle : (∑ i : Fin recFin.card, (w' i + 2 * β)) ≤ 90 - p + 2 * β := by
      calc _ ≤ ∑ _i : Fin recFin.card, (90 - p + 2 * β) := Finset.sum_le_sum fun i _ => by linarith [hw'_hi i]
        _ = (recFin.card : ℝ) * (90 - p + 2 * β) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = 90 - p + 2 * β := by rw [hc1]; norm_num
    dsimp [β] at *; linarith
  · -- `k = 2`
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
    let A0 := a' i0; let A1 := a' i1
    let W0 := w' i0; let W1 := w' i1
    let G0 := A1 - (A0 + 90 + W0)
    let G1 := (A0 + 360) - (A1 + 90 + W1)
    have hG0 : 0 ≤ G0 := by
      have := hord.1 i0 (by dsimp [i0]; omega); dsimp [G0, A0, A1, W0, i0, i1] at *; linarith
    have hG1 : 0 ≤ G1 := by
      have := hord.2.1; dsimp [G1, A1, A0, W1]
      have hi1 : (⟨recFin.card - 1, by omega⟩ : Fin recFin.card) = i1 := by ext; dsimp [i1]; omega
      have hi0 : (⟨0, by omega⟩ : Fin recFin.card) = i0 := rfl
      rw [hi1, hi0] at this; linarith
    have h2_idx : ∀ i : Fin recFin.card, i = i0 ∨ i = i1 := by
      intro i; have := i.isLt
      rcases (show i.val = 0 ∨ i.val = 1 by omega) with h | h
      · left; ext; exact h
      · right; ext; exact h
    have hsum2 : (∑ i : Fin recFin.card, (w' i + 2 * β)) = W0 + W1 + 4 * β := by
      have huniv : (Finset.univ : Finset (Fin recFin.card)) = {i0, i1} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h2_idx i
      rw [huniv, Finset.sum_pair (by simp [i0, i1, Fin.ext_iff])]; dsimp [W0, W1]; ring
    by_cases hsmallW : W0 + W1 < 90 - 10 * β
    · apply hfree_of_sum; rw [hsum2]; linarith
    push Not at hsmallW
    by_cases hwideG : 6 * β < G0 ∧ 6 * β < G1
    · -- Wide gaps: middle gap `(L_gap, R_gap)` has width `> 4β`
      apply hfree_both
      intro b
      let L_gap := max (A0 + W0 + β) (A0 + 90 - G1 + β)
      let R_gap := min (A0 + 90 - β) (A0 + W0 + G0 - β)
      have hW0_hi : W0 ≤ 90 - p := hw'_hi i0
      have hW1_hi : W1 ≤ 90 - p := hw'_hi i1
      have hWG_sum : W0 + W1 + G0 + G1 = 180 := by dsimp [G0, G1]; ring
      have hLR : 4 * β < R_gap - L_gap := by
        have h1 : A0 + W0 + β + 4 * β < A0 + 90 - β := by dsimp [β] at *; linarith
        have h2 : A0 + W0 + β + 4 * β < A0 + W0 + G0 - β := by linarith [hwideG.1]
        have h3 : A0 + 90 - G1 + β + 4 * β < A0 + 90 - β := by linarith [hwideG.2]
        have h4 : A0 + 90 - G1 + β + 4 * β < A0 + W0 + G0 - β := by dsimp [β] at *; linarith
        have hm : L_gap + 4 * β < R_gap := by
          dsimp [L_gap, R_gap]
          apply lt_min
          · rcases le_total (A0 + W0 + β) (A0 + 90 - G1 + β) with h | h
            · rw [max_eq_right h]; exact h3
            · rw [max_eq_left h]; exact h1
          · rcases le_total (A0 + W0 + β) (A0 + 90 - G1 + β) with h | h
            · rw [max_eq_right h]; exact h4
            · rw [max_eq_left h]; exact h2
        linarith
      obtain ⟨a, ha1, ha2, havb⟩ := exists_pair_avoiding_mod90 hβ hβ1 hLR
      refine ⟨a, hav_of_sorted a (fun i m ⟨hm1, hm2⟩ => ?_), havb⟩
      have hL1 : A0 + W0 + β < a := (le_max_left _ _).trans_lt ha1
      have hL2 : A0 + 90 - G1 + β < a := (le_max_right _ _).trans_lt ha1
      have hR1 : a < A0 + 90 - β := ha2.trans_le (min_le_left _ _)
      have hR2 : a < A0 + W0 + G0 - β := ha2.trans_le (min_le_right _ _)
      rcases h2_idx i with rfl | rfl
      · change A0 - β ≤ a + 90 * (m : ℝ) at hm1
        change a + 90 * (m : ℝ) ≤ A0 + W0 + β at hm2
        have h1 : (-1 : ℝ) < (m : ℝ) := by linarith
        have h2 : (m : ℝ) < 0 := by linarith
        have h1Z : (-1 : ℤ) < m := by exact_mod_cast h1
        have h2Z : m < (0 : ℤ) := by exact_mod_cast h2
        omega
      · change A1 - β ≤ a + 90 * (m : ℝ) at hm1
        change a + 90 * (m : ℝ) ≤ A1 + W1 + β at hm2
        have h1 : (1 : ℝ) < (m : ℝ) := by dsimp [G0] at hR2; linarith
        have h2 : (m : ℝ) < 2 := by dsimp [G1] at hL2; linarith
        have h1Z : (1 : ℤ) < m := by exact_mod_cast h1
        have h2Z : m < (2 : ℤ) := by exact_mod_cast h2
        omega
    · -- Touching pair: `G0 ≤ 6β ∨ G1 ≤ 6β`
      have hrest_2 : ∀ z : ↥(frontier C), z ≠ (e i0).1 → z ≠ (e i1).1 → (ab z).2 - (ab z).1 ≤ 90 + 10 * β := by
        intro z hnz0 hnz1
        have hnot : z ∉ recFin := by
          intro hz
          let j := e.symm ⟨z, hz⟩
          have hej : (e j).1 = z := by simp [j]
          rcases h2_idx j with h | h
          · exact hnz0 (by rw [← hej, h])
          · exact hnz1 (by rw [← hej, h])
        have hlt : lZ z < 90 - 2 * β := by have := mt (hrec_mem z).mpr hnot; push Not at this; exact this
        dsimp [lZ, aZ, bZ] at hlt; linarith
      have htouch : G0 ≤ 6 * β ∨ G1 ≤ 6 * β := by
        by_contra! h; exact hwideG h
      rcases htouch with hG0le | hG1le
      · obtain ⟨h01, h02, h03, h04, h05⟩ := hnorm_e i0
        obtain ⟨h11, h12, h13, h14, h15⟩ := hnorm_e i1
        have hres := two_touching_large_arcs_F2a_and_F1 hC hp hp30 ab hab_le hab_bet hab_ill
          h01 h02 h03 h04 h05 h11 h12 h13 h14 h15
          (by dsimp [G0, A0, A1, W0] at hG0; linarith)
          (by dsimp [G0, A0, A1, W0, β] at hG0le ⊢; linarith)
          (by dsimp [G1, A0, A1, W1] at hG1; linarith)
          (by dsimp [A0, A1, W0, W1, β] at hsmallW ⊢; linarith)
          hrest_2
        exact ⟨hres.2, Or.inl hres.1⟩
      · obtain ⟨h11, h12, h13, h14, h15⟩ := hnorm_e i1
        obtain ⟨h01, h02, h03, h04, h05⟩ := hnorm_e_360 i0
        have hres := two_touching_large_arcs_F2a_and_F1 hC hp hp30 ab hab_le hab_bet hab_ill
          h11 h12 h13 h14 h15 h01 h02 h03 h04 h05
          (by dsimp [G1, A0, A1, W1] at hG1; linarith)
          (by dsimp [G1, A0, A1, W1, β] at hG1le ⊢; linarith)
          (by dsimp [G0, A0, A1, W0] at hG0; linarith)
          (by dsimp [A0, A1, W0, W1, β] at hsmallW ⊢; linarith)
          (fun z h1 h2 => hrest_2 z h2 h1)
        exact ⟨hres.2, Or.inl hres.1⟩
  · -- `k = 3`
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
    have hsum3 : (∑ i : Fin recFin.card, (w' i + 2 * β)) = W0 + W1 + W2 + 6 * β := by
      have huniv : (Finset.univ : Finset (Fin recFin.card)) = {i0, i1, i2} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact h3_idx i
      rw [huniv, Finset.sum_insert (by simp [i0, i1, i2, Fin.ext_iff]),
        Finset.sum_insert (by simp [i1, i2, Fin.ext_iff]), Finset.sum_singleton]
      dsimp [W0, W1, W2]; ring
    by_cases hGbig : 9 * β < G0 + G1 + G2
    · apply hfree_of_sum; rw [hsum3]; linarith
    push Not at hGbig
    have hW0_le : W0 ≤ 90 - p := hw'_hi i0
    have hW1_le : W1 ≤ 90 - p := hw'_hi i1
    have hW2_le : W2 ≤ 90 - p := hw'_hi i2
    by_cases hall10 : 10 * β ≤ W0 + G0 ∧ 10 * β ≤ W1 + G1 ∧ 10 * β ≤ W2 + G2
    · -- All 3 junctions work!
      have hfinish : ∀ (U : Set ℝ) (L : Finset (Euc 2)),
          L.card ≤ 4 → (∀ v ∈ L, ‖v‖ = 1) →
          (∀ x : ℝ, ∃ v ∈ L, v ∈ openArcDeg x (90 + 2 * β)) →
          (∃ v ∈ L, v ∈ openArcDeg (A0 + 90 + W0 + 90) (90 - W0)) →
          (∃ v ∈ L, v ∈ openArcDeg (A1 + 90 + W1 + 90) (90 - W1)) →
          (∃ v ∈ L, v ∈ openArcDeg (A2 + 90 + W2 + 90) (90 - W2)) →
          (∀ s : ℝ, IsMissedStartGain L η s → s ∈ U) →
          ServedIn C η U := by
        intro U L hLc hLu hLgap hL0 hL1 hL2 hLmiss
        have hill_i : ∀ i : Fin recFin.card,
            (∃ v ∈ L, v ∈ openArcDeg (a' i + 90 + w' i + 90) (90 - w' i)) →
            ∃ v ∈ L, Illuminates C v (e i).1.1 := by
          intro i ⟨v, hvL, hvarc⟩
          obtain ⟨q, hq⟩ := hq_ex i
          have harc_eq : openArcDeg (a' i + 90 + w' i + 90) (90 - w' i) =
              openArcDeg (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) := by
            have := openArcDeg_shift (bZ (e i).1 + 90) (180 - (bZ (e i).1 - aZ (e i).1)) q
            convert this using 1; rw [hq]; dsimp [w', lZ, aZ, bZ]; ring
          rw [harc_eq] at hvarc
          exact ⟨v, hvL, (hab_ill (e i).1 hvarc).2⟩
        refine ⟨L, ⟨hLc, hLu, ?_⟩, hLmiss⟩
        intro x hx
        let z : ↥(frontier C) := ⟨x, hx⟩
        by_cases hz : z ∈ recFin
        · let i := e.symm ⟨z, hz⟩
          have hei : (e i).1 = z := by simp [i]
          rw [show x = (e i).1.1 by rw [hei]]
          rcases h3_idx i with h | h | h
          · rw [h]; exact hill_i i0 hL0
          · rw [h]; exact hill_i i1 hL1
          · rw [h]; exact hill_i i2 hL2
        · have hlt : lZ z < 90 - 2 * β := by
            have := mt (hrec_mem z).mpr hz; push Not at this; exact this
          obtain ⟨v, hvL, hvarc⟩ := hLgap (bZ z + 90)
          exact ⟨v, hvL, (hab_ill z (arc_mono le_rfl (by dsimp [lZ, aZ, bZ] at hlt; linarith) hvarc)).2⟩
      have hshift_arc : ∀ X Y : ℝ, openArcDeg (X + 360 + 90 + Y + 90) (90 - Y) =
          openArcDeg (X + 90 + Y + 90) (90 - Y) := fun X Y => by
        have := openArcDeg_shift (X + 90 + Y + 90) (90 - Y) 1
        convert this using 1; push_cast; ring
      constructor
      · -- (1) F1 via 6 candidate junction starts
        intro b
        rcases exists_six_point_in_band hA1 hA2 hWG_sum (by linarith) (by linarith) (by linarith)
            (b := b + 4 * β) (L := 180 - p / 2 - 8 * β) (by dsimp [β]; linarith) with
            ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩ | ⟨k, hk1, hk2⟩
        · obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
            junction_minus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
              (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith)
              (by linarith) (by linarith)
          rw [hshift_arc] at hL0' hL1'
          refine hfinish _ L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k - 1) (by push_cast; linarith) (by push_cast; linarith)
        · obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
            junction_plus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2
              (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
          refine hfinish _ L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
        · obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
            junction_minus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2
              (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
          refine hfinish _ L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
        · obtain ⟨L, hLc, hLu, hLg, hL1, hL2, hL0', hLm⟩ :=
            junction_plus_rays (w₃ := W0) hβ hβ1 hA2 hA0_360 (by linarith) hG1 hG2 hG0
              (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
          rw [hshift_arc] at hL0'
          refine hfinish _ L hLc hLu hLg hL0' hL1 hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
        · obtain ⟨L, hLc, hLu, hLg, hL1, hL2, hL0', hLm⟩ :=
            junction_minus_rays (w₃ := W0) hβ hβ1 hA2 hA0_360 (by linarith) hG1 hG2 hG0
              (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
          rw [hshift_arc] at hL0'
          refine hfinish _ L hLc hLu hLg hL0' hL1 hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k) (by push_cast; linarith) (by push_cast; linarith)
        · obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
            junction_plus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
              (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith)
              (by linarith) (by linarith)
          rw [hshift_arc] at hL0' hL1'
          refine hfinish _ L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
          obtain ⟨m, hm1, hm2⟩ := hLm s (by rwa [← hη_eq])
          exact periodicBand_mem_of_Ioo (m + k - 1) (by push_cast; linarith) (by push_cast; linarith)
      · -- (2) F2b via `A0` or `A1` avoiding `[b - 3β, b + 3β]` mod 90
        right; intro b
        rcases exists_three_junction_avoiding_mod90 (b := b) hA1 hβ hall10.1 (by linarith) with
            ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
        · rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
              junction_minus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
                (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith)
                (by linarith) (by linarith)
            rw [hshift_arc] at hL0' hL1'
            refine hfinish _ L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
            obtain ⟨r, hr1, hr2⟩ := hLm s (by rwa [← hη_eq])
            have hmR : (m : ℝ) = 2 * (t : ℝ) := by rw [ht]; push_cast; ring
            exact periodicBand180_mem_of_Ioo (2 * r + t - 2)
              (by push_cast; linarith) (by rw [hη_eq]; push_cast; linarith)
          · obtain ⟨L, hLc, hLu, hLg, hL2, hL0', hL1', hLm⟩ :=
              junction_plus_rays (w₃ := W1) hβ hβ1 hA0_360 (by linarith : A1 + 360 = (A0 + 360) + 90 + W0 + G0)
                (by linarith) hG2 hG0 hG1 (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith)
                (by linarith) (by linarith)
            rw [hshift_arc] at hL0' hL1'
            refine hfinish _ L hLc hLu hLg hL0' hL1' hL2 fun s hs => ?_
            obtain ⟨r, hr1, hr2⟩ := hLm s (by rwa [← hη_eq])
            have hmR : (m : ℝ) = 2 * (t : ℝ) + 1 := by rw [ht]; push_cast; ring
            exact periodicBand180_mem_of_Ioo (2 * r + t - 3)
              (by push_cast; linarith) (by rw [hη_eq]; push_cast; linarith)
        · rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
          · obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
              junction_minus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2
                (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
            refine hfinish _ L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
            obtain ⟨r, hr1, hr2⟩ := hLm s (by rwa [← hη_eq])
            have hmR : (m : ℝ) = 2 * (t : ℝ) := by rw [ht]; push_cast; ring
            exact periodicBand180_mem_of_Ioo (2 * r + t)
              (by push_cast; linarith) (by rw [hη_eq]; push_cast; linarith)
          · obtain ⟨L, hLc, hLu, hLg, hL0, hL1, hL2, hLm⟩ :=
              junction_plus_rays (w₃ := W2) hβ hβ1 hA1 hA2 hWG_sum hG0 hG1 hG2
                (by dsimp [β] at *; linarith) (by dsimp [β] at *; linarith) (by linarith) (by linarith)
            refine hfinish _ L hLc hLu hLg hL0 hL1 hL2 fun s hs => ?_
            obtain ⟨r, hr1, hr2⟩ := hLm s (by rwa [← hη_eq])
            have hmR : (m : ℝ) = 2 * (t : ℝ) + 1 := by rw [ht]; push_cast; ring
            exact periodicBand180_mem_of_Ioo (2 * r + t - 1)
              (by push_cast; linarith) (by rw [hη_eq]; push_cast; linarith)
    · -- One of `W_i + G_i < 10β`: reduce to `two_touching_large_arcs_F2a_and_F1`!
      have hone : W2 + G2 < 10 * β ∨ W0 + G0 < 10 * β ∨ W1 + G1 < 10 * β := by
        by_contra! h; exact hall10 ⟨h.2.1, h.2.2, h.1⟩
      have hrest_3 : ∀ (ia ib ic : Fin recFin.card),
          (∀ j : Fin recFin.card, j = ia ∨ j = ib ∨ j = ic) → w' ic ≤ 10 * β →
          ∀ z : ↥(frontier C), z ≠ (e ia).1 → z ≠ (e ib).1 → (ab z).2 - (ab z).1 ≤ 90 + 10 * β := by
        intro ia ib ic hall hw_ic z hnza hnzb
        by_cases hz : z ∈ recFin
        · let j := e.symm ⟨z, hz⟩
          have hej : (e j).1 = z := by simp [j]
          rcases hall j with h | h | h
          · exact (hnza (by rw [← hej, h])).elim
          · exact (hnzb (by rw [← hej, h])).elim
          · rw [← hej, h]; dsimp [w', lZ, aZ, bZ] at hw_ic; linarith
        · have hlt : lZ z < 90 - 2 * β := by have := mt (hrec_mem z).mpr hz; push Not at this; exact this
          dsimp [lZ, aZ, bZ] at hlt; linarith
      rcases hone with h2small | h0small | h1small
      · obtain ⟨h01, h02, h03, h04, h05⟩ := hnorm_e i0
        obtain ⟨h11, h12, h13, h14, h15⟩ := hnorm_e i1
        have hres := two_touching_large_arcs_F2a_and_F1 hC hp hp30 ab hab_le hab_bet hab_ill
          h01 h02 h03 h04 h05 h11 h12 h13 h14 h15
          (by dsimp [G0, A0, A1, W0] at hG0; linarith)
          (by dsimp [G0, A0, A1, W0, β] at hG0 hG1 hG2 hGbig ⊢; linarith)
          (by dsimp [A0, A1, A2, W0, W1, W2, G0, G1, G2] at hA1 hA2 hA0_360 hG1 hG2; linarith [hw'_lo i2])
          (by dsimp [A0, A1, W0, W1, β] at hWG_sum hGbig h2small ⊢; linarith)
          (hrest_3 i0 i1 i2 h3_idx (by dsimp [W2] at h2small; linarith))
        exact ⟨hres.2, Or.inl hres.1⟩
      · obtain ⟨h11, h12, h13, h14, h15⟩ := hnorm_e i1
        obtain ⟨h21, h22, h23, h24, h25⟩ := hnorm_e i2
        have hres := two_touching_large_arcs_F2a_and_F1 hC hp hp30 ab hab_le hab_bet hab_ill
          h11 h12 h13 h14 h15 h21 h22 h23 h24 h25
          (by dsimp [G1, A1, A2, W1] at hG1; linarith)
          (by dsimp [G1, A1, A2, W1, β] at hG0 hG1 hG2 hGbig ⊢; linarith)
          (by dsimp [A0, A1, A2, W0, W1, W2, G0, G1, G2] at hA1 hA2 hA0_360 hG0 hG2; linarith [hw'_lo i0])
          (by dsimp [A1, A2, W1, W2, β] at hWG_sum hGbig h0small ⊢; linarith)
          (hrest_3 i1 i2 i0 (fun j => by rcases h3_idx j with h | h | h <;> tauto)
            (by dsimp [W0] at h0small; linarith))
        exact ⟨hres.2, Or.inl hres.1⟩
      · obtain ⟨h21, h22, h23, h24, h25⟩ := hnorm_e i2
        obtain ⟨h01, h02, h03, h04, h05⟩ := hnorm_e_360 i0
        have hres := two_touching_large_arcs_F2a_and_F1 hC hp hp30 ab hab_le hab_bet hab_ill
          h21 h22 h23 h24 h25 h01 h02 h03 h04 h05
          (by dsimp [G2, A2, A0, W2] at hG2; linarith)
          (by dsimp [G2, A2, A0, W2, β] at hG0 hG1 hG2 hGbig ⊢; linarith)
          (by dsimp [A0, A1, A2, W0, W1, W2, G0, G1, G2] at hA1 hA2 hA0_360 hG0 hG1; linarith [hw'_lo i1])
          (by dsimp [A2, A0, W2, W0, β] at hWG_sum hGbig h1small ⊢; linarith)
          (hrest_3 i2 i0 i1 (fun j => by rcases h3_idx j with h | h | h <;> tauto)
            (by dsimp [W1] at h1small; linarith))
        exact ⟨hres.2, Or.inl hres.1⟩
  · -- `k = 4`: sum of `w' i + 2β` is ≤ 8β, so adding 11β/4 stays < 90!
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
    apply hfree_of_sum
    have hsum_eq : (∑ i : Fin recFin.card, (w' i + 2 * β)) =
        (∑ i : Fin recFin.card, lZ (e i).1) - (recFin.card : ℝ) * (90 - 2 * β) := by
      simp [w', Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    have hc4R : (recFin.card : ℝ) = 4 := by exact_mod_cast hc4
    rw [hsum_eq, hc4R]
    linarith [hord.2.2]

private lemma two_band_alternative :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      ∃ η : ℝ, a * φ ≤ η ∧ η < 90 ∧ PairAlternative φ η := by
  refine ⟨1 / 2400, by norm_num, ?_⟩
  intro φ hφ hφ'
  let p := min φ 30
  let η := p / 800
  have hp : 0 < p := lt_min hφ (by norm_num)
  have hp30 : p ≤ 30 := min_le_right _ _
  have hp_ge : φ / 3 ≤ p := le_min (by linarith) (by linarith)
  have hη : 0 < η := by dsimp [η]; linarith
  have hη22 : η < 22 := by dsimp [η]; linarith
  refine ⟨η, by dsimp [η]; linarith, by linarith, ?_⟩
  intro u hu
  obtain ⟨θ, _, rfl⟩ := exists_angle_unitVecDeg hu
  obtain ⟨ε, hε, havV⟩ := antipodal_pair_avoids_V θ η hη hη22
  let U := periodicBand180 (θ + 2 * η) (90 - 4 * η)
  let V := periodicBand180 (θ - 90 + 2 * η) (90 - 4 * η)
  refine ⟨U, V, ε, hε, periodicBand180_open _ _, periodicBand180_open _ _,
    periodicBand180_disjoint θ η hη hη22, ?_, havV⟩
  intro C hC hmin hno3
  have hclass := classify_body_for_two_bands hφ hφ' hC hmin
  rcases hclass.2 with ⟨w₀, L, hLne, hLc, hLu, hLil, hLm⟩ | hF2b
  · exfalso
    apply hno3
    let U₁ := periodicBand w₀ (180 - p / 2)
    let V₁ := periodicBand (w₀ + 180 + p / 2) (180 - p / 2)
    have hwork : ∀ b : ℝ, IsWorkingSetGain φ η (periodicBand b (180 - p / 2)) := fun b =>
      ⟨hη, by linarith, periodicBand_open _ _, fun D hD hDmin =>
        (classify_body_for_two_bands hφ hφ' hD hDmin).1 b⟩
    refine ⟨U₁, V₁, hwork w₀, hwork (w₀ + 180 + p / 2),
      periodicBand_disjoint_of_span (by linarith) (by linarith),
      L, hLne, hLc, hLu, hLil, fun s hs hV => ?_⟩
    exact Set.disjoint_left.mp
      (periodicBand_disjoint_of_span (a := w₀) (w₁ := 180 + p / 2)
        (b := w₀ + 180 + p / 2) (w₂ := 180 - p / 2) (by linarith) (by linarith))
      (hLm s hs) hV
  · exact ⟨hF2b (θ + 2 * η), hF2b (θ - 90 + 2 * η)⟩

private lemma bands_of_pair {φ η : ℝ} {U V : Set ℝ}
    (hU : IsWorkingSetGain φ η U) (hV : IsWorkingSetGain φ η V)
    (hd : Disjoint U V) : Bands 2 φ η := by
  refine ⟨fun i => if i = 0 then U else V, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hU
    · exact hV
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij rfl)
    · simpa using hd
    · simpa using hd.symm
    · exact False.elim (hij rfl)

private lemma two_bands :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      ∃ η : ℝ, a * φ ≤ η ∧ η < 90 ∧ Bands 2 φ η := by
  obtain ⟨a, ha, h⟩ := two_band_alternative
  refine ⟨a, ha, ?_⟩
  intro φ hφ hφ'
  obtain ⟨η, hη, hη', halt⟩ := h φ hφ hφ'
  have hη₀ := lt_of_lt_of_le (mul_pos ha hφ) hη
  refine ⟨η, hη, hη', ?_⟩
  by_cases hex : ∃ C : Set (Euc 2), ThreeSaving φ η C
  · obtain ⟨C, U, V, hU, hV, hd, _⟩ := hex
    exact bands_of_pair hU hV hd
  obtain ⟨U, V, _, _, hoU, hoV, hd, hall, _⟩ :=
    halt (unitVecDeg 0) (unitVecDeg_norm _)
  have hs : ∀ C : Set (Euc 2), IsConvexBody C → HasMinLightAngle C φ →
      ServedIn C η U ∧ ServedIn C η V :=
    fun C hC hw => hall C hC hw (fun hc => hex ⟨C, hc⟩)
  exact bands_of_pair
    ⟨hη₀, hη', hoU, fun C hC hw => (hs C hC hw).1⟩
    ⟨hη₀, hη', hoV, fun C hC hw => (hs C hC hw).2⟩ hd

private lemma planar_margin {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) {K : Set (Euc (n + 2))}
    {α g : ℝ} (hα : 0 ≤ α) (hg : 0 ≤ g) (hs : g + α < 180) :
    ∃ c : ℝ, 0 < c ∧ ∀ z : Euc (n + 2), HasRestrictedNormalArcBound π K z α →
      ∀ L : Finset (Euc 2), L.Nonempty → (∀ d ∈ L, ‖d‖ = 1) →
        circularGapDeg L ≤ g →
        ∃ d ∈ L, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c := by
  let β := degToRad (α / 2)
  let γ := Real.cos (degToRad (g / 2))
  have hβ₀ : 0 ≤ β := by
    simpa [β, deg_zero] using deg_strict.monotone (show 0 ≤ α / 2 by linarith)
  have hβ₁ : β < Real.pi / 2 := by
    simpa [β, degToRad_90] using deg_strict (show α / 2 < 90 by linarith)
  have hγ : Real.sin β < γ := by
    have h := cos_deg_strict (show 0 ≤ g / 2 by linarith)
      (show g / 2 < 90 - α / 2 by linarith) (show 90 - α / 2 ≤ 180 by linarith)
    rw [degToRad_sub, degToRad_90, Real.cos_pi_div_two_sub] at h
    exact h
  have hγ₁ : γ ≤ 1 := Real.cos_le_one _
  have hγ₀ : 0 < γ := by
    have h := cos_deg_strict (show 0 ≤ g / 2 by linarith)
      (show g / 2 < 90 by linarith) (by norm_num : (90 : ℝ) ≤ 180)
    rw [degToRad_90, Real.cos_pi_div_two] at h
    exact h
  have hc : 0 < Real.cos (Real.arccos γ + β) := by
    have he : Real.arccos γ = degToRad (g / 2) := by
      exact Real.arccos_cos
        (by simpa [deg_zero] using deg_strict.monotone (show 0 ≤ g / 2 by linarith))
        (by simpa [degToRad_180] using
          deg_strict.monotone (show g / 2 ≤ 180 by linarith))
    rw [he]
    apply Real.cos_pos_of_mem_Ioo
    have h₀ := deg_strict.monotone (show 0 ≤ g / 2 by linarith)
    rw [deg_zero] at h₀
    have h₁ := deg_strict (show g / 2 + α / 2 < 90 by linarith)
    rw [degToRad_add, degToRad_90] at h₁
    exact ⟨by linarith [Real.pi_pos], h₁⟩
  refine ⟨_, hc, ?_⟩
  intro z hz L hL hu hgap
  exact cap_margin_test π ι hβ₀ hβ₁ hz hL hu hγ
    (cos_half_gap_le_centeredInradius hL hg (by linarith) hgap)

private lemma isometry_arc_pullback (e : Euc 2 ≃ₗᵢ[ℝ] Euc 2) (a w : ℝ) :
    ∃ b : ℝ, ∀ u ∈ openArcDeg b w, e u ∈ openArcDeg a w := by
  let m := a + w / 2
  have hunit : ‖e.symm (unitVecDeg m)‖ = 1 := by
    rw [e.symm.norm_map, unitVecDeg_norm]
  obtain ⟨θ, _, hθ⟩ := exists_angle_unitVecDeg hunit
  have hem : e (unitVecDeg θ) = unitVecDeg m := by
    rw [← hθ, e.apply_symm_apply]
  refine ⟨θ - w / 2, ?_⟩
  rintro u ⟨t, ⟨ht, ht'⟩, rfl⟩
  have hdist : |t - θ| < w / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hcap : e (unitVecDeg t) ∈ closedArcDeg (m - 360 / 2) 360 := by
    rw [closedArcDeg_eq_inner_cap _ _ (by norm_num) (by norm_num)]
    refine ⟨by rw [e.norm_map, unitVecDeg_norm], ?_⟩
    rw [show (360 : ℝ) / 2 = 180 by norm_num, degToRad_180, Real.cos_pi,
      ← hem, e.inner_map_map, unitVecDeg_inner]
    exact Real.neg_one_le_cos _
  obtain ⟨s, ⟨hs, hs'⟩, he⟩ := hcap
  have hcos : Real.cos (degToRad (s - m)) = Real.cos (degToRad (t - θ)) := by
    rw [← unitVecDeg_inner, ← he, ← hem, e.inner_map_map, unitVecDeg_inner]
  have hsabs : |s - m| ≤ 180 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hsw : |s - m| < w / 2 := by
    by_contra! h
    have hc := cos_deg_strict (abs_nonneg _) (hdist.trans_le h) hsabs
    rw [cos_deg_abs, cos_deg_abs, hcos] at hc
    exact lt_irrefl _ hc
  obtain ⟨h₁, h₂⟩ := abs_lt.mp hsw
  dsimp [m] at h₁ h₂
  exact ⟨s, ⟨by linarith, by linarith⟩, he⟩

private lemma change_fiber_coordinates {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι κ : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {F : Set (LinearMap.ker π)} {φ : ℝ}
    (hC : IsConvexBody (κ ⁻¹' F)) (hw : HasMinLightAngle (κ ⁻¹' F) φ) :
    IsConvexBody F ∧ IsConvexBody (ι ⁻¹' F) ∧ HasMinLightAngle (ι ⁻¹' F) φ := by
  have hF : IsConvexBody F := by
    have h := hC.affine_image κ.toLinearEquiv.toAffineEquiv
    change IsConvexBody (κ '' (κ ⁻¹' F)) at h
    have he : κ '' (κ ⁻¹' F) = F := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        refine ⟨κ.symm x, ?_, κ.apply_symm_apply x⟩
        change κ (κ.symm x) ∈ F
        rwa [κ.apply_symm_apply]
    rwa [he] at h
  have hD : IsConvexBody (ι ⁻¹' F) := by
    have h := hF.affine_image ι.symm.toLinearEquiv.toAffineEquiv
    change IsConvexBody (ι.symm '' F) at h
    have he : ι.symm '' F = ι ⁻¹' F := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        change ι (ι.symm y) ∈ F
        rwa [ι.apply_symm_apply]
      · intro hx
        exact ⟨ι x, hx, ι.symm_apply_apply x⟩
    rwa [he] at h
  let e := ι.trans κ.symm
  have he : ∀ x : Euc 2, e x ∈ κ ⁻¹' F ↔ x ∈ ι ⁻¹' F := by
    intro x
    change κ (κ.symm (ι x)) ∈ F ↔ ι x ∈ F
    rw [κ.apply_symm_apply]
  have hint : e ⁻¹' interior (κ ⁻¹' F) ⊆ interior (ι ⁻¹' F) := by
    apply interior_maximal _ (isOpen_interior.preimage e.continuous)
    exact fun x hx => (he x).mp (interior_subset hx)
  refine ⟨hF, hD, ?_⟩
  intro x hx
  have hex : e x ∈ frontier (κ ⁻¹' F) := by
    rw [hC.frontier_eq_sdiff]
    rw [hD.frontier_eq_sdiff] at hx
    exact ⟨(he x).mpr hx.1, fun h => hx.2 (hint h)⟩
  obtain ⟨a, ha⟩ := hw _ hex
  obtain ⟨b, hb⟩ := isometry_arc_pullback e a φ
  refine ⟨b, ?_⟩
  intro u hu
  obtain ⟨hnorm, hne, s, hs, hsi⟩ := ha (hb u hu)
  refine ⟨by simpa only [e.norm_map] using hnorm, ?_, s, hs, ?_⟩
  · intro hz
    exact hne (by rw [hz, map_zero])
  · apply hint
    change e (x + s • u) ∈ interior (κ ⁻¹' F)
    rwa [map_add, map_smul]

private lemma common_fiber_coordinates {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    {K : Set (Euc (n + 2))}
    (hB : IsConvexBody (π '' K)) (hP : IsPolytope (π '' K))
    {φ : ℝ} (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ) :
    ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
      (z : vertSet (π '' K) → Euc (n + 2)),
      (∀ p ∈ vertSet (π '' K), HasFullFiber π K p) ∧
      ∀ p : vertSet (π '' K), z p ∈ fiber π K p.1 ∧
        IsConvexBody (ι ⁻¹' fiberInKer π K (z p)) ∧
        HasMinLightAngle (ι ⁻¹' fiberInKer π K (z p)) φ := by
  have hne : (vertSet (π '' K)).Nonempty := by
    by_contra h
    have he := hP.convexHull_extremePoints
    change convexHull ℝ (vertSet (π '' K)) = π '' K at he
    rw [Set.not_nonempty_iff_eq_empty.mp h, convexHull_empty] at he
    exact hB.nonempty.ne_empty he.symm
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨ι, _⟩ := hfib p₀ hp₀
  have hcharts : ∀ p : vertSet (π '' K), ∃ z ∈ fiber π K p.1,
      IsConvexBody (fiberInKer π K z) ∧
      IsConvexBody (ι ⁻¹' fiberInKer π K z) ∧
      HasMinLightAngle (ι ⁻¹' fiberInKer π K z) φ := by
    intro p
    obtain ⟨κ, z, hz, hC, hw⟩ := hfib p.1 p.property
    exact ⟨z, hz, change_fiber_coordinates π ι κ hC hw⟩
  choose z hz hfull hC hw using hcharts
  exact ⟨ι, z, fun p hp => ⟨z ⟨p, hp⟩, hz _, hfull _⟩,
    fun p => ⟨hz p, hC p, hw p⟩⟩

private lemma chart_cover {n : ℕ} (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} {p : Euc n} {z₀ : Euc (n + 2)}
    (hz₀ : z₀ ∈ fiber π K p)
    (hC : IsConvexBody (ι ⁻¹' fiberInKer π K z₀))
    {L : Finset (Euc 2)} {W : Finset (Euc (n + 2))}
    (hne : L.Nonempty) (hu : ∀ d ∈ L, ‖d‖ = 1)
    (hcover : ∀ x ∈ frontier (ι ⁻¹' fiberInKer π K z₀),
      (∃ w ∈ W, Illuminates K w (z₀ + (ι x : Euc (n + 2)))) ∨
      ∃ d ∈ L, Illuminates (ι ⁻¹' fiberInKer π K z₀) d x) :
    ∀ z ∈ fiber π K p, (∃ w ∈ W, Illuminates K w z) ∨
      ∃ d ∈ L, RelIlluminates (fiber π K p) (ι d) z := by
  let C := ι ⁻¹' fiberInKer π K z₀
  let g : Euc 2 →ₗ[ℝ] Euc (n + 2) :=
    (LinearMap.ker π).subtype.comp ι.toLinearEquiv.toLinearMap
  let f : Euc 2 →ᵃⁱ[ℝ] Euc (n + 2) :=
    { toAffineMap :=
        { toFun := fun x => z₀ + g x
          linear := g
          map_vadd' := by
            intro x y
            simp only [vadd_eq_add, map_add]
            abel }
      norm_map := by
        intro x
        change ‖ι x‖ = ‖x‖
        exact ι.norm_map x }
  have hp₀ : π z₀ = p := hz₀.2
  have he : f '' C = fiber π K p := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hx, ?_⟩
      change π (z₀ + (ι x : Euc (n + 2))) = p
      rw [map_add, hp₀, show π (ι x : Euc (n + 2)) = 0 from (ι x).property,
        add_zero]
    · intro hz
      have hpz : π z = p := hz.2
      let v : LinearMap.ker π := ⟨z - z₀, by
        rw [LinearMap.mem_ker, map_sub, hpz, hp₀, sub_self]⟩
      have hfx : f (ι.symm v) = z := by
        change z₀ + (ι (ι.symm v) : Euc (n + 2)) = z
        rw [ι.apply_symm_apply]
        change z₀ + (z - z₀) = z
        abel
      refine ⟨ι.symm v, ?_, hfx⟩
      change f (ι.symm v) ∈ K
      rw [hfx]
      exact hz.1
  intro z hz
  have hz' : z ∈ f '' C := by rwa [he]
  obtain ⟨x, hx, rfl⟩ := hz'
  have hall : (∃ w ∈ W, Illuminates K w (f x)) ∨
      ∃ d ∈ L, Illuminates C d x := by
    by_cases hi : x ∈ interior C
    · obtain ⟨d, hd⟩ := hne
      have hdne : d ≠ 0 := by
        intro h
        have hh := hu d hd
        rw [h, norm_zero] at hh
        norm_num at hh
      exact Or.inr ⟨d, hd, illuminates_of_mem_interior hdne hi⟩
    · exact hcover x (by rw [hC.frontier_eq_sdiff]; exact ⟨hx, hi⟩)
  rcases hall with h | ⟨d, hd, hil⟩
  · exact Or.inl h
  right
  obtain ⟨hdne, s, hs, hsi⟩ :=
    (relIlluminates_iff_illuminates_of_isConvexBody hC d x).mpr hil
  refine ⟨d, hd, ?_, s, hs, ?_⟩
  · intro h
    apply hdne
    apply ι.injective
    rw [map_zero]
    exact Subtype.ext h
  · have hi : f (x + s • d) ∈ intrinsicInterior ℝ (f '' C) := by
      rw [AffineIsometry.intrinsicInterior_image]
      exact ⟨_, hsi, rfl⟩
    have ha : f (x + s • d) = f x + s • (ι d : Euc (n + 2)) := by
      change z₀ + g (x + s • d) = z₀ + g x + s • g d
      rw [map_add, map_smul, add_assoc]
    rw [he, ha] at hi
    exact hi

private lemma fiber_charts {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hP : IsPolytope (π '' K))
    {φ : ℝ} (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ) :
    ∃ (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π) (C : vertSet (π '' K) → Set (Euc 2)),
      (∀ p ∈ vertSet (π '' K), HasFullFiber π K p) ∧
      (∀ p, IsConvexBody (C p) ∧ HasMinLightAngle (C p) φ) ∧
      ∀ p : vertSet (π '' K), ∀ L : Finset (Euc 2),
        L.Nonempty → (∀ d ∈ L, ‖d‖ = 1) → IlluminatesSet (C p) L (frontier (C p)) →
        ∀ z ∈ fiber π K p.1, ∃ d ∈ L, RelIlluminates (fiber π K p.1) (ι d) z := by
  obtain ⟨ι, z, hfull, hz⟩ := common_fiber_coordinates π hB hP hfib
  refine ⟨ι, fun p => ι ⁻¹' fiberInKer π K (z p), hfull,
    fun p => (hz p).2, ?_⟩
  intro p L hne hu hL y hy
  have h := chart_cover π ι (hz p).1 (hz p).2.1
    (W := ∅) hne hu (fun x hx => Or.inr (hL x hx)) y hy
  rcases h with ⟨w, hw, _⟩ | h
  · exact False.elim (Finset.notMem_empty w hw)
  · exact h

private lemma unmatched_card {n m : ℕ} {B : Set (Euc n)} (hB : IsPolytope B)
    {p q : Fin m → Euc n} (hm : IsCompatibleMatching B p q) :
    (hB.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts B p q ⊆ vertSet B)).toFinset.card + 2 * m =
      (vertSet B).ncard := by
  let V := hB.extremePoints_finite.toFinset
  let U := (hB.extremePoints_finite.subset
    (Set.sdiff_subset : unmatchedVerts B p q ⊆ vertSet B)).toFinset
  let M := Finset.univ.image (Sum.elim p q)
  have hmem : ∀ x, x ∈ M ↔ x ∈ Set.range p ∪ Set.range q := by
    intro x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      cases i with
      | inl i => exact Or.inl ⟨i, rfl⟩
      | inr i => exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, rfl⟩
  have hsub : M ⊆ V := by
    intro x hx
    simp only [V, Set.Finite.mem_toFinset]
    rcases (hmem x).mp hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hm.1 i).1
    · exact (hm.1 i).2.1
  have hU : U = V \ M := by
    ext x
    simp only [U, V, Set.Finite.mem_toFinset, Finset.mem_sdiff, hmem,
      unmatchedVerts, Set.mem_sdiff, vertSet]
  have hM : M.card = 2 * m := by
    dsimp [M]
    rw [Finset.card_image_of_injective _ hm.2]
    simp [two_mul]
  have hV : V.card = (vertSet B).ncard := by
    rw [← Set.ncard_coe_finset]
    simp [V, vertSet]
  change U.card + 2 * m = _
  rw [hU, Finset.card_sdiff_of_subset hsub, ← hM, ← hV]
  exact Nat.sub_add_cancel (Finset.card_le_card hsub)

private lemma frontier_nonempty_of_isConvexBody {C : Set (Euc 2)}
    (hC : IsConvexBody C) : (frontier C).Nonempty := by
  have hcont : Continuous (fun x : Euc 2 => x 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  obtain ⟨z, hz, hmax⟩ := hC.isCompact.exists_isMaxOn hC.nonempty hcont.continuousOn
  refine ⟨z, ?_⟩
  rw [hC.frontier_eq_sdiff]
  refine ⟨hz, fun hi => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hi)
  have hmem : z + (ε / 2) • unitVecDeg 0 ∈ C := by
    apply interior_subset (hball _)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith : 0 < ε / 2), unitVecDeg_norm]
    linarith
  have hle : (z + (ε / 2) • unitVecDeg 0) 0 ≤ z 0 := hmax hmem
  have hv0 : (unitVecDeg 0) 0 = 1 := by
    simp [unitVecDeg, degToRad]
  change z 0 + (ε / 2) * (unitVecDeg 0) 0 ≤ z 0 at hle
  rw [hv0, mul_one] at hle
  linarith

private lemma illum_nonempty {C : Set (Euc 2)} (hC : IsConvexBody C)
    {L : Finset (Euc 2)} (hL : IlluminatesSet C L (frontier C)) : L.Nonempty := by
  obtain ⟨z, hz⟩ := frontier_nonempty_of_isConvexBody hC
  obtain ⟨u, hu, _⟩ := hL z hz
  exact ⟨u, hu⟩

private lemma small_gap_nonempty {L : Finset (Euc 2)} {g : ℝ}
    (hg : g < 360) (h : circularGapDeg L ≤ g) : L.Nonempty := by
  by_contra hne
  have he := Finset.not_nonempty_iff_eq_empty.mp hne
  have hbig : 360 ≤ circularGapDeg L := by
    apply gap_ge_of_disjoint (a := 0) (by norm_num) le_rfl
    simp [he]
  linarith

set_option maxHeartbeats 1600000 in
private lemma matching_bound {q n m : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hP : IsPolytope (π '' K))
    (hcol : (polytopeGraph (π '' K)).Colorable q)
    {φ η α : ℝ} (hφ : 0 < φ) (hφ' : φ ≤ 90)
    (hη : 0 < η) (hη' : η < 90)
    (hbands : Bands q φ η) (hseven : CommonSeven φ)
    (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
    (hm : HasCompatibleMatching (π '' K) m)
    (hα₀ : 0 ≤ α) (hα₁ : α < 90 + η) (hα₂ : α < 90 + φ / 40)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α) :
    illuminationNumber K + m ≤ 4 * (vertSet (π '' K)).ncard := by
  obtain ⟨ι, C, hfull, hC, hrel⟩ := fiber_charts hn π hπ hK hB hP hfib
  obtain ⟨p, r, hmr⟩ := hm
  obtain ⟨L, hL, hgap⟩ := bands_lists hbands hcol hC
  let P : Fin m → vertSet (π '' K) := fun i => ⟨p i, (hmr.1 i).1⟩
  let R : Fin m → vertSet (π '' K) := fun i => ⟨r i, (hmr.1 i).2.1⟩
  choose M hMc hMu hMp hMr hMg using fun i =>
    hseven (C (P i)) (C (R i)) (hC (P i)).1 (hC (R i)).1
      (hC (P i)).2 (hC (R i)).2
  let D : Euc n → Finset (Euc 2) :=
    fun x => if hx : x ∈ vertSet (π '' K) then L ⟨x, hx⟩ else ∅
  let W : Euc n → Finset (Euc (n + 2)) := fun _ => ∅
  have hD : ∀ x : vertSet (π '' K), D x.1 = L x := by
    intro x
    simp [D, x.property]
  have hMne : ∀ i, (M i).Nonempty :=
    fun i => small_gap_nonempty (by linarith) (hMg i)
  have hLne : ∀ x, (L x).Nonempty := fun x =>
    illum_nonempty (hC x).1 (hL x).2.2
  let g := max (90 - η) (90 - φ / 40)
  have hg : 0 ≤ g := le_trans (by linarith : 0 ≤ 90 - η) (le_max_left _ _)
  have hsum : g + α < 180 := by
    dsimp [g]
    rw [← max_add_add_right]
    exact max_lt (by linarith) (by linarith)
  obtain ⟨c, hc, hmargin⟩ := planar_margin π ι (K := K) hα₀ hg hsum
  have hserve : ∀ i,
      (∀ z ∈ fiber π K (p i), ∃ d ∈ M i, RelIlluminates (fiber π K (p i)) (ι d) z) ∧
      (∀ z ∈ fiber π K (r i), ∃ d ∈ M i, RelIlluminates (fiber π K (r i)) (ι d) z) := by
    intro i
    exact ⟨hrel (P i) _ (hMne i) (hMu i) (hMp i),
      hrel (R i) _ (hMne i) (hMu i) (hMr i)⟩
  have hDu : ∀ x ∈ unmatchedVerts (π '' K) p r, ∀ d ∈ D x, ‖d‖ = 1 := by
    intro x hx
    rw [hD ⟨x, hx.1⟩]
    exact (hL _).2.1
  have hDr : ∀ x ∈ unmatchedVerts (π '' K) p r, ∀ z ∈ fiber π K x,
      (∃ w ∈ W x, Illuminates K w z) ∨
      (∃ d ∈ D x, RelIlluminates (fiber π K x) (ι d) z) := by
    intro x hx z hz
    right
    let v : vertSet (π '' K) := ⟨x, hx.1⟩
    rw [hD v]
    exact hrel v _ (hLne v) (hL v).2.1 (hL v).2.2 z hz
  have htilt : illuminationNumber K ≤
      (∑ i : Fin m, (M i).card) +
      ∑ x ∈ (hP.extremePoints_finite.subset
          (Set.sdiff_subset : unmatchedVerts (π '' K) p r ⊆ vertSet (π '' K))).toFinset,
        ((D x).card + (W x).card) := by
    apply inward_tilt_global_matching hn (by decide : 1 ≤ 2) π hπ ι hK hB hP
      hfull p r hmr M hMu hserve D W hDu hDr hc
    intro z hz hnz x y hxy _ _
    have hcap := harc z hz hnz
    have hmatched : ∀ v : vertSet (π '' K),
        v.1 ∈ Set.range p ∪ Set.range r →
        ∃ i : Fin m, (v.1 = p i ∨ v.1 = r i) ∧
          ∃ d ∈ M i, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c := by
      intro v hv
      rcases hv with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, Or.inl hi.symm, hmargin z hcap _ (hMne i) (hMu i)
          ((hMg i).trans (le_max_right _ _))⟩
      · exact ⟨i, Or.inr hi.symm, hmargin z hcap _ (hMne i) (hMu i)
          ((hMg i).trans (le_max_right _ _))⟩
    by_cases hx : x.1 ∈ Set.range p ∪ Set.range r
    · exact ⟨x.1, by simp, Or.inl (hmatched x hx)⟩
    by_cases hy : y.1 ∈ Set.range p ∪ Set.range r
    · exact ⟨y.1, by simp, Or.inl (hmatched y hy)⟩
    have hunit : ∀ d ∈ L x ∪ L y, ‖d‖ = 1 := by
      intro d hd
      rcases Finset.mem_union.mp hd with h | h
      · exact (hL x).2.1 d h
      · exact (hL y).2.1 d h
    have hne : (L x ∪ L y).Nonempty := by
      obtain ⟨d, hd⟩ := hLne x
      exact ⟨d, Finset.mem_union_left _ hd⟩
    obtain ⟨d, hd, hneg⟩ := hmargin z hcap _ hne hunit
      ((hgap x y hxy).trans (le_max_left _ _))
    rcases Finset.mem_union.mp hd with hd | hd
    · refine ⟨x.1, by simp, Or.inr ⟨⟨x.property, hx⟩, d, ?_, hneg⟩⟩
      rw [hD x]
      exact hd
    · refine ⟨y.1, by simp, Or.inr ⟨⟨y.property, hy⟩, d, ?_, hneg⟩⟩
      rw [hD y]
      exact hd
  let U := (hP.extremePoints_finite.subset
    (Set.sdiff_subset : unmatchedVerts (π '' K) p r ⊆ vertSet (π '' K))).toFinset
  have hcount : U.card + 2 * m = (vertSet (π '' K)).ncard :=
    unmatched_card hP hmr
  have hMsum : (∑ i : Fin m, (M i).card) ≤ m * 7 := by
    calc
      _ ≤ ∑ _i : Fin m, 7 := Finset.sum_le_sum fun i _ => hMc i
      _ = _ := by simp
  have hUsum : (∑ x ∈ U, ((D x).card + (W x).card)) ≤ U.card * 4 := by
    calc
      _ ≤ ∑ _x ∈ U, 4 := by
        apply Finset.sum_le_sum
        intro x hx
        have hx' : x ∈ unmatchedVerts (π '' K) p r :=
          (Set.Finite.mem_toFinset _).mp hx
        rw [hD ⟨x, hx'.1⟩]
        simpa [W] using (hL ⟨x, hx'.1⟩).1
      _ = _ := by simp
  change illuminationNumber K ≤ (∑ i : Fin m, (M i).card) +
    ∑ x ∈ U, ((D x).card + (W x).card) at htilt
  omega

set_option maxHeartbeats 1200000 in
private lemma saving_tilt {n : ℕ} (hn : 1 ≤ n)
    (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))} (hK : IsConvexBody K)
    (hB : IsConvexBody (π '' K)) (hP : IsPolytope (π '' K))
    (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p)
    (L : vertSet (π '' K) → Finset (Euc 2))
    (W : vertSet (π '' K) → Finset (Euc (n + 2)))
    (hu : ∀ p, ∀ d ∈ L p, ‖d‖ = 1)
    (hrel : ∀ p : vertSet (π '' K), ∀ z ∈ fiber π K p.1,
      (∃ w ∈ W p, Illuminates K w z) ∨
      ∃ d ∈ L p, RelIlluminates (fiber π K p.1) (ι d) z)
    (hcost : ∀ p, (L p).card + (W p).card ≤ 4)
    (hsave : ∃ p, (L p).card + (W p).card < 4)
    {η α : ℝ} (hη : 0 < η) (hη' : η < 90)
    (hgap : ∀ p q, (polytopeGraph (π '' K)).Adj p q →
      circularGapDeg (L p ∪ L q) ≤ 90 - η)
    (hα₀ : 0 ≤ α) (hα : α < 90 + η)
    (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      HasRestrictedNormalArcBound π K z α) :
    illuminationNumber K < 4 * (vertSet (π '' K)).ncard := by
  let p : Fin 0 → Euc n := Fin.elim0
  have hm : IsCompatibleMatching (π '' K) p p := by
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    intro i
    cases i with
    | inl i => exact Fin.elim0 i
    | inr i => exact Fin.elim0 i
  have hun : ∀ x ∈ vertSet (π '' K), x ∈ unmatchedVerts (π '' K) p p := by
    intro x hx
    refine ⟨hx, ?_⟩
    rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i
  let D : Euc n → Finset (Euc 2) :=
    fun x => if hx : x ∈ vertSet (π '' K) then L ⟨x, hx⟩ else ∅
  let A : Euc n → Finset (Euc (n + 2)) :=
    fun x => if hx : x ∈ vertSet (π '' K) then W ⟨x, hx⟩ else ∅
  have hD : ∀ x : vertSet (π '' K), D x.1 = L x := by
    intro x
    simp [D, x.property]
  have hA : ∀ x : vertSet (π '' K), A x.1 = W x := by
    intro x
    simp [A, x.property]
  have hDu : ∀ x ∈ unmatchedVerts (π '' K) p p, ∀ d ∈ D x, ‖d‖ = 1 := by
    intro x hx
    rw [hD ⟨x, hx.1⟩]
    exact hu _
  have hDr : ∀ x ∈ unmatchedVerts (π '' K) p p, ∀ z ∈ fiber π K x,
      (∃ w ∈ A x, Illuminates K w z) ∨
      ∃ d ∈ D x, RelIlluminates (fiber π K x) (ι d) z := by
    intro x hx
    rw [hD ⟨x, hx.1⟩, hA ⟨x, hx.1⟩]
    exact hrel ⟨x, hx.1⟩
  obtain ⟨c, hc, hmargin⟩ := planar_margin π ι (K := K) hα₀
    (show 0 ≤ 90 - η by linarith) (by linarith)
  let T := (hP.extremePoints_finite.subset
    (Set.sdiff_subset : unmatchedVerts (π '' K) p p ⊆ vertSet (π '' K))).toFinset
  have htilt : illuminationNumber K ≤
      (∑ _i : Fin 0, (∅ : Finset (Euc 2)).card) +
      ∑ x ∈ T, ((D x).card + (A x).card) := by
    apply inward_tilt_global_matching hn (by decide : 1 ≤ 2) π hπ ι hK hB hP
      hfull p p hm (fun _ => ∅) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) D A hDu hDr hc
    intro z hz hnz x y hxy _ _
    have hg := hgap x y hxy
    have hne := small_gap_nonempty (by linarith) hg
    have hu' : ∀ d ∈ L x ∪ L y, ‖d‖ = 1 := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd | hd
      · exact hu x d hd
      · exact hu y d hd
    obtain ⟨d, hd, hneg⟩ := hmargin z (harc z hz hnz) _ hne hu' hg
    rcases Finset.mem_union.mp hd with hd | hd
    · refine ⟨x.1, by simp, Or.inr ⟨hun _ x.property, d, ?_, hneg⟩⟩
      rwa [hD x]
    · refine ⟨y.1, by simp, Or.inr ⟨hun _ y.property, d, ?_, hneg⟩⟩
      rwa [hD y]
  have hcount : T.card = (vertSet (π '' K)).ncard := by
    simpa only [T, mul_zero, add_zero] using unmatched_card hP hm
  have hlt : (∑ x ∈ T, ((D x).card + (A x).card)) < ∑ _x ∈ T, 4 := by
    apply Finset.sum_lt_sum
    · intro x hx
      have hx' : x ∈ unmatchedVerts (π '' K) p p :=
        (Set.Finite.mem_toFinset _).mp hx
      rw [hD ⟨x, hx'.1⟩, hA ⟨x, hx'.1⟩]
      exact hcost _
    · obtain ⟨x, hx⟩ := hsave
      refine ⟨x.1, ?_, ?_⟩
      · exact (Set.Finite.mem_toFinset _).mpr (hun _ x.property)
      · rwa [hD x, hA x]
  calc
    illuminationNumber K ≤ ∑ x ∈ T, ((D x).card + (A x).card) := by
      simpa using htilt
    _ < ∑ _x ∈ T, 4 := hlt
    _ = 4 * (vertSet (π '' K)).ncard := by simp [hcount, mul_comm]

set_option maxHeartbeats 1200000 in
private lemma saving_lists {n : ℕ}
    (π : Euc (n + 2) →ₗ[ℝ] Euc n)
    (ι : Euc 2 ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + 2))}
    (hbip : IsBipartite (polytopeGraph (π '' K)))
    (z : vertSet (π '' K) → Euc (n + 2))
    (hz : ∀ p : vertSet (π '' K), z p ∈ fiber π K p.1)
    (hC : ∀ p, IsConvexBody (ι ⁻¹' fiberInKer π K (z p)))
    {η : ℝ} (p : vertSet (π '' K))
    {U V : Set ℝ} (hd : Disjoint U V)
    (hall : ∀ x, ServedIn (ι ⁻¹' fiberInKer π K (z x)) η U ∧
      ServedIn (ι ⁻¹' fiberInKer π K (z x)) η V)
    {L₀ : Finset (Euc 2)} {W₀ : Finset (Euc (n + 2))}
    (hunit : ∀ d ∈ L₀, ‖d‖ = 1)
    (hcost : L₀.card + W₀.card < 4)
    (hrel : ∀ y ∈ fiber π K p.1, (∃ w ∈ W₀, Illuminates K w y) ∨
      ∃ d ∈ L₀, RelIlluminates (fiber π K p.1) (ι d) y)
    (hmiss : ∀ s, IsMissedStartGain L₀ η s → s ∉ V) :
    ∃ (L : vertSet (π '' K) → Finset (Euc 2))
      (W : vertSet (π '' K) → Finset (Euc (n + 2))),
      (∀ x, ∀ d ∈ L x, ‖d‖ = 1) ∧
      (∀ x : vertSet (π '' K), ∀ y ∈ fiber π K x.1,
        (∃ w ∈ W x, Illuminates K w y) ∨
        ∃ d ∈ L x, RelIlluminates (fiber π K x.1) (ι d) y) ∧
      (∀ x, (L x).card + (W x).card ≤ 4) ∧
      (∃ x, (L x).card + (W x).card < 4) ∧
      ∀ x y, (polytopeGraph (π '' K)).Adj x y →
        circularGapDeg (L x ∪ L y) ≤ 90 - η := by
  obtain ⟨c⟩ := hbip
  let R := fun x => if c x = c p then U else V
  have hM : ∀ x, ∃ M : Finset (Euc 2),
      IsFourUnitIllum (ι ⁻¹' fiberInKer π K (z x)) M ∧
      ∀ s, IsMissedStartGain M η s → s ∈ R x := by
    intro x
    dsimp [R]
    split
    · exact (hall x).1
    · exact (hall x).2
  choose M hMu hMs using hM
  let L := fun x => if x = p then L₀ else M x
  let W := fun x => if x = p then W₀ else ∅
  have hsame : ∀ x, c x = c p →
      ∀ s, IsMissedStartGain (L x) η s → s ∉ V := by
    intro x hx s hs
    by_cases he : x = p
    · subst x
      exact hmiss s (by simpa [L] using hs)
    · have hm := hMs x s (by simpa [L, he] using hs)
      have hu : s ∈ U := by simpa [R, hx] using hm
      exact fun hv => Set.disjoint_left.mp hd hu hv
  have hother : ∀ x, c x ≠ c p →
      ∀ s, IsMissedStartGain (L x) η s → s ∈ V := by
    intro x hx s hs
    have he : x ≠ p := fun h => hx (congrArg c h)
    have hm := hMs x s (by simpa [L, he] using hs)
    simpa [R, hx] using hm
  refine ⟨L, W, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    by_cases he : x = p
    · simpa [L, he] using hunit
    · simpa [L, he] using (hMu x).2.1
  · intro x
    by_cases he : x = p
    · subst x
      simpa [L, W] using hrel
    · have hne : (M x).Nonempty := illum_nonempty (hC x) (hMu x).2.2
      have h := chart_cover π ι (hz x) (hC x) (W := ∅)
        hne (hMu x).2.1 (fun y hy => Or.inr ((hMu x).2.2 y hy))
      simpa only [L, W, ite_eq_right_iff.mpr fun h => False.elim (he h)] using h
  · intro x
    by_cases he : x = p
    · simpa [L, W, he] using hcost.le
    · simp [L, W, he, (hMu x).1]
  · exact ⟨p, by simpa [L, W] using hcost⟩
  · intro x y hxy
    have hne : c x ≠ c y := c.map_rel hxy
    apply gap_le_of_missed_disjoint
    intro s hx hy
    by_cases hxp : c x = c p
    · have hyp : c y ≠ c p := fun h => hne (hxp.trans h.symm)
      exact hsame x hxp s hx (hother y hyp s hy)
    · have hyp : c y = c p := by omega
      exact hsame y hyp s hy (hother x hxp s hx)

set_option maxHeartbeats 1600000 in
private lemma strict_bipartite :
    ∃ a : ℝ, 0 < a ∧ ∀ φ : ℝ, 0 < φ → φ ≤ 90 →
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n)
        (hπ : Function.Surjective π) (K : Set (Euc (n + 2)))
        (hK : IsConvexBody K) (hB : IsConvexBody (π '' K))
        (hP : IsPolytope (π '' K)) (hbip : IsBipartite (polytopeGraph (π '' K)))
        (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
        (α : ℝ) (hα₀ : 0 ≤ α) (hα : α < 90 + a * φ)
        (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
          HasRestrictedNormalArcBound π K z α),
        illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
          IsAffineProductWithBox (r := 2) K (π '' K) := by
  obtain ⟨a, ha, h⟩ := two_band_alternative
  refine ⟨a, ha, ?_⟩
  intro φ hφ hφ' n hn π hπ K hK hB hP hbip hfib α hα₀ hα harc
  obtain ⟨η, hη, hη', halt⟩ := h φ hφ hφ'
  have hη₀ := lt_of_lt_of_le (mul_pos ha hφ) hη
  have hα' : α < 90 + η := by linarith
  obtain ⟨ι, z, hfull, hz⟩ := common_fiber_coordinates π hB hP hfib
  let C := fun p => ι ⁻¹' fiberInKer π K (z p)
  have hC : ∀ p, IsConvexBody (C p) := fun p => (hz p).2.1
  have hw : ∀ p, HasMinLightAngle (C p) φ := fun p => (hz p).2.2
  have hsave : ∀ (p : vertSet (π '' K)) (U V : Set ℝ),
      Disjoint U V →
      (∀ x, ServedIn (C x) η U ∧ ServedIn (C x) η V) →
      ∀ (L₀ : Finset (Euc 2)) (W₀ : Finset (Euc (n + 2))),
        (∀ d ∈ L₀, ‖d‖ = 1) → L₀.card + W₀.card < 4 →
        (∀ y ∈ fiber π K p.1, (∃ w ∈ W₀, Illuminates K w y) ∨
          ∃ d ∈ L₀, RelIlluminates (fiber π K p.1) (ι d) y) →
        (∀ s, IsMissedStartGain L₀ η s → s ∉ V) →
        illuminationNumber K < 4 * (vertSet (π '' K)).ncard := by
    intro p U V hd hall L₀ W₀ hu hc hr hm
    obtain ⟨L, W, hLu, hLr, hLc, hLs, hLg⟩ :=
      saving_lists π ι hbip z (fun x => (hz x).1) hC p hd hall hu hc hr hm
    exact saving_tilt hn π hπ ι hK hB hP hfull L W hLu hLr hLc hLs
      hη₀ hη' hLg hα₀ hα' harc
  by_cases hex : ∃ p, ThreeSaving φ η (C p)
  · left
    obtain ⟨p, U, V, hU, hV, hd, L, hne, hc, hu, hil, hm⟩ := hex
    have hall : ∀ x, ServedIn (C x) η U ∧ ServedIn (C x) η V :=
      fun x => ⟨hU.2.2.2 _ (hC x) (hw x), hV.2.2.2 _ (hC x) (hw x)⟩
    apply hsave p U V hd hall L ∅ hu (by simp; omega) _ hm
    exact chart_cover π ι (hz p).1 (hC p) hne hu
      (fun x hx => Or.inr (hil x hx))
  by_cases hbox : ∀ p : vertSet (π '' K), IsParallelotope (C p) ∧
      ∀ x ∈ vertSet (fiber π K p.1), ∀ y ∈ vertSet (fiber π K p.1),
        x ≠ y → ¬ AreCompatible K x y
  · right
    apply product_rigidity hn (by decide : 1 ≤ 2) π hπ ι hK hB hP
    · intro p hp
      exact ⟨z ⟨p, hp⟩, (hz ⟨p, hp⟩).1, (hbox ⟨p, hp⟩).1⟩
    · intro p hp
      exact (hbox ⟨p, hp⟩).2
  left
  obtain ⟨p, hp⟩ := not_forall.mp hbox
  obtain ⟨u, w, O, hu, _, hamb, hpair⟩ :=
    planar_antipodal_pair_saving hn π hπ ι hK (hz p).1 (hC p) hp
  obtain ⟨U, V, ε, hε, _, _, hd, hwork, hmiss⟩ := halt u hu
  have hall : ∀ x, ServedIn (C x) η U ∧ ServedIn (C x) η V :=
    fun x => hwork _ (hC x) (hw x) (fun hx => hex ⟨x, hx⟩)
  obtain ⟨d, e, hd₁, he₁, hd₂, he₂, hil⟩ := hpair ε hε
  have hunit : ∀ v ∈ ({d, e} : Finset (Euc 2)), ‖v‖ = 1 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hd₁
    · exact he₁
  have hcost : ({d, e} : Finset (Euc 2)).card +
      ({w} : Finset (Euc (n + 2))).card < 4 := by
    have hle := Finset.card_insert_le d ({e} : Finset (Euc 2))
    simp only [Finset.card_singleton] at hle ⊢
    omega
  apply hsave p U V hd hall {d, e} {w} hunit hcost _
    (hmiss d e hd₁ he₁ hd₂ he₂)
  apply chart_cover π ι (hz p).1 (hC p) (by simp) hunit
  intro x hx
  by_cases ho : x ∈ O
  · exact Or.inl ⟨w, by simp, hamb x ho ((hC p).frontier_subset hx)⟩
  · exact Or.inr (hil x ⟨hx, ho⟩)

private lemma rigidity_of_strict_or_product {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Euc (n + 2))} {B : Set (Euc n)}
    (hB : IsConvexBody B) (hP : IsPolytope B)
    (h : illuminationNumber K < 4 * (vertSet B).ncard ∨
      IsAffineProductWithBox (r := 2) K B)
    (hv : (vertSet B).ncard ≤ 2 ^ n) :
    illuminationNumber K ≤ 2 ^ (n + 2) ∧
      (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K) := by
  rcases h with h | h
  · have hlt : illuminationNumber K < 2 ^ (n + 2) := by
      rw [pow_add]
      norm_num
      omega
    exact ⟨hlt.le, ⟨fun he => False.elim (hlt.ne he),
      fun hp => hp.illuminationNumber (by omega)⟩⟩
  · exact (illuminationNumber_le_of_isAffineProductWithBox hn (by decide : 1 ≤ 2)
      hB hP h).2.2 hv

private lemma singleton_compatible {n : ℕ} {B : Set (Euc n)} {x y : Euc n}
    (hx : x ∈ vertSet B) (hy : y ∈ vertSet B)
    (hne : x ≠ y) (hc : AreCompatible B x y) :
    HasCompatibleMatching B 1 := by
  refine ⟨fun _ => x, fun _ => y, fun _ => ⟨hx, hy, hc⟩, ?_⟩
  intro i j hij
  cases i with
  | inl i =>
    cases j with
    | inl j => rw [Subsingleton.elim i j]
    | inr j => exact False.elim (hne hij)
  | inr i =>
    cases j with
    | inl j => exact False.elim (hne hij.symm)
    | inr j => rw [Subsingleton.elim i j]

private lemma base_parallelotope_of_matching_equality {n : ℕ} (hn : 1 ≤ n)
    {B : Set (Euc n)} (hB : IsConvexBody B) (hP : IsPolytope B)
    (hv : (vertSet B).ncard ≤ 2 ^ n)
    (he : 2 ^ (n + 2) ≤ 4 * (vertSet B).ncard)
    (hm : HasCompatibleMatching B 1 → 2 ^ (n + 2) + 1 ≤ 4 * (vertSet B).ncard) :
    IsParallelotope B := by
  have hc : (vertSet B).ncard = 2 ^ n := by
    rw [pow_add] at he
    norm_num at he
    omega
  have hno : ¬ HasCompatibleMatching B 1 := by
    intro h
    have hh := hm h
    rw [hc, pow_add] at hh
    norm_num at hh
    omega
  let X := hP.extremePoints_finite.toFinset
  have hX : (X : Set (Euc n)) = vertSet B := by simp [X, vertSet]
  have hXc : X.card = 2 ^ n := by
    rw [← Set.ncard_coe_finset, hX, hc]
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hXf : (X : Set (Euc n)) ⊆ frontier B := by
    rw [hX]
    exact hB.extremePoints_subset_frontier
  have hanti : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → AreAntipodal B x y := by
    intro x hx y hy hxy
    apply (not_areCompatible_iff_areAntipodal hB (hXf hx) (hXf hy) hxy).mp
    intro hcomp
    have hx' : x ∈ vertSet B := by rw [← hX]; exact hx
    have hy' : y ∈ vertSet B := by rw [← hX]; exact hy
    exact hno (singleton_compatible hx' hy' hxy hcomp)
  exact (danzer_grunbaum hn hB hXf hXc hanti).2.1

private lemma affine_linear_part {n : ℕ} (e : Euc n ≃ᵃ[ℝ] Euc n) (x : Euc n) :
    e x = e.linear x + e 0 := by
  have h := e.map_vadd' (0 : Euc n) x
  change e (x + 0) = e.linear x + e 0 at h
  simpa only [add_zero] using h

private lemma affine_combination {n : ℕ} (e : Euc n ≃ᵃ[ℝ] Euc n)
    (x y : Euc n) {a b : ℝ} (hab : a + b = 1) :
    e (a • x + b • y) = a • e x + b • e y := by
  rw [affine_linear_part e (a • x + b • y), affine_linear_part e x,
    affine_linear_part e y, map_add, map_smul, map_smul]
  have hb : b = 1 - a := by linarith
  subst b
  module

private lemma parallelotope_corner {n : ℕ} (e : Euc n ≃ᵃ[ℝ] Euc n)
    (p : vertSet (e '' unitCube n)) :
    ∃ b : Fin n → Bool, e (cubeCorner b) = p.1 := by
  have hp : e.symm p.1 ∈ unitCube n := by
    obtain ⟨x, hx, he⟩ := p.property.1
    rw [← he, e.symm_apply_apply]
    exact hx
  have hext : e.symm p.1 ∈ (unitCube n).extremePoints ℝ := by
    refine ⟨hp, ?_⟩
    intro x hx y hy hxy
    obtain ⟨a, b, ha, hb, hab, he⟩ := hxy
    have hs : p.1 ∈ openSegment ℝ (e x) (e y) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      rw [← affine_combination e x y hab, he, e.apply_symm_apply]
    apply e.injective
    try rw [e.apply_symm_apply]
    exact p.property.2 ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hs
  rw [unitCube_extremePoints_eq] at hext
  obtain ⟨b, hb⟩ := hext
  exact ⟨b, by rw [hb, e.apply_symm_apply]⟩

set_option maxHeartbeats 800000 in
private lemma adjacent_corners_differ_once {n : ℕ}
    (e : Euc n ≃ᵃ[ℝ] Euc n)
    {p q : vertSet (e '' unitCube n)}
    {b c : Fin n → Bool}
    (hp : e (cubeCorner b) = p.1) (hq : e (cubeCorner c) = q.1)
    (hadj : (polytopeGraph (e '' unitCube n)).Adj p q) :
    ∃ i : Fin n, b i ≠ c i ∧ ∀ j, j ≠ i → b j = c j := by
  obtain ⟨hpq, f, hf⟩ := hadj
  have hdiff : ∃ i, b i ≠ c i := by
    by_contra! h
    apply hpq
    rw [← hp, ← hq, funext h]
  obtain ⟨i, hi⟩ := hdiff
  let u := fun j => if j = i then c j else b j
  let v := fun j => if j = i then b j else c j
  have hsum : cubeCorner u + cubeCorner v = cubeCorner b + cubeCorner c := by
    ext j
    by_cases hj : j = i
    · subst j
      simp [cubeCorner, u, v, add_comm]
    · simp [cubeCorner, u, v, hj]
  have hsum' : e (cubeCorner u) + e (cubeCorner v) = p.1 + q.1 := by
    rw [← hp, ← hq, affine_linear_part e (cubeCorner u),
      affine_linear_part e (cubeCorner v), affine_linear_part e (cubeCorner b),
      affine_linear_part e (cubeCorner c)]
    rw [add_add_add_comm, ← map_add, hsum, map_add]
    abel
  have hmaxp : ∀ y ∈ e '' unitCube n, f y ≤ f p.1 := by
    have h : p.1 ∈ {x ∈ e '' unitCube n | ∀ y ∈ e '' unitCube n, f y ≤ f x} := by
      rw [hf]
      exact left_mem_segment ℝ _ _
    exact h.2
  have hmaxq : ∀ y ∈ e '' unitCube n, f y ≤ f q.1 := by
    have h : q.1 ∈ {x ∈ e '' unitCube n | ∀ y ∈ e '' unitCube n, f y ≤ f x} := by
      rw [hf]
      exact right_mem_segment ℝ _ _
    exact h.2
  have hu : e (cubeCorner u) ∈ e '' unitCube n :=
    ⟨_, cubeCorner_mem_unitCube u, rfl⟩
  have hv : e (cubeCorner v) ∈ e '' unitCube n :=
    ⟨_, cubeCorner_mem_unitCube v, rfl⟩
  have hseg : e (cubeCorner u) ∈ segment ℝ p.1 q.1 := by
    rw [← hf]
    refine ⟨hu, ?_⟩
    intro y hy
    have h := congrArg f hsum'
    rw [map_add, map_add] at h
    linarith [hmaxp y hy, hmaxq _ hv]
  obtain ⟨a, d, ha, hd, had, he⟩ := hseg
  rw [← hp, ← hq, ← affine_combination e _ _ had] at he
  have he' := e.injective he
  have hcoord := congrArg (fun x : Euc n => x i) he'
  have ha₀ : a = 0 := by
    cases hb : b i <;> cases hc : c i <;>
      simp [cubeCorner, u, hb, hc] at hi hcoord <;> linarith
  have hd₁ : d = 1 := by linarith
  rw [ha₀, hd₁, zero_smul, one_smul, zero_add] at he'
  have hcu := cubeCorner_injective n he'
  refine ⟨i, hi, ?_⟩
  intro j hj
  have h := congrFun hcu j
  simpa [u, hj] using h.symm

private lemma parity_of_single_change {n : ℕ} {b c : Fin n → Bool}
    (h : ∃ i, b i ≠ c i ∧ ∀ j, j ≠ i → b j = c j) :
    (∑ j, if b j then (1 : ℕ) else 0) % 2 ≠
      (∑ j, if c j then (1 : ℕ) else 0) % 2 := by
  obtain ⟨i, hi, hrest⟩ := h
  have he : (∑ j ∈ Finset.univ.erase i, if b j then (1 : ℕ) else 0) =
      ∑ j ∈ Finset.univ.erase i, if c j then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hrest j (Finset.mem_erase.mp hj).1]
  have hsum (f : Fin n → Bool) :
      (∑ j, if f j then (1 : ℕ) else 0) =
        (∑ j ∈ Finset.univ.erase i, if f j then (1 : ℕ) else 0) +
          (if f i then 1 else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  rw [hsum b, hsum c, he]
  cases hb : b i <;> cases hc : c i <;>
    simp [hb, hc] at hi ⊢ <;> omega

private lemma parallelotope_bipartite {n : ℕ} (hn : 1 ≤ n) {B : Set (Euc n)}
    (hB : IsParallelotope B) : IsBipartite (polytopeGraph B) := by
  obtain ⟨e, rfl⟩ := hB
  choose b hb using parallelotope_corner e
  let color : vertSet (e '' unitCube n) → Fin 2 := fun p =>
    ⟨(∑ j, if b p j then (1 : ℕ) else 0) % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨⟨color, ?_⟩⟩
  intro p q hpq
  have h := adjacent_corners_differ_once e (hb p) (hb q) hpq
  intro he
  exact parity_of_single_change h (congrArg Fin.val he)

private lemma rigidity_from_matching {n : ℕ} (hn : 1 ≤ n)
    {K : Set (Euc (n + 2))} {B : Set (Euc n)}
    (hB : IsConvexBody B) (hP : IsPolytope B)
    (hbound : illuminationNumber K ≤ 4 * (vertSet B).ncard)
    (hmatch : HasCompatibleMatching B 1 →
      illuminationNumber K + 1 ≤ 4 * (vertSet B).ncard)
    (hstrict : IsBipartite (polytopeGraph B) →
      illuminationNumber K < 4 * (vertSet B).ncard ∨
        IsAffineProductWithBox (r := 2) K B)
    (hv : (vertSet B).ncard ≤ 2 ^ n) :
    illuminationNumber K ≤ 2 ^ (n + 2) ∧
      (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K) := by
  have hle : illuminationNumber K ≤ 2 ^ (n + 2) := by
    rw [pow_add]
    norm_num
    omega
  refine ⟨hle, ?_, fun hp => hp.illuminationNumber (by omega)⟩
  intro he
  have hb := base_parallelotope_of_matching_equality hn hB hP hv
    (by rw [← he]; exact hbound)
    (fun h => by rw [← he]; exact hmatch h)
  exact (rigidity_of_strict_or_product hn hB hP
    (hstrict (parallelotope_bipartite hn hb)) hv).2.mp he

set_option maxHeartbeats 1200000 in
/-- **Theorem 3.5(a)–(b):** Two-color (`φ₂ = 0°`) and three-color (`φ₃ = 45°`) exact transitions,
common 7-ray cover with sharp `Θ(φ)` gain, compatible-matching savings, and parallelotope rigidity. -/
theorem thm_chromatic_23_proof :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ((∀ φ : ℝ, 0 < φ → φ ≤ 90 →
          c * φ ≤ deltaChromatic 2 φ ∧ deltaChromatic 2 φ ≤ C * φ ∧
          (∀ C₁ C₂ : Set (Euc 2), IsConvexBody C₁ → IsConvexBody C₂ →
            HasMinLightAngle C₁ φ → HasMinLightAngle C₂ φ →
            ∃ L : Finset (Euc 2), L.card ≤ 7 ∧ (∀ u ∈ L, ‖u‖ = 1) ∧
              IlluminatesSet C₁ L (frontier C₁) ∧ IlluminatesSet C₂ L (frontier C₂) ∧
              circularGapDeg L ≤ 90 - φ / 40) ∧
          (∃ C₁ C₂ : Set (Euc 2), IsConvexBody C₁ ∧ IsConvexBody C₂ ∧
            HasMinLightAngle C₁ φ ∧ HasMinLightAngle C₂ φ ∧
            ∀ L : Finset (Euc 2), L.card ≤ 7 → (∀ u ∈ L, ‖u‖ = 1) →
              IlluminatesSet C₁ L (frontier C₁) → IlluminatesSet C₂ L (frontier C₂) →
              90 - C * φ ≤ circularGapDeg L)) ∧
        (∀ φ : ℝ, 0 < φ → φ ≤ 90 →
          ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
            (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
            (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
            (hbip : IsBipartite (polytopeGraph (π '' K)))
            (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
            {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
            (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + c * φ)
            (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
              HasRestrictedNormalArcBound π K z α),
            illuminationNumber K + m ≤ 4 * (vertSet (π '' K)).ncard ∧
            (illuminationNumber K < 4 * (vertSet (π '' K)).ncard ∨
              IsAffineProductWithBox (r := 2) K (π '' K)) ∧
            ((vertSet (π '' K)).ncard ≤ 2 ^ n →
              illuminationNumber K ≤ 2 ^ (n + 2) ∧
              (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)))) ∧
      ((∀ φ : ℝ, 0 < φ → φ ≤ 45 → deltaChromatic 3 φ = 0) ∧
        (∀ φ : ℝ, 45 < φ → φ ≤ 90 →
          c * (φ - 45) ≤ deltaChromatic 3 φ ∧ deltaChromatic 3 φ ≤ C * (φ - 45)) ∧
        (∀ φ : ℝ, 45 < φ → φ ≤ 90 →
          ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
            (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
            (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
            (hcol : (polytopeGraph (π '' K)).Colorable 3)
            (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
            {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
            (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 90 + c * (φ - 45))
            (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
              HasRestrictedNormalArcBound π K z α),
            illuminationNumber K + m ≤ 4 * (vertSet (π '' K)).ncard ∧
            ((vertSet (π '' K)).ncard ≤ 2 ^ n →
              illuminationNumber K ≤ 2 ^ (n + 2) ∧
              (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)))) := by
  obtain ⟨a₂, ha₂, h₂⟩ := two_bands
  obtain ⟨a₃, ha₃, h₃⟩ := three_bands
  obtain ⟨aₛ, haₛ, hₛ⟩ := strict_bipartite
  let c := min (min a₂ a₃) (min aₛ (1 / 40))
  have hc : 0 < c := lt_min (lt_min ha₂ ha₃) (lt_min haₛ (by norm_num))
  have hc₂ : c ≤ a₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hc₃ : c ≤ a₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hcₛ : c ≤ aₛ := (min_le_right _ _).trans (min_le_left _ _)
  have hc₄ : c ≤ 1 / 40 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, 2, hc, by norm_num, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro φ hφ hφ'
    obtain ⟨η, hη, hη', hbands⟩ := h₂ φ hφ hφ'
    have hlow := bands_delta (by decide : 2 ≤ 2) hη'.le hbands
    refine ⟨(mul_le_mul_of_nonneg_right hc₂ hφ.le).trans (hη.trans hlow),
      ?_, common_seven hφ hφ', seven_sharp hφ hφ'⟩
    linarith [two_upper hφ hφ']
  · intro φ hφ hφ' n hn π hπ K hK hB hP hbip hfib m hm α hα₀ hα harc
    obtain ⟨η, hη, hη', hbands⟩ := h₂ φ hφ hφ'
    have hη₀ := lt_of_lt_of_le (mul_pos ha₂ hφ) hη
    have hα₁ : α < 90 + η := by
      linarith [mul_le_mul_of_nonneg_right hc₂ hφ.le]
    have hα₂ : α < 90 + φ / 40 := by
      linarith [mul_le_mul_of_nonneg_right hc₄ hφ.le]
    have hαₛ : α < 90 + aₛ * φ := by
      linarith [mul_le_mul_of_nonneg_right hcₛ hφ.le]
    have hstrict := hₛ φ hφ hφ' hn π hπ K hK hB hP hbip hfib α hα₀ hαₛ harc
    exact ⟨matching_bound hn π hπ hK hB hP hbip hφ hφ' hη₀ hη' hbands
      (common_seven hφ hφ') hfib hm hα₀ hα₁ hα₂ harc,
      hstrict, rigidity_of_strict_or_product hn hB hP hstrict⟩
  · intro φ _ hφ
    exact three_zero hφ
  · intro φ hφ hφ'
    obtain ⟨η, hη, hη', hbands⟩ := h₃ φ hφ hφ'
    have hlow := bands_delta (by decide : 2 ≤ 3) hη'.le hbands
    exact ⟨(mul_le_mul_of_nonneg_right hc₃ (by linarith : 0 ≤ φ - 45)).trans
      (hη.trans hlow), three_upper_aux hφ.le hφ'⟩
  · intro φ hφ hφ' n hn π hπ K hK hB hP hcol hfib m hm α hα₀ hα harc
    have hφ₀ : 0 < φ := by linarith
    have hτ : 0 < φ - 45 := by linarith
    obtain ⟨η, hη, hη', hbands⟩ := h₃ φ hφ hφ'
    have hη₀ := lt_of_lt_of_le (mul_pos ha₃ hτ) hη
    have hα₁ : α < 90 + η := by
      linarith [mul_le_mul_of_nonneg_right hc₃ hτ.le]
    have hα₂ : α < 90 + φ / 40 := by
      linarith [mul_le_mul_of_nonneg_right hc₄ hτ.le]
    have hαₛ : α < 90 + aₛ * φ := by
      linarith [mul_le_mul_of_nonneg_right hcₛ hτ.le]
    have hbound : ∀ {k : ℕ}, HasCompatibleMatching (π '' K) k →
        illuminationNumber K + k ≤ 4 * (vertSet (π '' K)).ncard := by
      intro k hk
      exact matching_bound hn π hπ hK hB hP hcol hφ₀ hφ' hη₀ hη' hbands
        (common_seven hφ₀ hφ') hfib hk hα₀ hα₁ hα₂ harc
    have hmatch := hbound hm
    refine ⟨hmatch, rigidity_from_matching hn hB hP (by omega) (fun h => hbound h) ?_⟩
    intro hbip
    exact hₛ φ hφ₀ hφ' hn π hπ K hK hB hP hbip hfib α hα₀ hαₛ harc

end HadwigerChromatic.Planar
