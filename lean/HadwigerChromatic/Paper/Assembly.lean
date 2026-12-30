-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.PlanarCross
public import HadwigerChromatic.Planar.Sixty
public import HadwigerChromatic.Planar.Chromatic23
public import HadwigerChromatic.Planar.Chromatic456

/-!
# Assembly of Headline Planar Theorems (`thm_chromatic`, `thm_main_planar`)

Complete assembly of:
- `thm_chromatic_proof` (Theorem 3.5) from `Planar.thm_chromatic_23_proof` and
  `Planar.thm_chromatic_456_proof`.
- `thm_main_planar_proof` (Theorem 1.1) from `Planar.thm_sixty_proof` and `thm_chromatic_proof`.
-/

open Set Finset
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.Paper

/-! ## Helper lemmas for assembly -/

private lemma hasCompatibleMatching_zero {n : ℕ} (B : Set (Euc n)) :
    HasCompatibleMatching B 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i => i.elim0,
    fun x _ => by cases x with | inl i => exact i.elim0 | inr i => exact i.elim0⟩

private lemma top_hasEdge {q : ℕ} (hq : 2 ≤ q) : HasEdge (⊤ : SimpleGraph (Fin q)) :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩

private lemma top_colorable (q : ℕ) : (⊤ : SimpleGraph (Fin q)).Colorable q :=
  ⟨SimpleGraph.Coloring.mk id fun h => h⟩

private lemma top_not_colorable_lt {q k : ℕ} (hk : k < q) :
    ¬ (⊤ : SimpleGraph (Fin q)).Colorable k := by
  rintro ⟨c⟩
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact c.valid (show (⊤ : SimpleGraph (Fin q)).Adj i j from hne) hij
  have hle := Fintype.card_le_of_injective c hinj
  simp only [Fintype.card_fin] at hle
  omega

private lemma finChromaticNumber_top (q : ℕ) :
    finChromaticNumber (⊤ : SimpleGraph (Fin q)) = q := by
  unfold finChromaticNumber
  apply le_antisymm
  · exact Nat.sInf_le (top_colorable q)
  · apply le_csInf ⟨q, top_colorable q⟩
    intro k hk
    by_contra hlt
    push Not at hlt
    exact top_not_colorable_lt hlt hk

private lemma circularGapDeg_nonneg (L : Finset (Euc 2)) : 0 ≤ circularGapDeg L := by
  unfold circularGapDeg
  refine le_csSup ⟨360, fun _ ht => ht.2.1⟩ ⟨le_rfl, by norm_num, 0, ?_⟩
  rw [Set.disjoint_left]
  rintro _ _ ⟨θ, ⟨h1, h2⟩, _⟩
  linarith

private lemma circularGapDeg_le_360 (L : Finset (Euc 2)) : circularGapDeg L ≤ 360 := by
  unfold circularGapDeg
  refine csSup_le ?_ (fun _ ht => ht.2.1)
  refine ⟨0, le_rfl, by norm_num, 0, ?_⟩
  rw [Set.disjoint_left]; rintro _ _ ⟨θ, ⟨h1, h2⟩, _⟩; linarith

private lemma circularGapDeg_anti {L₁ L₂ : Finset (Euc 2)} (h : L₁ ⊆ L₂) :
    circularGapDeg L₂ ≤ circularGapDeg L₁ := by
  unfold circularGapDeg
  refine csSup_le ?_ ?_
  · refine ⟨0, le_rfl, by norm_num, 0, ?_⟩
    rw [Set.disjoint_left]; rintro _ _ ⟨θ, ⟨h1, h2⟩, _⟩; linarith
  · rintro g ⟨hg0, hg360, a, hdisj⟩
    exact le_csSup ⟨360, fun _ ht => ht.2.1⟩ ⟨hg0, hg360, a, hdisj.mono_left (Finset.coe_subset.mpr h)⟩

private lemma openArcDeg_mono {a g₁ g₂ : ℝ} (h : g₁ ≤ g₂) :
    openArcDeg a g₁ ⊆ openArcDeg a g₂ := by
  rintro v ⟨θ, ⟨h1, h2⟩, rfl⟩
  exact ⟨θ, ⟨h1, by linarith⟩, rfl⟩

private lemma exists_fourUnitIllum_gap_le {C : Set (Euc 2)} (hC : IsConvexBody C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Finset (Euc 2), IsFourUnitIllum C L ∧ circularGapDeg L ≤ 90 + ε := by
  obtain ⟨θ, hcross⟩ := planar_orthogonal_cross hC
  let δ₀ : ℝ := min (ε / 4) 1
  have hδ₀ : 0 < δ₀ := lt_min (by linarith) one_pos
  obtain ⟨φ, δ, hδ, hφ_near, hφ_ill⟩ := hcross δ₀ hδ₀
  let L : Finset (Euc 2) := Finset.univ.image (fun k : Fin 4 => unitVecDeg (φ k))
  have hcard : L.card = 4 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro i j hij
      by_contra hne
      have hi : |φ i - (θ + 90 * (i : ℝ))| < 1 := lt_of_lt_of_le (hφ_near i) (min_le_right _ _)
      have hj : |φ j - (θ + 90 * (j : ℝ))| < 1 := lt_of_lt_of_le (hφ_near j) (min_le_right _ _)
      dsimp only at hij
      have hinner : inner ℝ (unitVecDeg (φ i)) (unitVecDeg (φ j)) = 1 := by
        rw [hij, real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
      rw [unitVecDeg_inner] at hinner
      have hdiff : |(φ i - φ j) - 90 * ((i : ℝ) - (j : ℝ))| < 2 := by
        have h1 : (φ i - φ j) - 90 * ((i : ℝ) - (j : ℝ)) =
            (φ i - (θ + 90 * (i : ℝ))) - (φ j - (θ + 90 * (j : ℝ))) := by ring
        rw [h1]
        calc |(φ i - (θ + 90 * (i : ℝ))) - (φ j - (θ + 90 * (j : ℝ)))|
            ≤ |φ i - (θ + 90 * (i : ℝ))| + |φ j - (θ + 90 * (j : ℝ))| := abs_sub _ _
          _ < 1 + 1 := add_lt_add hi hj
          _ = 2 := by norm_num
      have hcos_lt : Real.cos (degToRad (φ i - φ j)) < 1 := by
        have habs_lo : 88 < |φ i - φ j| := by
          have hgap : 90 ≤ |90 * ((i : ℝ) - (j : ℝ))| := by
            fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
          have htri := abs_sub_abs_le_abs_sub (90 * ((i : ℝ) - (j : ℝ))) (φ i - φ j)
          rw [abs_sub_comm (90 * ((i : ℝ) - (j : ℝ))) (φ i - φ j)] at htri
          linarith
        have habs_hi : |φ i - φ j| < 272 := by
          have hgap : |90 * ((i : ℝ) - (j : ℝ))| ≤ 270 := by
            fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
          have htri := abs_sub_abs_le_abs_sub (φ i - φ j) (90 * ((i : ℝ) - (j : ℝ)))
          linarith
        rw [← Real.cos_abs]
        have hrad_pos : 0 < |degToRad (φ i - φ j)| := by
          unfold degToRad; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 180)]
          have : (0 : ℝ) < Real.pi / 180 := by positivity
          nlinarith
        have hrad_lt : |degToRad (φ i - φ j)| < 2 * Real.pi := by
          unfold degToRad; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 180)]
          nlinarith [Real.pi_pos]
        by_cases hle : |degToRad (φ i - φ j)| ≤ Real.pi
        · calc Real.cos |degToRad (φ i - φ j)|
              < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hrad_pos.le, hle⟩ hrad_pos
            _ = 1 := Real.cos_zero
        · push Not at hle
          rw [show Real.cos |degToRad (φ i - φ j)| = Real.cos (2 * Real.pi - |degToRad (φ i - φ j)|) by
            rw [Real.cos_two_pi_sub]]
          calc Real.cos (2 * Real.pi - |degToRad (φ i - φ j)|)
              < Real.cos 0 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
                ⟨by linarith, by linarith⟩ (by linarith)
            _ = 1 := Real.cos_zero
      linarith
  refine ⟨L, ⟨hcard.le, fun u hu => by
      rcases Finset.mem_image.mp hu with ⟨k, _, rfl⟩; exact unitVecDeg_norm _,
    hφ_ill φ (fun k => by simpa using hδ)⟩, ?_⟩
  apply csSup_le
  · refine ⟨0, le_rfl, by norm_num, 0, ?_⟩
    rw [Set.disjoint_left]; rintro _ _ ⟨t, ⟨h1, h2⟩, _⟩; linarith
  · rintro g ⟨_, _, a, hdisj⟩
    by_contra hgt
    push Not at hgt
    let m : ℤ := ⌊(a + ε / 2 - θ) / 90⌋ + 1
    have hmod_lt : m.emod 4 < 4 := Int.emod_lt_of_pos m (by norm_num)
    let k : Fin 4 := ⟨(m.emod 4).toNat, by omega⟩
    let q : ℤ := m / 4
    have hm_eq : (m : ℝ) = 4 * (q : ℝ) + (k : ℝ) := by
      have hnn : 0 ≤ m % 4 := Int.emod_nonneg m (by norm_num)
      have : m = 4 * q + ((m % 4).toNat : ℤ) := by dsimp [q]; omega
      exact_mod_cast this
    let ψ : ℝ := φ k + 360 * (q : ℝ)
    have hψ_mem : unitVecDeg ψ ∈ L := by
      have heq : unitVecDeg ψ = unitVecDeg (φ k) := by
        have harg : degToRad ψ = degToRad (φ k) + (q : ℝ) * (2 * Real.pi) := by
          dsimp [ψ, degToRad]; ring
        ext i; fin_cases i
        · change Real.cos (degToRad ψ) = Real.cos (degToRad (φ k))
          rw [harg, Real.cos_add_int_mul_two_pi]
        · change Real.sin (degToRad ψ) = Real.sin (degToRad (φ k))
          rw [harg, Real.sin_add_int_mul_two_pi]
      rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hnear := lt_of_lt_of_le (hφ_near k) (min_le_left _ _)
    have hψ_near : |ψ - (θ + 90 * (m : ℝ))| < ε / 4 := by
      have : ψ - (θ + 90 * (m : ℝ)) = φ k - (θ + 90 * (k : ℝ)) := by
        dsimp [ψ]; rw [hm_eq]; ring
      rwa [this]
    have hm_lo : (a + ε / 2 - θ) / 90 < (m : ℝ) := by
      dsimp [m]; push_cast; exact Int.lt_floor_add_one _
    have hm_hi : (m : ℝ) ≤ (a + ε / 2 - θ) / 90 + 1 := by
      dsimp [m]; push_cast; linarith [Int.floor_le ((a + ε / 2 - θ) / 90)]
    rw [abs_lt] at hψ_near
    have hψ_gt : a < ψ := by linarith
    have hψ_lt : ψ < a + g := by linarith
    exact Set.disjoint_left.mp hdisj hψ_mem ⟨ψ, ⟨hψ_gt, hψ_lt⟩, rfl⟩

private lemma bodyGapAngle_le_90 {V : Type*} (G : SimpleGraph V) (hG : HasEdge G) (φ : ℝ) :
    bodyGapAngle φ G ≤ 90 := by
  by_cases hne : {t : ℝ | ∃ C : V → Set (Euc 2),
      (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
      t = sInf {m : ℝ | ∃ L : V → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m = maxEdgeGap G L}}.Nonempty
  · apply csSup_le hne
    rintro t ⟨C, hC, rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    have hchoose : ∀ u : V, ∃ L : Finset (Euc 2), IsFourUnitIllum (C u) L ∧ circularGapDeg L ≤ 90 + ε :=
      fun u => exists_fourUnitIllum_gap_le (hC u).1 hε
    choose L hL_ill hL_gap using hchoose
    have hmax_le : maxEdgeGap G L ≤ 90 + ε := by
      obtain ⟨u₀, v₀, huv₀⟩ := hG
      unfold maxEdgeGap
      refine csSup_le ⟨circularGapDeg (L u₀ ∪ L v₀), u₀, v₀, huv₀, rfl⟩ ?_
      rintro g ⟨u, v, _, rfl⟩
      exact (circularGapDeg_anti Finset.subset_union_left).trans (hL_gap u)
    have hbdd : BddBelow {m : ℝ | ∃ L' : V → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L' u)) ∧ m = maxEdgeGap G L'} := by
      refine ⟨0, ?_⟩
      rintro m ⟨L', _, rfl⟩
      obtain ⟨u₀, v₀, huv₀⟩ := hG
      unfold maxEdgeGap
      exact (circularGapDeg_nonneg _).trans
        (le_csSup ⟨360, by rintro _ ⟨u, v, _, rfl⟩; exact circularGapDeg_le_360 _⟩
          ⟨u₀, v₀, huv₀, rfl⟩)
    exact (csInf_le hbdd ⟨L, hL_ill, rfl⟩).trans hmax_le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    unfold bodyGapAngle
    rw [hne, Real.sSup_empty]
    norm_num

private lemma deltaBodyAngle_nonneg {V : Type*} (G : SimpleGraph V) (hG : HasEdge G) (φ : ℝ) :
    0 ≤ deltaBodyAngle φ G := by
  unfold deltaBodyAngle
  linarith [bodyGapAngle_le_90 G hG φ]

private lemma obstruction_of_deltaBodyAngle_lt {m : ℕ} (G : SimpleGraph (Fin m)) (hG : HasEdge G)
    {φ δ : ℝ} (hδ : 0 < δ) (hδ180 : δ < 180) (hlt : deltaBodyAngle φ G < δ / 2) :
    ∃ C : Fin m → Set (Euc 2),
      (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
      ∀ L : Fin m → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) →
        ∃ u v : Fin m, G.Adj u v ∧ ∃ a : ℝ,
          Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a (90 - δ)) := by
  unfold deltaBodyAngle at hlt
  have hgt : 90 - δ / 2 < bodyGapAngle φ G := by linarith
  have hne : {t : ℝ | ∃ C : Fin m → Set (Euc 2),
      (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
      t = sInf {m' : ℝ | ∃ L : Fin m → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m' = maxEdgeGap G L}}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    unfold bodyGapAngle at hgt
    rw [hemp, Real.sSup_empty] at hgt
    linarith
  have hbdd_sup : BddAbove {t : ℝ | ∃ C : Fin m → Set (Euc 2),
      (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) φ) ∧
      t = sInf {m' : ℝ | ∃ L : Fin m → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L u)) ∧ m' = maxEdgeGap G L}} := by
    refine ⟨90, ?_⟩
    rintro t ⟨C, hC, rfl⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    have hchoose : ∀ u : Fin m, ∃ L : Finset (Euc 2), IsFourUnitIllum (C u) L ∧ circularGapDeg L ≤ 90 + ε :=
      fun u => exists_fourUnitIllum_gap_le (hC u).1 hε
    choose L hL_ill hL_gap using hchoose
    have hmax_le : maxEdgeGap G L ≤ 90 + ε := by
      obtain ⟨u₀, v₀, huv₀⟩ := hG
      unfold maxEdgeGap
      refine csSup_le ⟨circularGapDeg (L u₀ ∪ L v₀), u₀, v₀, huv₀, rfl⟩ ?_
      rintro g ⟨u, v, _, rfl⟩
      exact (circularGapDeg_anti Finset.subset_union_left).trans (hL_gap u)
    have hbdd : BddBelow {m' : ℝ | ∃ L' : Fin m → Finset (Euc 2),
        (∀ u, IsFourUnitIllum (C u) (L' u)) ∧ m' = maxEdgeGap G L'} := by
      refine ⟨0, ?_⟩
      rintro x ⟨L', _, rfl⟩
      obtain ⟨u₀, v₀, huv₀⟩ := hG
      unfold maxEdgeGap
      exact (circularGapDeg_nonneg _).trans
        (le_csSup ⟨360, by rintro _ ⟨u, v, _, rfl⟩; exact circularGapDeg_le_360 _⟩
          ⟨u₀, v₀, huv₀, rfl⟩)
    exact (csInf_le hbdd ⟨L, hL_ill, rfl⟩).trans hmax_le
  obtain ⟨t, ⟨C, hC, rfl⟩, ht_gt⟩ := (lt_csSup_iff hbdd_sup hne).mp hgt
  refine ⟨C, hC, fun L hL => ?_⟩
  have hbdd_inf : BddBelow {m' : ℝ | ∃ L' : Fin m → Finset (Euc 2),
      (∀ u, IsFourUnitIllum (C u) (L' u)) ∧ m' = maxEdgeGap G L'} := by
    refine ⟨0, ?_⟩
    rintro x ⟨L', _, rfl⟩
    obtain ⟨u₀, v₀, huv₀⟩ := hG
    unfold maxEdgeGap
    exact (circularGapDeg_nonneg _).trans
      (le_csSup ⟨360, by rintro _ ⟨u, v, _, rfl⟩; exact circularGapDeg_le_360 _⟩
        ⟨u₀, v₀, huv₀, rfl⟩)
  have hmax_gt : 90 - δ / 2 < maxEdgeGap G L := lt_of_lt_of_le ht_gt (csInf_le hbdd_inf ⟨L, hL, rfl⟩)
  obtain ⟨u₀, v₀, huv₀⟩ := hG
  have hne_e : {g : ℝ | ∃ u v : Fin m, G.Adj u v ∧ g = circularGapDeg (L u ∪ L v)}.Nonempty :=
    ⟨circularGapDeg (L u₀ ∪ L v₀), u₀, v₀, huv₀, rfl⟩
  have hbdd_e : BddAbove {g : ℝ | ∃ u v : Fin m, G.Adj u v ∧ g = circularGapDeg (L u ∪ L v)} :=
    ⟨360, by rintro _ ⟨u, v, _, rfl⟩; exact circularGapDeg_le_360 _⟩
  obtain ⟨g₀, ⟨u, v, huv, rfl⟩, hg₀_gt⟩ := (lt_csSup_iff hbdd_e hne_e).mp hmax_gt
  have hne_g : {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧ ∃ a : ℝ, Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a g)}.Nonempty :=
    ⟨0, le_rfl, by norm_num, 0, by rw [Set.disjoint_left]; rintro _ _ ⟨t, ⟨h1, h2⟩, _⟩; linarith⟩
  have hbdd_g : BddAbove {g : ℝ | 0 ≤ g ∧ g ≤ 360 ∧ ∃ a : ℝ, Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a g)} :=
    ⟨360, fun _ ht => ht.2.1⟩
  obtain ⟨g₁, ⟨_, _, a, hdisj⟩, hg₁_gt⟩ :=
    (lt_csSup_iff hbdd_g hne_g).mp (show 90 - δ < circularGapDeg (L u ∪ L v) by linarith)
  exact ⟨u, v, huv, a, hdisj.mono_right (openArcDeg_mono hg₁_gt.le)⟩

/-! ## Assembled Main Theorems -/

/-- Assembly of **Theorem 3.5 (`thm:chromatic`)** from `Chromatic23` and `Chromatic456`. -/
theorem thm_chromatic_proof :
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
              (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K)))) ∧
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
  obtain ⟨c₁, C₁, hc₁, hC₁, h2, h3⟩ := Planar.thm_chromatic_23_proof
  obtain ⟨c₂, C₂, hc₂, hC₂, h4, h5, h6⟩ := Planar.thm_chromatic_456_proof
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), ?_, ?_, ?_, ?_, h6⟩
  · refine ⟨fun φ hφ0 hφ90 => ?_, fun φ hφ0 hφ90 n hn π hπ K hK hBb hBp hbip hfib m hm α hα0 hα harc => ?_⟩
    · obtain ⟨hlo, hhi, hcov, hsharp⟩ := h2.1 φ hφ0 hφ90
      refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hφ0.le).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hφ0.le), hcov, ?_⟩
      obtain ⟨C₁', C₂', h1, h2', h3', h4', h5'⟩ := hsharp
      refine ⟨C₁', C₂', h1, h2', h3', h4', fun L hL1 hL2 hL3 hL4 => ?_⟩
      have hle := h5' L hL1 hL2 hL3 hL4
      have : C₁ * φ ≤ max C₁ C₂ * φ := mul_le_mul_of_nonneg_right (le_max_left _ _) hφ0.le
      linarith
    · exact h2.2 φ hφ0 hφ90 hn π hπ K hK hBb hBp hbip hfib hm α hα0
        (lt_of_lt_of_le hα (by nlinarith [min_le_left c₁ c₂])) harc
  · refine ⟨h3.1, fun φ hφ45 hφ90 => ?_, fun φ hφ45 hφ90 n hn π hπ K hK hBb hBp hcol hfib m hm α hα0 hα harc => ?_⟩
    · obtain ⟨hlo, hhi⟩ := h3.2.1 φ hφ45 hφ90
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))⟩
    · exact h3.2.2 φ hφ45 hφ90 hn π hπ K hK hBb hBp hcol hfib hm α hα0
        (lt_of_lt_of_le hα (by nlinarith [min_le_left c₁ c₂])) harc
  · refine ⟨fun φ hφ hφ90 => (mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans (h4.1 φ hφ hφ90),
      fun φ hφ hφ90 n hn π hπ K hK hBb hBp hcol hfib m hm α hα0 hα harc =>
        h4.2 φ hφ hφ90 hn π hπ K hK hBb hBp hcol hfib hm α hα0
          (lt_of_lt_of_le hα (by nlinarith [min_le_right c₁ c₂])) harc⟩
  · refine ⟨h5.1, fun φ hφ54 hφ90 => ?_, fun φ hφ54 hφ90 n hn π hπ K hK hBb hBp hcol hfib m hm α hα0 hα harc => ?_⟩
    · obtain ⟨hlo, hhi⟩ := h5.2.1 φ hφ54 hφ90
      exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))⟩
    · exact h5.2.2 φ hφ54 hφ90 hn π hπ K hK hBb hBp hcol hfib hm α hα0
        (lt_of_lt_of_le hα (by nlinarith [min_le_right c₁ c₂])) harc

/-- Assembly of **Theorem 1.1 (`thm:main-planar`)** from `thm_sixty` and `thm_chromatic`. -/
theorem thm_main_planar_proof :
    (∀ (q : ℕ), 2 ≤ q → ∀ φ : ℝ, criticalAngle q < φ → φ ≤ 90 →
      ∃ η : ℝ, 0 < η ∧ η < 90 ∧
        ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 2) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
          (K : Set (Euc (n + 2))) (hK : IsConvexBody K)
          (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
          (hcol : (polytopeGraph (π '' K)).Colorable q)
          (hfib : ∀ p ∈ vertSet (π '' K), HasFiberMinLightAngle π K p φ)
          (harc : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
            HasRestrictedNormalArcBound π K z (90 + η)),
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard ∧
          ((vertSet (π '' K)).ncard ≤ 2 ^ n →
            illuminationNumber K ≤ 2 ^ (n + 2) ∧
            (illuminationNumber K = 2 ^ (n + 2) ↔ IsParallelotope K))) ∧
    (∀ (q : ℕ), (q = 3 ∨ 5 ≤ q) → ∀ δ : ℝ, 0 < δ →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (C : Fin m → Set (Euc 2)),
        HasEdge G ∧ finChromaticNumber G = q ∧
        (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) (criticalAngle q)) ∧
        ∀ L : Fin m → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) →
          ∃ u v : Fin m, G.Adj u v ∧ ∃ a : ℝ,
            Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a (90 - δ))) := by
  obtain ⟨c, C, hc, _, h2, h3, h4, h5, h6⟩ := thm_chromatic_proof
  obtain ⟨h60_zero, _, _, _, _, h60_proj⟩ := Planar.thm_sixty_proof
  constructor
  · intro q hq φ hφ_gt hφ_le
    by_cases hq2 : q = 2
    · subst hq2
      have hφ0 : 0 < φ := by simpa [criticalAngle] using hφ_gt
      let η : ℝ := min (c * φ / 2) 1
      have hη_pos : 0 < η := lt_min (by positivity) one_pos
      have hη_lt90 : η < 90 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      refine ⟨η, hη_pos, hη_lt90, fun hn π hπ K hK hBb hBp hcol hfib harc => ?_⟩
      have hres := h2.2 φ hφ0 hφ_le hn π hπ K hK hBb hBp hcol hfib
        (hasCompatibleMatching_zero _) (90 + η) (by linarith)
        (by have : 0 < c * φ := mul_pos hc hφ0; have : η ≤ c * φ / 2 := min_le_left _ _; linarith) harc
      exact ⟨by omega, hres.2.2⟩
    · by_cases hq3 : q = 3
      · subst hq3
        have hφ45 : 45 < φ := by simpa [criticalAngle] using hφ_gt
        let η : ℝ := min (c * (φ - 45) / 2) 1
        have hη_pos : 0 < η := lt_min (by nlinarith) one_pos
        have hη_lt90 : η < 90 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        refine ⟨η, hη_pos, hη_lt90, fun hn π hπ K hK hBb hBp hcol hfib harc => ?_⟩
        have hres := h3.2.2 φ hφ45 hφ_le hn π hπ K hK hBb hBp hcol hfib
          (hasCompatibleMatching_zero _) (90 + η) (by linarith)
          (by have : 0 < c * (φ - 45) := mul_pos hc (by linarith); have : η ≤ c * (φ - 45) / 2 := min_le_left _ _; linarith) harc
        exact ⟨by omega, hres.2⟩
      · by_cases hq4 : q = 4
        · subst hq4
          have hφ4 : 360 / 7 < φ := by simpa [criticalAngle] using hφ_gt
          let η : ℝ := min (c * (φ - 360 / 7) / 2) 1
          have hη_pos : 0 < η := lt_min (by nlinarith) one_pos
          have hη_lt90 : η < 90 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
          refine ⟨η, hη_pos, hη_lt90, fun hn π hπ K hK hBb hBp hcol hfib harc => ?_⟩
          have hres := h4.2 φ hφ4 hφ_le hn π hπ K hK hBb hBp hcol hfib
            (hasCompatibleMatching_zero _) (90 + η) (by linarith)
            (by have : 0 < c * (φ - 360 / 7) := mul_pos hc (by linarith); have : η ≤ c * (φ - 360 / 7) / 2 := min_le_left _ _; linarith) harc
          exact ⟨by omega, hres.2⟩
        · by_cases hq5 : q = 5
          · subst hq5
            have hφ54 : 54 < φ := by simpa [criticalAngle] using hφ_gt
            let η : ℝ := min (c * (φ - 54) / 2) 1
            have hη_pos : 0 < η := lt_min (by nlinarith) one_pos
            have hη_lt90 : η < 90 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
            refine ⟨η, hη_pos, hη_lt90, fun hn π hπ K hK hBb hBp hcol hfib harc => ?_⟩
            have hres := h5.2.2 φ hφ54 hφ_le hn π hπ K hK hBb hBp hcol hfib
              (hasCompatibleMatching_zero _) (90 + η) (by linarith)
              (by have : 0 < c * (φ - 54) := mul_pos hc (by linarith); have : η ≤ c * (φ - 54) / 2 := min_le_left _ _; linarith) harc
            exact ⟨by omega, hres.2⟩
          · have hq6 : 6 ≤ q := by omega
            have hφ60 : 60 < φ := by
              unfold criticalAngle at hφ_gt
              simp only [hq2, hq3, hq4, hq5, ↓reduceIte] at hφ_gt
              exact hφ_gt
            have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
            let η : ℝ := (φ - 60) / (48 * (q : ℝ))
            have hη_pos : 0 < η := by dsimp [η]; positivity
            have hη_lt90 : η < 90 := by
              dsimp [η]
              have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
              have hden : (48 : ℝ) ≤ 48 * (q : ℝ) := by linarith
              have hnum : φ - 60 ≤ 30 := by linarith
              calc (φ - 60) / (48 * (q : ℝ)) ≤ 30 / 48 := by
                    exact div_le_div₀ (by norm_num) hnum (by norm_num) hden
                _ < 90 := by norm_num
            refine ⟨η, hη_pos, hη_lt90, fun hn π hπ K hK hBb hBp hcol hfib harc => ?_⟩
            have hres := (h60_proj φ hφ60 hφ_le q hq hn π hπ K hK hBb hBp hcol hfib
              (90 + η) (by linarith) harc).1 (by
                have h2 : (φ - 60) / (24 * (q : ℝ)) = 2 * η := by dsimp [η]; ring
                linarith)
            exact ⟨hres.1, hres.2.2⟩
  · intro q hq δ hδ
    let δ' : ℝ := min δ 1
    have hδ' : 0 < δ' := lt_min hδ one_pos
    have hδ'le : δ' ≤ δ := min_le_left _ _
    have hfrom_zero : deltaChromatic q (criticalAngle q) = 0 →
        ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (C : Fin m → Set (Euc 2)),
          HasEdge G ∧ finChromaticNumber G = q ∧
          (∀ u, IsConvexBody (C u) ∧ HasMinLightAngle (C u) (criticalAngle q)) ∧
          ∀ L : Fin m → Finset (Euc 2), (∀ u, IsFourUnitIllum (C u) (L u)) →
            ∃ u v : Fin m, G.Adj u v ∧ ∃ a : ℝ,
              Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a (90 - δ)) := by
      intro hzero
      have hq2 : 2 ≤ q := by omega
      have hne_S : {t : ℝ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
          HasEdge G ∧ finChromaticNumber G = q ∧ t = deltaBodyAngle (criticalAngle q) G}.Nonempty :=
        ⟨deltaBodyAngle (criticalAngle q) (⊤ : SimpleGraph (Fin q)),
          q, ⊤, top_hasEdge hq2, finChromaticNumber_top q, rfl⟩
      have hbdd_S : BddBelow {t : ℝ | ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
          HasEdge G ∧ finChromaticNumber G = q ∧ t = deltaBodyAngle (criticalAngle q) G} := by
        refine ⟨0, ?_⟩
        rintro t ⟨m, G, hGe, _, rfl⟩
        exact deltaBodyAngle_nonneg G hGe _
      have hlt : deltaChromatic q (criticalAngle q) < δ' / 2 := by rw [hzero]; linarith
      obtain ⟨t, ⟨m, G, hGe, hGchi, rfl⟩, ht_lt⟩ := (csInf_lt_iff hbdd_S hne_S).mp hlt
      obtain ⟨C, hC, hobstr⟩ := obstruction_of_deltaBodyAngle_lt G hGe hδ' (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) ht_lt
      refine ⟨m, G, C, hGe, hGchi, hC, fun L hL => ?_⟩
      obtain ⟨u, v, huv, a, hdisj⟩ := hobstr L hL
      exact ⟨u, v, huv, a, hdisj.mono_right (openArcDeg_mono (by linarith))⟩
    rcases hq with rfl | hq5
    · exact hfrom_zero (by simpa [criticalAngle] using h3.1 45 (by norm_num) le_rfl)
    · by_cases hq5' : q = 5
      · subst hq5'; exact hfrom_zero (by simpa [criticalAngle] using h5.1 54 (by norm_num) le_rfl)
      · by_cases hq6' : q = 6
        · subst hq6'; exact hfrom_zero (by simpa [criticalAngle] using h6.1 60 (by norm_num) le_rfl)
        · have hq7 : 7 ≤ q := by omega
          have hcrit : criticalAngle q = 60 := by
            unfold criticalAngle
            have h2' : q ≠ 2 := by omega
            have h3' : q ≠ 3 := by omega
            have h4' : q ≠ 4 := by omega
            simp [h2', h3', h4', hq5']
          have hzeroG : deltaBodyAngle (criticalAngle q) (⊤ : SimpleGraph (Fin q)) = 0 := by
            rw [hcrit]
            exact h60_zero (⊤ : SimpleGraph (Fin q)) (top_hasEdge (by omega))
              (by rw [finChromaticNumber_top]; exact hq7) 60 (by norm_num) le_rfl
          obtain ⟨C, hC, hobstr⟩ := obstruction_of_deltaBodyAngle_lt (⊤ : SimpleGraph (Fin q))
            (top_hasEdge (by omega)) hδ' (lt_of_le_of_lt (min_le_right _ _) (by norm_num)) (by rw [hzeroG]; linarith)
          refine ⟨q, ⊤, C, top_hasEdge (by omega), finChromaticNumber_top q, hC, fun L hL => ?_⟩
          obtain ⟨u, v, huv, a, hdisj⟩ := hobstr L hL
          exact ⟨u, v, huv, a, hdisj.mono_right (openArcDeg_mono (by linarith))⟩

end HadwigerChromatic.Paper
