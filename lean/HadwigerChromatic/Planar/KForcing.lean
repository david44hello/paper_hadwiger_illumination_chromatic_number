-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Witnesses
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lemma 6.1 (`lem:k-forcing`): Forcing `k` Disjoint Start Sets in One Part

Proves the shared graph-theoretic forcing lemma used in both Theorem 3.2 (`thm:orthant-width`)
and Theorem 3.3 (`thm:sixty`) via 1D Lebesgue measure of `360`-periodic missed-start sets.
-/

open Set Finset MeasureTheory
open scoped RealInnerProductSpace BigOperators Classical

@[expose] public section

namespace HadwigerChromatic.Planar

/-- A 4-element unit set `L` lies within angle `< ε₀` (ray by ray, modulo `360`) of the
orthogonal cross at orientation `θ`. -/
def NearCrossDeg (θ ε₀ : ℝ) (L : Finset (Euc 2)) : Prop :=
  ∃ φ : Fin 4 → ℝ,
    L = Finset.univ.image (fun j => unitVecDeg (φ j)) ∧
    ∀ j : Fin 4, ∃ t : ℤ, |φ j - (θ + 90 * (j : ℝ)) + 360 * (t : ℝ)| < ε₀

section Helpers

private lemma unitVecDeg_add_int_mul_360 (θ : ℝ) (k : ℤ) :
    unitVecDeg (θ + 360 * (k : ℝ)) = unitVecDeg θ := by
  have harg : degToRad (θ + 360 * (k : ℝ)) = degToRad θ + (k : ℝ) * (2 * Real.pi) := by
    unfold degToRad; ring
  ext i; fin_cases i
  · change Real.cos (degToRad (θ + 360 * (k : ℝ))) = Real.cos (degToRad θ)
    rw [harg, Real.cos_add_int_mul_two_pi]
  · change Real.sin (degToRad (θ + 360 * (k : ℝ))) = Real.sin (degToRad θ)
    rw [harg, Real.sin_add_int_mul_two_pi]

private lemma unitVecDeg_eq_iff (θ₁ θ₂ : ℝ) :
    unitVecDeg θ₁ = unitVecDeg θ₂ ↔ ∃ k : ℤ, θ₁ - θ₂ = 360 * (k : ℝ) := by
  constructor
  · intro h
    have hinner : inner ℝ (unitVecDeg θ₁) (unitVecDeg θ₂) = 1 := by
      rw [h, real_inner_self_eq_norm_sq, unitVecDeg_norm, one_pow]
    rw [unitVecDeg_inner] at hinner
    rw [Real.cos_eq_one_iff] at hinner
    obtain ⟨k, hk⟩ := hinner
    refine ⟨k, ?_⟩
    unfold degToRad at hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi] at hk ⊢
    linarith
  · rintro ⟨k, hk⟩
    have : θ₁ = θ₂ + 360 * (k : ℝ) := by linarith
    rw [this, unitVecDeg_add_int_mul_360]

private lemma openArcDeg_add_360 (s g : ℝ) : openArcDeg (s + 360) g = openArcDeg s g := by
  ext v; constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨θ - 360, ⟨by linarith, by linarith⟩, ?_⟩
    have := unitVecDeg_add_int_mul_360 (θ - 360) 1
    simpa using this
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨θ + 360, ⟨by linarith, by linarith⟩, ?_⟩
    have := unitVecDeg_add_int_mul_360 θ 1
    simpa using this.symm

private lemma openArcDeg_add_int_mul_360 (s g : ℝ) (k : ℤ) :
    openArcDeg (s + 360 * (k : ℝ)) g = openArcDeg s g := by
  ext v; constructor
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨θ - 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    have := unitVecDeg_add_int_mul_360 (θ - 360 * (k : ℝ)) k
    simpa using this
  · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
    refine ⟨θ + 360 * (k : ℝ), ⟨by linarith, by linarith⟩, ?_⟩
    exact (unitVecDeg_add_int_mul_360 θ k).symm

/-- Translation invariance of Lebesgue measure of a `360`-periodic measurable set on any
half-open interval of length `360`. -/
private lemma volume_periodic_Ico {E : Set ℝ} (hE_per : ∀ x, x + 360 ∈ E ↔ x ∈ E)
    (hE_meas : MeasurableSet E) (a : ℝ) :
    volume (E ∩ Set.Ico a (a + 360)) = volume (E ∩ Set.Ico 0 360) := by
  -- Reduce `a` modulo `360` to `a' ∈ [0, 360)` using periodicity
  have hper_int : ∀ (k : ℤ) (x : ℝ), x + 360 * (k : ℝ) ∈ E ↔ x ∈ E := by
    intro k
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      have h1 : x + 360 * ((n + 1 : ℤ) : ℝ) = (x + 360 * ((n : ℤ) : ℝ)) + 360 := by push_cast; ring
      rw [h1, hE_per, ih]
    | pred n ih =>
      intro x
      have h1 : x + 360 * ((-n - 1 : ℤ) : ℝ) + 360 = x + 360 * ((-n : ℤ) : ℝ) := by push_cast; ring
      rw [← hE_per, h1, ih]
  let k : ℤ := ⌊a / 360⌋
  let a' : ℝ := a - 360 * (k : ℝ)
  have ha'0 : 0 ≤ a' := by
    dsimp [a', k]; linarith [Int.floor_le (a / 360)]
  have ha'360 : a' < 360 := by
    dsimp [a', k]; linarith [Int.lt_floor_add_one (a / 360)]
  have hshift : volume (E ∩ Set.Ico a (a + 360)) = volume (E ∩ Set.Ico a' (a' + 360)) := by
    have heq : E ∩ Set.Ico a (a + 360) = (fun x => x - 360 * (k : ℝ)) ⁻¹' (E ∩ Set.Ico a' (a' + 360)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, a']
      constructor
      · rintro ⟨hxE, h1, h2⟩
        refine ⟨?_, by linarith, by linarith⟩
        have h3 := (hper_int (-k) x).mpr hxE
        simpa [sub_eq_add_neg, mul_neg] using h3
      · rintro ⟨hxE, h1, h2⟩
        refine ⟨?_, by linarith, by linarith⟩
        have := (hper_int k (x - 360 * (k : ℝ))).mpr hxE
        simpa using this
    rw [heq, show (fun x : ℝ => x - 360 * (k : ℝ)) = (fun x : ℝ => x + (-(360 * (k : ℝ)))) from
      funext fun x => sub_eq_add_neg _ _, measure_preimage_add_right]
  rw [hshift]
  -- Split `Ico a' (a' + 360)` at `360` and shift `[360, a' + 360)` left by `360` to `[0, a')`
  have hsplit1 : E ∩ Set.Ico a' (a' + 360) = (E ∩ Set.Ico a' 360) ∪ (E ∩ Set.Ico 360 (a' + 360)) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hxE, h1, h2⟩
      by_cases h : x < 360
      · exact Or.inl ⟨hxE, h1, h⟩
      · exact Or.inr ⟨hxE, not_lt.mp h, h2⟩
    · rintro (⟨hxE, h1, h2⟩ | ⟨hxE, h1, h2⟩)
      · exact ⟨hxE, h1, by linarith⟩
      · exact ⟨hxE, by linarith, h2⟩
  have hsplit2 : E ∩ Set.Ico 0 360 = (E ∩ Set.Ico 0 a') ∪ (E ∩ Set.Ico a' 360) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_Ico]
    constructor
    · rintro ⟨hxE, h1, h2⟩
      by_cases h : x < a'
      · exact Or.inl ⟨hxE, h1, h⟩
      · exact Or.inr ⟨hxE, not_lt.mp h, h2⟩
    · rintro (⟨hxE, h1, h2⟩ | ⟨hxE, h1, h2⟩)
      · exact ⟨hxE, h1, by linarith⟩
      · exact ⟨hxE, by linarith, h2⟩
  have hdisj1 : Disjoint (E ∩ Set.Ico a' 360) (E ∩ Set.Ico 360 (a' + 360)) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
  have hdisj2 : Disjoint (E ∩ Set.Ico 0 a') (E ∩ Set.Ico a' 360) := by
    rw [Set.disjoint_left]; rintro x ⟨_, _, h1⟩ ⟨_, h2, _⟩; linarith
  have hpiece : volume (E ∩ Set.Ico 360 (a' + 360)) = volume (E ∩ Set.Ico 0 a') := by
    have heq : E ∩ Set.Ico 360 (a' + 360) = (fun x : ℝ => x + (-360)) ⁻¹' (E ∩ Set.Ico 0 a') := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
      constructor
      · rintro ⟨hxE, h1, h2⟩
        exact ⟨(hE_per (x + -360)).mp (by simpa using hxE), by linarith, by linarith⟩
      · rintro ⟨hxE, h1, h2⟩
        exact ⟨by simpa using (hE_per (x + -360)).mpr hxE, by linarith, by linarith⟩
    rw [heq, measure_preimage_add_right]
  rw [hsplit1, hsplit2,
    measure_union hdisj1 (hE_meas.inter measurableSet_Ico),
    measure_union hdisj2 (hE_meas.inter measurableSet_Ico),
    hpiece, add_comm]

/-- Extract the 4 strictly increasing angles in `[0, 360)` of a 4-element unit set `L ⊆ S^1`. -/
private lemma exists_sorted_angles {L : Finset (Euc 2)}
    (hcard : L.card = 4) (hunit : ∀ v ∈ L, ‖v‖ = 1) :
    ∃ a : Fin 4 → ℝ,
      StrictMono a ∧ (∀ j, a j ∈ Set.Ico (0 : ℝ) 360) ∧
      L = Finset.univ.image (fun j => unitVecDeg (a j)) := by
  have hex : ∀ v : {v // v ∈ L}, ∃ θ ∈ Set.Ico (0 : ℝ) 360, v.1 = unitVecDeg θ :=
    fun v => exists_angle_unitVecDeg (hunit v.1 v.2)
  choose ang hang_mem hang_eq using hex
  let A : Finset ℝ := L.attach.image ang
  have hang_inj : Function.Injective ang := by
    intro v₁ v₂ h
    apply Subtype.ext
    rw [hang_eq v₁, hang_eq v₂, h]
  have hAcard : A.card = 4 := by
    rw [Finset.card_image_of_injective _ hang_inj, Finset.card_attach, hcard]
  let e : Fin 4 ↪o ℝ := A.orderEmbOfFin hAcard
  refine ⟨e, e.strictMono, fun j => ?_, ?_⟩
  · have hmem : e j ∈ A := A.orderEmbOfFin_mem hAcard j
    rcases Finset.mem_image.mp hmem with ⟨v, _, hv⟩
    rw [← hv]; exact hang_mem v
  · ext x; constructor
    · intro hxL
      have hmem : ang ⟨x, hxL⟩ ∈ A := Finset.mem_image_of_mem ang (Finset.mem_attach _ _)
      have hrange : Set.range e = (A : Set ℝ) := A.range_orderEmbOfFin hAcard
      obtain ⟨j, hj⟩ := hrange.symm ▸ Finset.mem_coe.mpr hmem
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [hj, ← hang_eq ⟨x, hxL⟩]⟩
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      have hmem : e j ∈ A := A.orderEmbOfFin_mem hAcard j
      rcases Finset.mem_image.mp hmem with ⟨⟨v, hvL⟩, _, hv_eq⟩
      rw [← hv_eq, ← hang_eq ⟨v, hvL⟩]; exact hvL

/-- Cyclic extension `aCyc a n = a (n % 4) + 360 * (n / 4)` of 4 sorted angles in `[0, 360)`. -/
private def aCyc (a : Fin 4 → ℝ) (n : ℕ) : ℝ :=
  a ⟨n % 4, Nat.mod_lt n (by omega)⟩ + 360 * ((n / 4 : ℕ) : ℝ)

private lemma aCyc_lt_succ {a : Fin 4 → ℝ} (hmono : StrictMono a)
    (hmem : ∀ j, a j ∈ Set.Ico (0 : ℝ) 360) (n : ℕ) :
    aCyc a n < aCyc a (n + 1) := by
  unfold aCyc
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h1 : (n + 1) % 4 = 1 := by omega
    have h2 : (n + 1) / 4 = n / 4 := by omega
    simp only [h, h1, h2]
    have hlt := hmono (show (⟨0, by omega⟩ : Fin 4) < ⟨1, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    linarith
  · have h1 : (n + 1) % 4 = 2 := by omega
    have h2 : (n + 1) / 4 = n / 4 := by omega
    simp only [h, h1, h2]
    have hlt := hmono (show (⟨1, by omega⟩ : Fin 4) < ⟨2, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    linarith
  · have h1 : (n + 1) % 4 = 3 := by omega
    have h2 : (n + 1) / 4 = n / 4 := by omega
    simp only [h, h1, h2]
    have hlt := hmono (show (⟨2, by omega⟩ : Fin 4) < ⟨3, by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
    linarith
  · have h1 : (n + 1) % 4 = 0 := by omega
    have h2 : (n + 1) / 4 = n / 4 + 1 := by omega
    simp only [h, h1, h2, Nat.cast_add, Nat.cast_one]
    have h0 := (hmem ⟨0, by omega⟩).1
    have h3 := (hmem ⟨3, by omega⟩).2
    linarith

private lemma aCyc_strictMono {a : Fin 4 → ℝ} (hmono : StrictMono a)
    (hmem : ∀ j, a j ∈ Set.Ico (0 : ℝ) 360) : StrictMono (aCyc a) :=
  strictMono_nat_of_lt_succ (aCyc_lt_succ hmono hmem)

private lemma aCyc_add_4 (a : Fin 4 → ℝ) (n : ℕ) : aCyc a (n + 4) = aCyc a n + 360 := by
  unfold aCyc
  have h1 : (n + 4) % 4 = n % 4 := by omega
  have h2 : (n + 4) / 4 = n / 4 + 1 := by omega
  simp only [h1, h2, Nat.cast_add, Nat.cast_one]
  ring

private lemma unitVecDeg_aCyc_mem {a : Fin 4 → ℝ} (n : ℕ) :
    unitVecDeg (aCyc a n) ∈ Finset.univ.image (fun j : Fin 4 => unitVecDeg (a j)) := by
  unfold aCyc
  have h1 := unitVecDeg_add_int_mul_360 (a ⟨n % 4, Nat.mod_lt n (by omega)⟩) (n / 4 : ℕ)
  simp only [Int.cast_natCast] at h1
  rw [h1]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private lemma sum_fin4_filter_lt (a : Fin 4 → ℝ) (k : Fin 4) :
    ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < k.1), (aCyc a (m.1 + 1) - aCyc a m.1 - 90) =
      a k - (a 0 + 90 * (k : ℝ)) := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases k <;> simp [aCyc] <;> ring

private lemma sum_fin4_filter_Ico (a : Fin 4 → ℝ) {i j : Fin 4} (hij : i.1 ≤ j.1) :
    ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => i.1 ≤ x.1 ∧ x.1 < j.1),
        (aCyc a (m.1 + 1) - aCyc a m.1 - 90) =
      a j - (a i + 90 * ((j.1 - i.1 : ℤ) : ℝ)) := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [aCyc] at hij ⊢ <;> ring

private lemma missedStart_inter_Ico_eq {a : Fin 4 → ℝ} (hmono : StrictMono a)
    (hmem : ∀ j, a j ∈ Set.Ico (0 : ℝ) 360) {g : ℝ} (hg0 : 0 < g) (hg360 : g ≤ 360) :
    let L : Finset (Euc 2) := Finset.univ.image (fun j => unitVecDeg (a j))
    {s : ℝ | Disjoint (L : Set (Euc 2)) (openArcDeg s g)} ∩ Set.Ico (a 0) (a 0 + 360) =
      ⋃ j : Fin 4, Set.Icc (aCyc a j.1) (aCyc a (j.1 + 1) - g) := by
  intro L
  have ha0 : aCyc a 0 = a 0 := by simp [aCyc]
  have ha4 : aCyc a 4 = a 0 + 360 := by
    have := aCyc_add_4 a 0; simpa [ha0] using this
  ext s; constructor
  · rintro ⟨hdisj, hs_lo, hs_hi⟩
    have hpart : ∃ j : Fin 4, aCyc a j.1 ≤ s ∧ s < aCyc a (j.1 + 1) := by
      by_cases h1 : s < aCyc a 1
      · exact ⟨0, by simpa [ha0] using hs_lo, h1⟩
      · by_cases h2 : s < aCyc a 2
        · exact ⟨1, not_lt.mp h1, h2⟩
        · by_cases h3 : s < aCyc a 3
          · exact ⟨2, not_lt.mp h2, h3⟩
          · exact ⟨3, not_lt.mp h3, by simpa [ha4] using hs_hi⟩
    obtain ⟨j, hj_lo, hj_hi⟩ := hpart
    refine Set.mem_iUnion.mpr ⟨j, hj_lo, ?_⟩
    by_contra hgt; push Not at hgt
    have hmemL : unitVecDeg (aCyc a (j.1 + 1)) ∈ (L : Set (Euc 2)) :=
      Finset.mem_coe.mpr (unitVecDeg_aCyc_mem (j.1 + 1))
    have hmemArc : unitVecDeg (aCyc a (j.1 + 1)) ∈ openArcDeg s g :=
      ⟨aCyc a (j.1 + 1), ⟨hj_hi, by linarith⟩, rfl⟩
    exact Set.disjoint_left.mp hdisj hmemL hmemArc
  · intro hs
    obtain ⟨j, hj_lo, hj_hi⟩ := Set.mem_iUnion.mp hs
    have hj_mono := aCyc_strictMono hmono hmem
    have hs_lo : a 0 ≤ s := by
      rw [← ha0]; exact (hj_mono.monotone (Nat.zero_le j.1)).trans hj_lo
    have hs_hi : s < a 0 + 360 := by
      rw [← ha4]
      have hle4 : j.1 + 1 ≤ 4 := by omega
      have h1 : aCyc a (j.1 + 1) ≤ aCyc a 4 := hj_mono.monotone hle4
      linarith
    refine ⟨?_, hs_lo, hs_hi⟩
    show Disjoint (L : Set (Euc 2)) (openArcDeg s g)
    rw [Set.disjoint_left]
    rintro v hvL ⟨θ, ⟨hθ_lo, hθ_hi⟩, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hvL) with ⟨i, _, hv_eq⟩
    rw [unitVecDeg_eq_iff] at hv_eq
    obtain ⟨m, hm_eq⟩ := hv_eq
    have hθ_eq : θ = a i + 360 * ((-m : ℤ) : ℝ) := by push_cast; linarith
    have hk_ge0 : (0 : ℤ) ≤ -m := by
      by_contra hneg; push Not at hneg
      have hkm1 : (-m : ℤ) ≤ -1 := by omega
      have hkm1r : ((-m : ℤ) : ℝ) ≤ -1 := by exact_mod_cast hkm1
      have : θ < 0 := by linarith [(hmem i).2]
      linarith [(hmem 0).1]
    have hθ_lt_next : θ < aCyc a (j.1 + 1) := by linarith
    let idx : ℕ := i.1 + 4 * (-m).toNat
    have hθ_cyc : θ = aCyc a idx := by
      unfold aCyc
      have h1 : idx % 4 = i.1 := by dsimp [idx]; omega
      have h2 : idx / 4 = (-m).toNat := by dsimp [idx]; omega
      have h3 : (((-m).toNat : ℕ) : ℝ) = ((-m : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_ge0
      simp only [h1, h2, Fin.eta, h3, hθ_eq]
    rw [hθ_cyc] at hθ_lo hθ_lt_next
    have hidx_gt : j.1 < idx := hj_mono.lt_iff_lt.mp (lt_of_le_of_lt hj_lo hθ_lo)
    have hidx_lt : idx < j.1 + 1 := hj_mono.lt_iff_lt.mp hθ_lt_next
    omega

end Helpers

/-- **Lemma 6.1 (`lem:k-forcing`):** Let `Valid : Fin m → Finset (Euc 2) → Prop` be a nonempty
finite family (`m ≥ 1`) of admissible 4-ray unit lists. Suppose `k ≥ 1` and `ε₀ > 0` satisfy:
if `k > 1`, then for every `(k - 1)`-tuple of cross orientations `θ : Fin (k - 1) → ℝ`, some
`i : Fin m` fails every 4-ray list `L` with `NearCrossDeg (θ j) ε₀ L`. Then for every `q ≥ 2`
with `1080 / ε₀ < q`, every valid assignment `L` on `completeMultipartiteGraph q m` has
`maxEdgeGap ≥ 90 - 90 / (q * k)`. -/
theorem lem_k_forcing {m : ℕ} (hm : 1 ≤ m)
    (Valid : Fin m → Finset (Euc 2) → Prop)
    (hValid_four : ∀ i L, Valid i L → L.card = 4 ∧ ∀ v ∈ L, ‖v‖ = 1)
    (k : ℕ) (hk : 1 ≤ k) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (hforce : 1 < k → ∀ θ : Fin (k - 1) → ℝ, ∃ i : Fin m,
      ∀ L, Valid i L → ∀ j : Fin (k - 1), ¬ NearCrossDeg (θ j) ε₀ L)
    (q : ℕ) (hq2 : 2 ≤ q) (hq : 1080 / ε₀ < (q : ℝ))
    (L : Fin q × Fin m → Finset (Euc 2))
    (hL : ∀ c i, Valid i (L (c, i))) :
    90 - 90 / ((q : ℝ) * (k : ℝ)) ≤ maxEdgeGap (completeMultipartiteGraph q m) L := by
  by_contra hlt
  push Not at hlt
  have hqk_pos : 0 < (q : ℝ) * (k : ℝ) := by positivity
  -- Choose `δ` strictly between `90 / (q * k)` and `90 - maxEdgeGap ...`, with `δ < 90`
  let δ₀ : ℝ := 90 - maxEdgeGap (completeMultipartiteGraph q m) L
  have hδ₀_gt : 90 / ((q : ℝ) * (k : ℝ)) < δ₀ := by dsimp [δ₀]; linarith
  have hmax_nonneg : 0 ≤ maxEdgeGap (completeMultipartiteGraph q m) L := by
    unfold maxEdgeGap
    let u₀ : Fin q × Fin m := (⟨0, by omega⟩, ⟨0, hm⟩)
    let v₀ : Fin q × Fin m := (⟨1, by omega⟩, ⟨0, hm⟩)
    have hadj : (completeMultipartiteGraph q m).Adj u₀ v₀ := by simp [completeMultipartiteGraph, u₀, v₀]
    have hgap0 : 0 ≤ circularGapDeg (L u₀ ∪ L v₀) := by
      unfold circularGapDeg
      refine le_csSup ⟨360, fun _ ht => ht.2.1⟩ ⟨le_rfl, by norm_num, 0, ?_⟩
      rw [Set.disjoint_left]; rintro _ _ ⟨t, ⟨h1, h2⟩, _⟩; linarith
    refine hgap0.trans (le_csSup ⟨360, ?_⟩ ⟨u₀, v₀, hadj, rfl⟩)
    rintro _ ⟨u, v, _, rfl⟩
    unfold circularGapDeg
    refine csSup_le ?_ (fun _ ht => ht.2.1)
    exact ⟨0, le_rfl, by norm_num, 0, by rw [Set.disjoint_left]; rintro _ _ ⟨t, ⟨h1, h2⟩, _⟩; linarith⟩
  let δ : ℝ := (90 / ((q : ℝ) * (k : ℝ)) + δ₀) / 2
  have hδ_gt_bound : 90 / ((q : ℝ) * (k : ℝ)) < δ := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := lt_trans (by positivity) hδ_gt_bound
  have hδ_lt90 : δ < 90 := by dsimp [δ, δ₀]; linarith
  have hg_pos : 0 < 90 - δ := by linarith
  have hg_le360 : 90 - δ ≤ 360 := by linarith
  -- Sorted angles for every vertex `u : Fin q × Fin m`
  have hsort : ∀ u : Fin q × Fin m, ∃ a : Fin 4 → ℝ,
      StrictMono a ∧ (∀ j, a j ∈ Set.Ico (0 : ℝ) 360) ∧
      L u = Finset.univ.image (fun j => unitVecDeg (a j)) := fun u =>
    exists_sorted_angles (hValid_four u.2 (L u) (hL u.1 u.2)).1 (hValid_four u.2 (L u) (hL u.1 u.2)).2
  choose ang hang_mono hang_mem hang_eq using hsort
  -- Periodic missed-start set `S u = {s | Disjoint (L u) (openArcDeg s (90 - δ))}`
  let S : Fin q × Fin m → Set ℝ := fun u =>
    {s : ℝ | Disjoint (L u : Set (Euc 2)) (openArcDeg s (90 - δ))}
  have hS_per : ∀ u s, s + 360 ∈ S u ↔ s ∈ S u := fun u s => by
    simp [S, openArcDeg_add_360]
  have hS_meas : ∀ u, MeasurableSet (S u) := by
    intro u
    -- `S u = ⋃ n : ℤ, (fun x => x + 360 * n) '' (S u ∩ Ico (ang u 0) (ang u 0 + 360))`
    have hinter : S u ∩ Set.Ico (ang u 0) (ang u 0 + 360) =
        ⋃ j : Fin 4, Set.Icc (aCyc (ang u) j.1) (aCyc (ang u) (j.1 + 1) - (90 - δ)) := by
      simpa [S, hang_eq u] using missedStart_inter_Ico_eq (hang_mono u) (hang_mem u) hg_pos hg_le360
    have hinter_meas : MeasurableSet (S u ∩ Set.Ico (ang u 0) (ang u 0 + 360)) := by
      rw [hinter]; exact MeasurableSet.iUnion fun _ => measurableSet_Icc
    have hcov : S u = ⋃ n : ℤ, (fun x : ℝ => x - 360 * (n : ℝ)) ⁻¹'
        (S u ∩ Set.Ico (ang u 0) (ang u 0 + 360)) := by
      ext s; simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
      constructor
      · intro hs
        let n : ℤ := ⌊(s - ang u 0) / 360⌋
        refine ⟨n, ?_, by dsimp [n]; linarith [Int.floor_le ((s - ang u 0) / 360)],
          by dsimp [n]; linarith [Int.lt_floor_add_one ((s - ang u 0) / 360)]⟩
        change Disjoint (L u : Set (Euc 2)) (openArcDeg (s - 360 * (n : ℝ)) (90 - δ))
        rw [show s - 360 * (n : ℝ) = s + 360 * ((-n : ℤ) : ℝ) by push_cast; ring,
          openArcDeg_add_int_mul_360]
        exact hs
      · rintro ⟨n, hs, _, _⟩
        change Disjoint (L u : Set (Euc 2)) (openArcDeg s (90 - δ))
        have h1 : openArcDeg s (90 - δ) = openArcDeg (s - 360 * (n : ℝ)) (90 - δ) := by
          rw [show s - 360 * (n : ℝ) = s + 360 * ((-n : ℤ) : ℝ) by push_cast; ring,
            openArcDeg_add_int_mul_360]
        rw [h1]; exact hs
    rw [hcov]
    exact MeasurableSet.iUnion fun n => hinter_meas.preimage (continuous_id.sub continuous_const).measurable
  -- Measure formula for `S u`: `circleMeasureDeg (S u) = ∑ j : Fin 4, max 0 (b u j - (90 - δ)) ≥ 4 * δ`
  let gap : Fin q × Fin m → Fin 4 → ℝ := fun u j => aCyc (ang u) (j.1 + 1) - aCyc (ang u) j.1
  have hgap_sum : ∀ u, ∑ j : Fin 4, gap u j = 360 := by
    intro u
    rw [Fin.sum_univ_four]
    dsimp [gap]
    have h4 := aCyc_add_4 (ang u) 0
    linarith
  have hvol_S : ∀ u, volume (S u ∩ Set.Ico 0 360) =
      ∑ j : Fin 4, ENNReal.ofReal (gap u j - (90 - δ)) := by
    intro u
    rw [← volume_periodic_Ico (hS_per u) (hS_meas u) (ang u 0)]
    have hinter : S u ∩ Set.Ico (ang u 0) (ang u 0 + 360) =
        ⋃ j : Fin 4, Set.Icc (aCyc (ang u) j.1) (aCyc (ang u) (j.1 + 1) - (90 - δ)) := by
      simpa [S, hang_eq u] using missedStart_inter_Ico_eq (hang_mono u) (hang_mem u) hg_pos hg_le360
    rw [hinter, measure_iUnion]
    · rw [tsum_fintype]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Real.volume_Icc]
      congr 1; dsimp [gap]; ring
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro s ⟨hi1, hi2⟩ ⟨hj1, hj2⟩
      have hmo := aCyc_strictMono (hang_mono u) (hang_mem u)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
      · have hle : aCyc (ang u) (i.1 + 1) ≤ aCyc (ang u) j.1 := hmo.monotone (by omega)
        linarith
      · have hle : aCyc (ang u) (j.1 + 1) ≤ aCyc (ang u) i.1 := hmo.monotone (by omega)
        linarith
    · intro _; exact measurableSet_Icc
  have hmeas_S_eq : ∀ u, circleMeasureDeg (S u) = ∑ j : Fin 4, max 0 (gap u j - (90 - δ)) := by
    intro u
    unfold circleMeasureDeg
    rw [hvol_S u, ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : 0 ≤ gap u j - (90 - δ)
    · rw [max_eq_right h, ENNReal.toReal_ofReal h]
    · push Not at h; rw [max_eq_left h.le, ENNReal.ofReal_of_nonpos h.le, ENNReal.toReal_zero]
  have hmeas_S_ge : ∀ u, 4 * δ ≤ circleMeasureDeg (S u) := by
    intro u
    rw [hmeas_S_eq u]
    calc 4 * δ = ∑ j : Fin 4, (gap u j - (90 - δ)) := by
          rw [Finset.sum_sub_distrib, hgap_sum u, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num; ring
      _ ≤ ∑ j : Fin 4, max 0 (gap u j - (90 - δ)) :=
          Finset.sum_le_sum fun j _ => le_max_right 0 _
  -- Adjacent vertices (different parts) have disjoint `S` sets!
  have hS_disj : ∀ c₁ c₂ : Fin q, c₁ ≠ c₂ → ∀ i₁ i₂ : Fin m, Disjoint (S (c₁, i₁)) (S (c₂, i₂)) := by
    intro c₁ c₂ hc i₁ i₂
    rw [Set.disjoint_left]
    intro s hs₁ hs₂
    have hdisjU : Disjoint ((L (c₁, i₁) ∪ L (c₂, i₂) : Finset (Euc 2)) : Set (Euc 2))
        (openArcDeg s (90 - δ)) := by
      rw [Finset.coe_union, Set.disjoint_union_left]
      exact ⟨hs₁, hs₂⟩
    have hgap_ge : 90 - δ ≤ circularGapDeg (L (c₁, i₁) ∪ L (c₂, i₂)) := by
      unfold circularGapDeg
      exact le_csSup ⟨360, fun _ ht => ht.2.1⟩ ⟨hg_pos.le, hg_le360, s, hdisjU⟩
    have hmax_ge : 90 - δ ≤ maxEdgeGap (completeMultipartiteGraph q m) L := by
      unfold maxEdgeGap
      refine hgap_ge.trans (le_csSup ⟨360, ?_⟩ ⟨(c₁, i₁), (c₂, i₂), hc, rfl⟩)
      rintro _ ⟨u, v, _, rfl⟩
      unfold circularGapDeg
      refine csSup_le ?_ (fun _ ht => ht.2.1)
      exact ⟨0, le_rfl, by norm_num, 0, by rw [Set.disjoint_left]; rintro _ _ ⟨t, ⟨h1, h2⟩, _⟩; linarith⟩
    dsimp [δ, δ₀] at hmax_ge; linarith
  -- Part unions `U c = ⋃ i : Fin m, S (c, i)` are pairwise disjoint subsets of `[0, 360)`!
  let U : Fin q → Set ℝ := fun c => ⋃ i : Fin m, S (c, i)
  have hU_meas : ∀ c, MeasurableSet (U c) := fun c => MeasurableSet.iUnion fun i => hS_meas (c, i)
  have hU_disj : Pairwise (fun c₁ c₂ : Fin q => Disjoint (U c₁ ∩ Set.Ico 0 360) (U c₂ ∩ Set.Ico 0 360)) := by
    intro c₁ c₂ hc
    rw [Set.disjoint_left]
    rintro s ⟨hs₁, _⟩ ⟨hs₂, _⟩
    obtain ⟨i₁, hi₁⟩ := Set.mem_iUnion.mp hs₁
    obtain ⟨i₂, hi₂⟩ := Set.mem_iUnion.mp hs₂
    exact Set.disjoint_left.mp (hS_disj c₁ c₂ hc i₁ i₂) hi₁ hi₂
  have hsum_U : ∑ c : Fin q, circleMeasureDeg (U c) ≤ 360 := by
    have hle_enn : ∑ c : Fin q, volume (U c ∩ Set.Ico 0 360) ≤ volume (Set.Ico (0 : ℝ) 360) := by
      rw [← measure_biUnion_finset (fun c₁ _ c₂ _ h => hU_disj h) (fun c _ => (hU_meas c).inter measurableSet_Ico)]
      exact measure_mono (Set.iUnion₂_subset fun c _ => Set.inter_subset_right)
    have hfin : ∀ c : Fin q, volume (U c ∩ Set.Ico 0 360) ≠ ⊤ := fun c =>
      ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (measure_mono Set.inter_subset_right)
    have htoReal := ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top) hle_enn
    rw [ENNReal.toReal_sum (fun c _ => hfin c), Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal (by norm_num)] at htoReal
    exact htoReal
  -- Pigeonhole: some part `r : Fin q` has `circleMeasureDeg (U r) ≤ 360 / q`
  have hex_r : ∃ r : Fin q, circleMeasureDeg (U r) ≤ 360 / (q : ℝ) := by
    by_contra hall; push Not at hall
    have hgt : 360 < ∑ c : Fin q, circleMeasureDeg (U c) := by
      have h1 : ∑ _c : Fin q, (360 / (q : ℝ)) < ∑ c : Fin q, circleMeasureDeg (U c) :=
        Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun c _ => hall c)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)] at h1
      exact h1
    linarith
  obtain ⟨r, hr_bound⟩ := hex_r
  set B : ℝ := circleMeasureDeg (U r)
  have hB_le : B ≤ 360 / (q : ℝ) := hr_bound
  have hS_le_B : ∀ i : Fin m, circleMeasureDeg (S (r, i)) ≤ B := by
    intro i
    unfold circleMeasureDeg
    refine ENNReal.toReal_mono ?_ (measure_mono (Set.inter_subset_inter_left _ (Set.subset_iUnion (fun j => S (r, j)) i)))
    exact ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.inter_subset_right)
  -- Case `k = 1`
  by_cases hk1 : k = 1
  · subst hk1
    have h1 := (hmeas_S_ge (r, ⟨0, hm⟩)).trans (hS_le_B ⟨0, hm⟩)
    have h2 : δ ≤ 90 / ((q : ℝ) * ((1 : ℕ) : ℝ)) := by
      simp only [Nat.cast_one, mul_one]
      have h3 : 4 * δ ≤ 360 / (q : ℝ) := h1.trans hB_le
      have h4 : (360 : ℝ) / (q : ℝ) = 4 * (90 / (q : ℝ)) := by ring
      linarith
    linarith
  · -- Case `k > 1`: `3 * B < ε₀`!
    have hk_gt1 : 1 < k := by omega
    have h3B_lt : 3 * B < ε₀ := by
      have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
      have h1 : 1080 < (q : ℝ) * ε₀ := (div_lt_iff₀ hε₀).mp hq
      have h2 : 3 * (360 / (q : ℝ)) < ε₀ := by
        rw [show 3 * (360 / (q : ℝ)) = 1080 / (q : ℝ) by ring, div_lt_iff₀ hqpos]; linarith
      linarith
    -- Key gap-deviation lemma for every vertex `u = (r, i)` in part `r`:
    have hdev : ∀ i : Fin m,
        (∑ j : Fin 4, max 0 (gap (r, i) j - 90)) ≤ B ∧
        (∑ j : Fin 4, max 0 (90 - gap (r, i) j)) ≤ B := by
      intro i
      have hpos_sum : ∑ j : Fin 4, max 0 (gap (r, i) j - 90) ≤ B := by
        calc ∑ j : Fin 4, max 0 (gap (r, i) j - 90)
            ≤ ∑ j : Fin 4, max 0 (gap (r, i) j - (90 - δ)) :=
              Finset.sum_le_sum fun j _ => max_le_max_left 0 (by linarith)
          _ = circleMeasureDeg (S (r, i)) := (hmeas_S_eq (r, i)).symm
          _ ≤ B := hS_le_B i
      have heq_neg : ∑ j : Fin 4, max 0 (90 - gap (r, i) j) = ∑ j : Fin 4, max 0 (gap (r, i) j - 90) := by
        have hdiff : ∑ j : Fin 4, (max 0 (gap (r, i) j - 90) - max 0 (90 - gap (r, i) j)) = 0 := by
          have hterm : ∀ j : Fin 4,
              max 0 (gap (r, i) j - 90) - max 0 (90 - gap (r, i) j) = gap (r, i) j - 90 := by
            intro j; by_cases h : 90 ≤ gap (r, i) j
            · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
            · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
          simp only [hterm, Finset.sum_sub_distrib, hgap_sum (r, i), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin]
          norm_num
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      exact ⟨hpos_sum, heq_neg ▸ hpos_sum⟩
    -- For every `i : Fin m` and every `s ∈ S (r, i)`, every ray of `L (r, i)` is within `2B` of the cross at `s`,
    -- and `s` is within `B` of the cross at `ang (r, i) 0`!
    have hs_dist_cross : ∀ (i : Fin m) (s : ℝ), s ∈ S (r, i) →
        ∃ t₀ : ℤ, ∃ j₀ : Fin 4,
          |s - (ang (r, i) 0 + 90 * (j₀ : ℝ)) + 360 * (t₀ : ℝ)| ≤ B ∧
          ∀ j : Fin 4, ∃ t : ℤ, |ang (r, i) j - (s + 90 * ((j.1 - j₀.1 : ℤ) : ℝ)) + 360 * (t : ℝ)| ≤ 2 * B := by
      intro i s hs
      let t₀ : ℤ := -⌊(s - ang (r, i) 0) / 360⌋
      let s' : ℝ := s + 360 * (t₀ : ℝ)
      have hs'_Ico : s' ∈ Set.Ico (ang (r, i) 0) (ang (r, i) 0 + 360) := by
        dsimp [s', t₀]
        have hfl := Int.floor_le ((s - ang (r, i) 0) / 360)
        have hlt' := Int.lt_floor_add_one ((s - ang (r, i) 0) / 360)
        push_cast; constructor <;> linarith
      have hs'_S : s' ∈ S (r, i) := by
        change Disjoint (L (r, i) : Set (Euc 2)) (openArcDeg (s + 360 * (t₀ : ℝ)) (90 - δ))
        rw [openArcDeg_add_int_mul_360]; exact hs
      have hinter : S (r, i) ∩ Set.Ico (ang (r, i) 0) (ang (r, i) 0 + 360) =
          ⋃ j : Fin 4, Set.Icc (aCyc (ang (r, i)) j.1) (aCyc (ang (r, i)) (j.1 + 1) - (90 - δ)) := by
        simpa [S, hang_eq (r, i)] using
          missedStart_inter_Ico_eq (hang_mono (r, i)) (hang_mem (r, i)) hg_pos hg_le360
      have hs'_in : s' ∈ ⋃ j : Fin 4, Set.Icc (aCyc (ang (r, i)) j.1) (aCyc (ang (r, i)) (j.1 + 1) - (90 - δ)) := by
        rw [← hinter]; exact ⟨hs'_S, hs'_Ico⟩
      obtain ⟨j₀, hj₀_lo, hj₀_hi⟩ := Set.mem_iUnion.mp hs'_in
      have hposB := (hdev i).1
      have hnegB := (hdev i).2
      have hpref : ∀ idx : Fin 4, -B ≤ ang (r, i) idx - (ang (r, i) 0 + 90 * (idx : ℝ)) ∧
          ang (r, i) idx - (ang (r, i) 0 + 90 * (idx : ℝ)) ≤ B := by
        intro idx
        have hsum_eq : ang (r, i) idx - (ang (r, i) 0 + 90 * (idx : ℝ)) =
            ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (gap (r, i) m - 90) :=
          (sum_fin4_filter_lt (ang (r, i)) idx).symm
        rw [hsum_eq]
        constructor
        · have h1 : ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (90 - gap (r, i) m) ≤ B := by
            calc ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (90 - gap (r, i) m)
                ≤ ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), max 0 (90 - gap (r, i) m) :=
                  Finset.sum_le_sum fun _ _ => le_max_right 0 _
              _ ≤ ∑ m : Fin 4, max 0 (90 - gap (r, i) m) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
              _ ≤ B := hnegB
          have h2 : ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (90 - gap (r, i) m) =
              -(∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (gap (r, i) m - 90)) := by
            rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
          linarith
        · calc ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), (gap (r, i) m - 90)
              ≤ ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < idx.1), max 0 (gap (r, i) m - 90) :=
                Finset.sum_le_sum fun _ _ => le_max_right 0 _
            _ ≤ ∑ m : Fin 4, max 0 (gap (r, i) m - 90) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
            _ ≤ B := hposB
      have haCyc_val : ∀ x : Fin 4, aCyc (ang (r, i)) x.1 = ang (r, i) x := by
        intro x; unfold aCyc
        have h1 : x.1 % 4 = x.1 := Nat.mod_eq_of_lt x.2
        have h2 : x.1 / 4 = 0 := Nat.div_eq_of_lt x.2
        simp [h1, h2]
      have hs'_lo : ang (r, i) j₀ ≤ s' := by rwa [haCyc_val j₀] at hj₀_lo
      have hs'_hi : s' - ang (r, i) j₀ ≤ gap (r, i) j₀ - (90 - δ) := by
        dsimp [gap]; rw [haCyc_val j₀]; linarith
      have hgap_j0_le : gap (r, i) j₀ - (90 - δ) ≤ B := by
        calc gap (r, i) j₀ - (90 - δ)
            ≤ max (0 : ℝ) (gap (r, i) j₀ - (90 - δ)) := le_max_right 0 _
          _ ≤ ∑ m : Fin 4, max (0 : ℝ) (gap (r, i) m - (90 - δ)) :=
              Finset.single_le_sum (fun m _ => le_max_left (0 : ℝ) (gap (r, i) m - (90 - δ))) (Finset.mem_univ j₀)
          _ = circleMeasureDeg (S (r, i)) := (hmeas_S_eq (r, i)).symm
          _ ≤ B := hS_le_B i
      have hs'_up : s' - (ang (r, i) 0 + 90 * (j₀ : ℝ)) ≤ B := by
        have hsum_j0 : ang (r, i) j₀ - (ang (r, i) 0 + 90 * (j₀ : ℝ)) =
            ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < j₀.1), (gap (r, i) m - 90) :=
          (sum_fin4_filter_lt (ang (r, i)) j₀).symm
        have hsum_le : ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 ≤ j₀.1),
            max 0 (gap (r, i) m - (90 - δ)) ≤ B := by
          calc ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 ≤ j₀.1), max 0 (gap (r, i) m - (90 - δ))
              ≤ ∑ m : Fin 4, max 0 (gap (r, i) m - (90 - δ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
            _ = circleMeasureDeg (S (r, i)) := (hmeas_S_eq (r, i)).symm
            _ ≤ B := hS_le_B i
        have hsplit : Finset.univ.filter (fun x : Fin 4 => x.1 ≤ j₀.1) =
            insert j₀ (Finset.univ.filter (fun x : Fin 4 => x.1 < j₀.1)) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; rcases eq_or_lt_of_le h with heq | hlt'
            · exact Or.inl (Fin.ext heq)
            · exact Or.inr hlt'
          · rintro (rfl | hlt'); exact le_rfl; exact hlt'.le
        have hj0_not : j₀ ∉ Finset.univ.filter (fun x : Fin 4 => x.1 < j₀.1) := by simp
        rw [hsplit, Finset.sum_insert hj0_not] at hsum_le
        have h1 : ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < j₀.1), (gap (r, i) m - 90) ≤
            ∑ m ∈ Finset.univ.filter (fun x : Fin 4 => x.1 < j₀.1), max 0 (gap (r, i) m - (90 - δ)) :=
          Finset.sum_le_sum fun m _ => le_trans (by linarith) (le_max_right 0 _)
        have h2 : s' - ang (r, i) j₀ ≤ max 0 (gap (r, i) j₀ - (90 - δ)) :=
          hs'_hi.trans (le_max_right 0 _)
        linarith
      refine ⟨t₀, j₀, ?_, fun j => ?_⟩
      · rw [abs_le]
        have hEq : s - (ang (r, i) 0 + 90 * (j₀ : ℝ)) + 360 * (t₀ : ℝ) =
            s' - (ang (r, i) 0 + 90 * (j₀ : ℝ)) := by dsimp [s']; ring
        rw [hEq]
        exact ⟨by linarith [(hpref j₀).1], hs'_up⟩
      · refine ⟨-t₀, ?_⟩
        have hEq : ang (r, i) j - (s + 90 * ((j.1 - j₀.1 : ℤ) : ℝ)) + 360 * ((-t₀ : ℤ) : ℝ) =
            (ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ))) - (s' - ang (r, i) j₀) := by
          dsimp [s']; push_cast; ring
        rw [hEq]
        have hdiff_B : |ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ))| ≤ B := by
          rw [abs_le]
          by_cases hle : j₀.1 ≤ j.1
          · have hsum_mid : ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ)) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), (gap (r, i) x - 90) :=
              (sum_fin4_filter_Ico (ang (r, i)) hle).symm
            rw [hsum_mid]
            constructor
            · have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), (90 - gap (r, i) x) ≤ B := by
                calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), max 0 (90 - gap (r, i) x) :=
                      Finset.sum_le_sum fun _ _ => le_max_right 0 _
                  _ ≤ ∑ x : Fin 4, max 0 (90 - gap (r, i) x) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
                  _ ≤ B := hnegB
              have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), (90 - gap (r, i) x) =
                  -(∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), (gap (r, i) x - 90)) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
              linarith
            · calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j₀.1 ≤ x.1 ∧ x.1 < j.1), max 0 (gap (r, i) x - 90) :=
                    Finset.sum_le_sum fun _ _ => le_max_right 0 _
                _ ≤ ∑ x : Fin 4, max 0 (gap (r, i) x - 90) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
                _ ≤ B := hposB
          · push Not at hle
            have hsum_mid : ang (r, i) j₀ - (ang (r, i) j + 90 * ((j₀.1 - j.1 : ℤ) : ℝ)) =
                ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), (gap (r, i) x - 90) :=
              (sum_fin4_filter_Ico (ang (r, i)) hle.le).symm
            have hneg_eq : ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ)) =
                -(ang (r, i) j₀ - (ang (r, i) j + 90 * ((j₀.1 - j.1 : ℤ) : ℝ))) := by push_cast; ring
            rw [hneg_eq, hsum_mid]
            constructor
            · have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), (gap (r, i) x - 90) ≤ B := by
                calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), max 0 (gap (r, i) x - 90) :=
                      Finset.sum_le_sum fun _ _ => le_max_right 0 _
                  _ ≤ ∑ x : Fin 4, max 0 (gap (r, i) x - 90) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
                  _ ≤ B := hposB
              linarith
            · have h1 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), (90 - gap (r, i) x) ≤ B := by
                calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), max 0 (90 - gap (r, i) x) :=
                      Finset.sum_le_sum fun _ _ => le_max_right 0 _
                  _ ≤ ∑ x : Fin 4, max 0 (90 - gap (r, i) x) :=
                      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => le_max_left 0 _)
                  _ ≤ B := hnegB
              have h2 : ∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), (90 - gap (r, i) x) =
                  -(∑ x ∈ Finset.univ.filter (fun x : Fin 4 => j.1 ≤ x.1 ∧ x.1 < j₀.1), (gap (r, i) x - 90)) := by
                rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
              linarith
        have hsb : |s' - ang (r, i) j₀| ≤ B := by
          rw [abs_le]; exact ⟨by linarith, by linarith⟩
        calc |(ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ))) - (s' - ang (r, i) j₀)|
            ≤ |ang (r, i) j - (ang (r, i) j₀ + 90 * ((j.1 - j₀.1 : ℤ) : ℝ))| + |s' - ang (r, i) j₀| :=
              abs_sub _ _
          _ ≤ B + B := add_le_add hdiff_B hsb
          _ = 2 * B := by ring
    -- Pick a maximal subset `T ⊆ Fin m` whose sets `S (r, v)` (`v ∈ T`) are pairwise disjoint!
    let Good : Finset (Finset (Fin m)) :=
      Finset.univ.powerset.filter fun T =>
        ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (S (r, u)) (S (r, v))
    have hGood_ne : Good.Nonempty := ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), fun u hu => absurd hu (Finset.notMem_empty _)⟩⟩
    obtain ⟨T, hT_good, hT_max⟩ := Finset.exists_max_image Good Finset.card hGood_ne
    have hT_disj : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → Disjoint (S (r, u)) (S (r, v)) :=
      (Finset.mem_filter.mp hT_good).2
    -- Prove `k ≤ T.card` using `hforce`!
    have hT_ge : k ≤ T.card := by
      by_contra hlt_k
      have hle_km1 : T.card ≤ k - 1 := by omega
      -- Enumerate `T` into `θ : Fin (k - 1) → ℝ` via `ang (r, v) 0`
      let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
      let θ : Fin (k - 1) → ℝ := fun idx =>
        if h : idx.1 < T.card then ang (r, (eT ⟨idx.1, h⟩).1) 0 else 0
      obtain ⟨i, hi_fail⟩ := hforce hk_gt1 θ
      -- By maximality of `T`, `S (r, i)` meets `S (r, v)` for some `v ∈ T`!
      have hmeet : ∃ v ∈ T, (S (r, i) ∩ S (r, v)).Nonempty := by
        by_contra hnone; push Not at hnone
        have hi_not_T : i ∉ T := by
          intro hiT
          have hne_Si : (S (r, i) ∩ S (r, i)).Nonempty := by
            rw [Set.inter_self]
            by_contra hemp
            rw [Set.not_nonempty_iff_eq_empty] at hemp
            have h0 : circleMeasureDeg (S (r, i)) = 0 := by simp [circleMeasureDeg, hemp]
            linarith [hmeas_S_ge (r, i)]
          exact Set.not_nonempty_iff_eq_empty.mpr (hnone i hiT) hne_Si
        have hins_good : insert i T ∈ Good := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
          intro u hu v hv huv
          rcases Finset.mem_insert.mp hu with rfl | huT <;> rcases Finset.mem_insert.mp hv with rfl | hvT
          · exact absurd rfl huv
          · exact Set.disjoint_iff_inter_eq_empty.mpr (hnone v hvT)
          · exact (Set.disjoint_iff_inter_eq_empty.mpr (hnone u huT)).symm
          · exact hT_disj u huT v hvT huv
        have hcard_le := hT_max (insert i T) hins_good
        rw [Finset.card_insert_of_notMem hi_not_T] at hcard_le
        omega
      obtain ⟨v, hvT, s, hsi, hsv⟩ := hmeet
      -- Find index `idx : Fin (k - 1)` with `θ idx = ang (r, v) 0`
      let idx_raw : Fin T.card := eT.symm ⟨v, hvT⟩
      let idx : Fin (k - 1) := ⟨idx_raw.1, lt_of_lt_of_le idx_raw.2 hle_km1⟩
      have hθ_idx : θ idx = ang (r, v) 0 := by
        dsimp [θ, idx]
        rw [if_pos idx_raw.2]
        have : eT idx_raw = ⟨v, hvT⟩ := by simp [idx_raw]
        rw [this]
      -- Show `NearCrossDeg (θ idx) ε₀ (L (r, i))`, contradicting `hi_fail`!
      apply hi_fail (L (r, i)) (hL r i) idx
      rw [hθ_idx]
      obtain ⟨t_v, j_v, hv_dist, _⟩ := hs_dist_cross v s hsv
      obtain ⟨_, j_i, _, hi_dist⟩ := hs_dist_cross i s hsi
      -- Shift indices of `ang (r, i)` cyclically by `j_i - j_v (mod 4)` so ray `j` matches `ang (r, v) 0 + 90 * j`!
      let shift : Fin 4 → Fin 4 := fun j => ⟨(j.1 + j_i.1 + (4 - j_v.1)) % 4, Nat.mod_lt _ (by omega)⟩
      have hshift_bij : Function.Bijective shift := by
        refine (Fintype.bijective_iff_injective_and_card shift).mpr ⟨fun a b hab => ?_, rfl⟩
        have h1 := congrArg Fin.val hab
        dsimp [shift] at h1
        apply Fin.ext; omega
      refine ⟨fun j => ang (r, i) (shift j), ?_, fun j => ?_⟩
      · rw [hang_eq (r, i)]
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          obtain ⟨j, rfl⟩ := hshift_bij.2 a
          exact ⟨j, rfl⟩
        · rintro ⟨j, rfl⟩; exact ⟨shift j, rfl⟩
      · obtain ⟨t_j, ht_j⟩ := hi_dist (shift j)
        -- `((shift j).1 - j_i.1) ≡ (j.1 - j_v.1) (mod 4)`, so `90 * ((shift j).1 - j_i.1) - 90 * (j.1 - j_v.1)` is a multiple of `360`!
        let q_cyc : ℤ := (((shift j).1 : ℤ) - (j_i.1 : ℤ) - ((j.1 : ℤ) - (j_v.1 : ℤ))) / 4
        have hcyc_eq : (((shift j).1 : ℤ) - (j_i.1 : ℤ)) = ((j.1 : ℤ) - (j_v.1 : ℤ)) + 4 * q_cyc := by
          dsimp [q_cyc, shift]; omega
        refine ⟨t_j + t_v - q_cyc, ?_⟩
        have hcomb : ang (r, i) (shift j) - (ang (r, v) 0 + 90 * (j : ℝ)) +
              360 * ((t_j + t_v - q_cyc : ℤ) : ℝ) =
            (ang (r, i) (shift j) - (s + 90 * (((shift j).1 - j_i.1 : ℤ) : ℝ)) + 360 * (t_j : ℝ)) +
            (s - (ang (r, v) 0 + 90 * (j_v : ℝ)) + 360 * (t_v : ℝ)) := by
          have hcr : (((shift j).1 : ℤ) - (j_i.1 : ℤ) : ℝ) =
              ((j.1 : ℤ) - (j_v.1 : ℤ) : ℝ) + 4 * (q_cyc : ℝ) := by exact_mod_cast hcyc_eq
          push_cast at hcr ⊢
          linarith
        rw [hcomb]
        calc |(ang (r, i) (shift j) - (s + 90 * (((shift j).1 - j_i.1 : ℤ) : ℝ)) + 360 * (t_j : ℝ)) +
              (s - (ang (r, v) 0 + 90 * (j_v : ℝ)) + 360 * (t_v : ℝ))|
            ≤ |ang (r, i) (shift j) - (s + 90 * (((shift j).1 - j_i.1 : ℤ) : ℝ)) + 360 * (t_j : ℝ)| +
              |s - (ang (r, v) 0 + 90 * (j_v : ℝ)) + 360 * (t_v : ℝ)| := abs_add_le _ _
          _ ≤ 2 * B + B := add_le_add ht_j hv_dist
          _ = 3 * B := by ring
          _ < ε₀ := h3B_lt
    -- Now `T` has `k` pairwise disjoint `S (r, v)` subsets of `U r`, so `k * (4 * δ) ≤ B ≤ 360 / q`!
    have hsum_T_le : ∑ v ∈ T, circleMeasureDeg (S (r, v)) ≤ B := by
      have hle_enn : ∑ v ∈ T, volume (S (r, v) ∩ Set.Ico 0 360) ≤ volume (U r ∩ Set.Ico 0 360) := by
        rw [← measure_biUnion_finset (fun u hu v hv huv => (hT_disj u hu v hv huv).mono Set.inter_subset_left Set.inter_subset_left)
          (fun v _ => (hS_meas (r, v)).inter measurableSet_Ico)]
        exact measure_mono (Set.iUnion₂_subset fun v _ =>
          Set.inter_subset_inter_left _ (Set.subset_iUnion (fun j => S (r, j)) v))
      have hfin_U : volume (U r ∩ Set.Ico 0 360) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      have hfin_S : ∀ v ∈ T, volume (S (r, v) ∩ Set.Ico 0 360) ≠ ⊤ := fun v _ =>
        ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
          (measure_mono Set.inter_subset_right)
      have htr := ENNReal.toReal_mono hfin_U hle_enn
      rw [ENNReal.toReal_sum hfin_S] at htr
      exact htr
    have hk_bound : (k : ℝ) * (4 * δ) ≤ B := by
      calc (k : ℝ) * (4 * δ)
          ≤ (T.card : ℝ) * (4 * δ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hT_ge) (by linarith)
        _ = ∑ _v ∈ T, (4 * δ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ T, circleMeasureDeg (S (r, v)) := Finset.sum_le_sum fun v _ => hmeas_S_ge (r, v)
        _ ≤ B := hsum_T_le
    have hfinal : (q : ℝ) * (k : ℝ) * δ ≤ 90 := by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
      have h1 : (k : ℝ) * (4 * δ) ≤ 360 / (q : ℝ) := hk_bound.trans hB_le
      have h2 : (q : ℝ) * ((k : ℝ) * (4 * δ)) ≤ 360 := (le_div_iff₀' hq_pos).mp h1
      linarith
    have hcontra : 90 < (q : ℝ) * (k : ℝ) * δ := by
      have := (div_lt_iff₀' hqk_pos).mp hδ_gt_bound
      linarith
    linarith

end HadwigerChromatic.Planar
