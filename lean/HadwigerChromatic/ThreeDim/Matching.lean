-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
public import HadwigerChromatic.Core.Basic
public import HadwigerChromatic.Core.Witnesses
public import HadwigerChromatic.Core.Parallelotope
public import HadwigerChromatic.Core.FiberTilt
public import HadwigerChromatic.Core.DanzerGrunbaum
public import HadwigerChromatic.Core.FiberTiltBridge
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 10.7 (`thm:matching`): Compatible Matchings, Large Caps, and Kernels of High Dimension

Proves Section 18 (`sec:matching`, including Lemma `lem:common-trans`) of the paper (version 1).
-/

open Set Finset MeasureTheory
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.ThreeDim

/-! ## Section 1: Orthogonal Rotations, Centered Inradius Helpers, and Fiber Illumination -/

section Helpers

/-- Any unit vector `u` in `Euc r` can be mapped to any other unit vector `v` by a linear isometry
equivalence (via a Householder reflection when `u ≠ v`). -/
private lemma exists_linearIsometryEquiv_map_unit {r : ℕ} {u v : Euc r}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U : Euc r ≃ₗᵢ[ℝ] Euc r, U u = v := by
  by_cases huv : u = v
  · exact ⟨LinearIsometryEquiv.refl ℝ (Euc r), by simpa using huv⟩
  · let w : Euc r := u - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr huv
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hw_sq_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := hw_sq_pos.ne'
    let reflFun : Euc r →ₗ[ℝ] Euc r :=
      LinearMap.id - (2 / ‖w‖ ^ 2) • (innerSL ℝ w).toLinearMap.smulRight w
    have hrefl_apply : ∀ x : Euc r,
        reflFun x = x - ((2 / ‖w‖ ^ 2) * inner ℝ w x) • w := by
      intro x
      simp [reflFun, mul_smul]
    have hnorm : ∀ x : Euc r, ‖reflFun x‖ = ‖x‖ := by
      intro x
      have hsq : ‖reflFun x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [hrefl_apply, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, real_inner_comm x w]
        field_simp [hw_sq_ne]
        ring
      nlinarith [norm_nonneg (reflFun x), norm_nonneg x]
    have hinv : ∀ x : Euc r, reflFun (reflFun x) = x := by
      intro x
      rw [hrefl_apply, hrefl_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hcoeff :
          ((2 / ‖w‖ ^ 2) * (inner ℝ w x - (2 / ‖w‖ ^ 2) * inner ℝ w x * ‖w‖ ^ 2)) =
          -((2 / ‖w‖ ^ 2) * inner ℝ w x) := by
        field_simp [hw_sq_ne]
        ring
      rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
    let e : Euc r ≃ₗ[ℝ] Euc r := LinearEquiv.ofLinear reflFun reflFun
      (LinearMap.ext hinv) (LinearMap.ext hinv)
    let U : Euc r ≃ₗᵢ[ℝ] Euc r :=
      { toLinearEquiv := e
        norm_map' := hnorm }
    refine ⟨U, ?_⟩
    change reflFun u = v
    rw [hrefl_apply]
    have hw_sq_eq : ‖w‖ ^ 2 = 2 - 2 * inner ℝ u v := by
      dsimp [w]
      rw [norm_sub_sq_real, hu, hv]
      ring
    have hwu : inner ℝ w u = 1 - inner ℝ u v := by
      dsimp [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu, real_inner_comm v u]
      ring
    have hcoef : (2 / ‖w‖ ^ 2) * inner ℝ w u = 1 := by
      rw [hwu]
      have h2 : ‖w‖ ^ 2 = 2 * (1 - inner ℝ u v) := by linarith
      rw [h2]
      have hne : 1 - inner ℝ u v ≠ 0 := by
        intro h0
        apply hw_sq_ne
        linarith
      field_simp [hne]
    rw [hcoef, one_smul]
    simp [w]

private lemma supportFunc_image_linearIsometryEquiv {r : ℕ} (U : Euc r ≃ₗᵢ[ℝ] Euc r)
    (L : Finset (Euc r)) (y : Euc r) :
    supportFunc (L.image U) y = supportFunc L (U.symm y) := by
  unfold supportFunc
  by_cases hL : L.Nonempty
  · have hLU : (L.image U).Nonempty := hL.image U
    simp only [hL, hLU, ↓reduceDIte]
    rw [Finset.sup'_image]
    congr 1
    ext u
    have h1 : y = U (U.symm y) := (U.apply_symm_apply y).symm
    conv_lhs => rw [h1]
    exact U.inner_map_map (U.symm y) u
  · have hLU : ¬ (L.image U).Nonempty := fun h => hL (Finset.image_nonempty.mp h)
    simp [hL, hLU]

private lemma centeredInradius_image_linearIsometryEquiv {r : ℕ} (U : Euc r ≃ₗᵢ[ℝ] Euc r)
    (L : Finset (Euc r)) :
    centeredInradius (L.image U) = centeredInradius L := by
  unfold centeredInradius
  congr 1
  ext t
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨U.symm y, by rw [U.symm.norm_map, hy], ?_⟩
    exact supportFunc_image_linearIsometryEquiv U L y
  · rintro ⟨y, hy, rfl⟩
    refine ⟨U y, by rw [U.norm_map, hy], ?_⟩
    rw [supportFunc_image_linearIsometryEquiv, U.symm_apply_apply]

private lemma centeredInradius_mono {r : ℕ} (hr : 1 ≤ r) {L₁ L₂ : Finset (Euc r)}
    (hL₁ : L₁.Nonempty) (hsub : L₁ ⊆ L₂) :
    centeredInradius L₁ ≤ centeredInradius L₂ := by
  apply le_centeredInradius_of_forall hr (hL₁.mono hsub)
  intro y hy
  obtain ⟨d, hd₁, hle⟩ := exists_mem_ge_centeredInradius hL₁ hy
  exact ⟨d, hsub hd₁, hle⟩

private lemma exists_orthantTransversal' {r : ℕ} (hr : 1 ≤ r) {f : Fin r → (Euc r →ₗ[ℝ] ℝ)}
    (hf : LinearIndependent ℝ f) :
    ∃ T : (Fin r → Bool) → Euc r, IsOrthantTransversal f T := by
  haveI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hcard : Fintype.card (Fin r) = Module.finrank ℝ (Module.Dual ℝ (Euc r)) := by
    rw [Fintype.card_fin, Subspace.dual_finrank_eq, finrank_euclideanSpace_fin]
  let b : Module.Basis (Fin r) ℝ (Module.Dual ℝ (Euc r)) :=
    basisOfLinearIndependentOfCardEqFinrank hf hcard
  have hev : Function.Surjective (fun v : Euc r => fun i : Fin r => f i v) := by
    intro c
    let φ : Module.Dual ℝ (Euc r) →ₗ[ℝ] ℝ := b.constr ℝ c
    let v : Euc r := (Module.evalEquiv ℝ (Euc r)).symm φ
    refine ⟨v, ?_⟩
    ext i
    dsimp only
    have h1 : f i v = φ (b i) := by
      change (Module.evalEquiv ℝ (Euc r)) v (f i) = φ (b i)
      rw [LinearEquiv.apply_symm_apply]
      congr 1
      exact (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hf hcard) i).symm
    rw [h1, Module.Basis.constr_basis]
  have hvec : ∀ σ : Fin r → Bool, ∃ w : Euc r, ∀ i : Fin r, f i w = signVal (σ i) := by
    intro σ
    obtain ⟨w, hw⟩ := hev (fun i => signVal (σ i))
    exact ⟨w, fun i => congrFun hw i⟩
  choose w hw using hvec
  refine ⟨fun σ => (‖w σ‖)⁻¹ • w σ, fun σ => ?_⟩
  have hw_ne : w σ ≠ 0 := by
    intro h0
    have h1 := hw σ ⟨0, hr⟩
    rw [h0, map_zero] at h1
    cases hσ : σ ⟨0, hr⟩ <;> simp [signVal, hσ] at h1
  have hnorm_pos : 0 < ‖w σ‖ := norm_pos_iff.mpr hw_ne
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  · intro i
    simp only [map_smul, smul_eq_mul, hw σ i]
    have hsq : signVal (σ i) * signVal (σ i) = 1 := by
      cases σ i <;> simp [signVal]
    have : signVal (σ i) * ((‖w σ‖)⁻¹ * signVal (σ i)) = (‖w σ‖)⁻¹ := by
      calc signVal (σ i) * ((‖w σ‖)⁻¹ * signVal (σ i))
          = (‖w σ‖)⁻¹ * (signVal (σ i) * signVal (σ i)) := by ring
        _ = (‖w σ‖)⁻¹ := by rw [hsq, mul_one]
    rw [this]
    exact inv_pos.mpr hnorm_pos

private lemma isConvexBody_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] F) {C : Set E} (hC : IsConvexBody C) :
    IsConvexBody (e '' C) := by
  refine ⟨hC.convex.linear_image e.toLinearMap, hC.isCompact.image e.continuous, ?_⟩
  obtain ⟨x, hx⟩ := hC.interior_nonempty
  refine ⟨e x, ?_⟩
  change e.toHomeomorph x ∈ interior (e.toHomeomorph '' C)
  rw [← e.toHomeomorph.image_interior C]
  exact ⟨x, hx, rfl⟩

private lemma hasFullFiber_of_hasFiberOrthantTransversalWith {n r : ℕ}
    {π : Euc (n + r) →ₗ[ℝ] Euc n} {K : Set (Euc (n + r))} {p : Euc n}
    {ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π} {f : Fin r → (Euc r →ₗ[ℝ] ℝ)}
    (h : HasFiberOrthantTransversalWith π K p ι f) :
    HasFullFiber π K p := by
  obtain ⟨z₀, hz₀, _, hC, _⟩ := h
  refine ⟨z₀, hz₀, ?_⟩
  have himg : ι '' (ι ⁻¹' fiberInKer π K z₀) = fiberInKer π K z₀ :=
    Set.image_preimage_eq _ ι.surjective
  rw [← himg]
  exact isConvexBody_image_linearIsometryEquiv ι hC

/-- Translating `Illuminates` in the pulled-back fiber `ι ⁻¹' fiberInKer π K z₀` back to
`RelIlluminates` on `fiber π K p`. -/
private lemma relIlluminates_fiber_of_illuminates_preimage {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} {p : Euc n} {z₀ : Euc (n + r)} (hz₀ : z₀ ∈ fiber π K p)
    {x d : Euc r}
    (hill : Illuminates (ι ⁻¹' fiberInKer π K z₀) d x) :
    RelIlluminates (fiber π K p) (ι d : Euc (n + r)) (z₀ + (ι x : Euc (n + r))) := by
  rcases hill with ⟨hd_ne, s, hs, hxs_int⟩
  have hιd_ne : (ι d : Euc (n + r)) ≠ 0 := by
    intro h0
    apply hd_ne
    apply ι.injective
    exact Subtype.ext (by simpa using h0)
  refine ⟨hιd_ne, s, hs, ?_⟩
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hxs_int
  obtain ⟨rV, hrV_pos, hball⟩ := hxs_int
  let q₀ : Euc (n + r) := (z₀ + (ι x : Euc (n + r))) + s • (ι d : Euc (n + r))
  have hq₀_eq : q₀ = z₀ + (ι (x + s • d) : Euc (n + r)) := by
    simp [q₀, map_add, map_smul, add_assoc]
  have hq₀_fib : q₀ ∈ fiber π K p := by
    have hmem : x + s • d ∈ ι ⁻¹' fiberInKer π K z₀ := hball (Metric.mem_ball_self hrV_pos)
    refine ⟨?_, ?_⟩
    · rw [hq₀_eq]; exact hmem
    · rw [hq₀_eq]
      exact show π (z₀ + (ι (x + s • d) : Euc (n + r))) = p by
        rw [map_add, (ι (x + s • d)).2, add_zero]; exact hz₀.2
  have hq₀_sp : q₀ ∈ affineSpan ℝ (fiber π K p) := subset_affineSpan ℝ _ hq₀_fib
  refine ⟨⟨q₀, hq₀_sp⟩, ?_, rfl⟩
  rw [mem_interior_iff_mem_nhds, nhds_induced]
  refine ⟨Metric.ball q₀ rV, Metric.ball_mem_nhds q₀ hrV_pos, ?_⟩
  intro y hy
  have hy_sub : (y : Euc (n + r)) - z₀ ∈ LinearMap.ker π := by
    have hsub_aff : affineSpan ℝ (fiber π K p) ≤
        AffineSubspace.comap π.toAffineMap (AffineSubspace.mk' p (⊥ : Submodule ℝ (Euc n))) := by
      rw [affineSpan_le]
      intro w hw
      change π w ∈ AffineSubspace.mk' p (⊥ : Submodule ℝ (Euc n))
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero]
      exact hw.2
    have hyπ : π (y : Euc (n + r)) = p := by
      have h1 := hsub_aff y.2
      change π (y : Euc (n + r)) ∈ AffineSubspace.mk' p (⊥ : Submodule ℝ (Euc n)) at h1
      rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at h1
      exact h1
    rw [LinearMap.mem_ker, map_sub, hyπ, hz₀.2, sub_self]
  let v : Euc r := ι.symm ⟨(y : Euc (n + r)) - z₀, hy_sub⟩
  have hv_ball : v ∈ Metric.ball (x + s • d) rV := by
    rw [Metric.mem_ball, dist_eq_norm]
    have h1 : ‖v - (x + s • d)‖ = ‖(y : Euc (n + r)) - q₀‖ := by
      calc ‖v - (x + s • d)‖
          = ‖ι (v - (x + s • d))‖ := (ι.norm_map _).symm
        _ = ‖((ι v : LinearMap.ker π) : Euc (n + r)) - (ι (x + s • d) : Euc (n + r))‖ := by
            simp [map_sub]
        _ = ‖(y : Euc (n + r)) - q₀‖ := by
            have hιv : ((ι v : LinearMap.ker π) : Euc (n + r)) = (y : Euc (n + r)) - z₀ := by
              simp [v]
            rw [hιv, hq₀_eq]
            congr 1; abel
    rw [h1]
    simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hv_mem : v ∈ ι ⁻¹' fiberInKer π K z₀ := hball hv_ball
  change (y : Euc (n + r)) ∈ fiber π K p
  have hy_eq : (y : Euc (n + r)) = z₀ + (ι v : Euc (n + r)) := by
    have hιv : ((ι v : LinearMap.ker π) : Euc (n + r)) = (y : Euc (n + r)) - z₀ := by
      simp [v]
    rw [hιv]; abel
  refine ⟨?_, ?_⟩
  · rw [hy_eq]; exact hv_mem
  · rw [hy_eq]
    exact show π (z₀ + (ι v : Euc (n + r))) = p by
      rw [map_add, (ι v).2, add_zero]; exact hz₀.2

/-- If `K_p` has `HasFiberOrthantTransversalWith π K p ι f` and `T` is an open-orthant transversal
for `f`, then `transversalSet T` relatively illuminates every point of `fiber π K p`. -/
private lemma relIlluminates_fiber_of_orthantTransversal {n r : ℕ}
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    {K : Set (Euc (n + r))} {p : Euc n} {f : Fin r → (Euc r →ₗ[ℝ] ℝ)}
    (hfib : HasFiberOrthantTransversalWith π K p ι f)
    {T : (Fin r → Bool) → Euc r} (hT : IsOrthantTransversal f T) :
    ∀ z ∈ fiber π K p, ∃ d ∈ transversalSet T, RelIlluminates (fiber π K p) (ι d : Euc (n + r)) z := by
  obtain ⟨z₀, hz₀, _, hC, hT_ill⟩ := hfib
  intro z hz
  have hz_sub : z - z₀ ∈ LinearMap.ker π := by
    rw [LinearMap.mem_ker, map_sub, hz.2, hz₀.2, sub_self]
  let x : Euc r := ι.symm ⟨z - z₀, hz_sub⟩
  have hz_eq : z = z₀ + (ι x : Euc (n + r)) := by
    have hιx : ((ι x : LinearMap.ker π) : Euc (n + r)) = z - z₀ := by simp [x]
    rw [hιx]; abel
  have hxC : x ∈ ι ⁻¹' fiberInKer π K z₀ := by
    change z₀ + (ι x : Euc (n + r)) ∈ K
    rw [← hz_eq]; exact hz.1
  by_cases hxint : x ∈ interior (ι ⁻¹' fiberInKer π K z₀)
  · let σ₀ : Fin r → Bool := fun _ => true
    have hd_mem : T σ₀ ∈ transversalSet T := Finset.mem_image_of_mem T (Finset.mem_univ σ₀)
    have hd_ne : T σ₀ ≠ 0 := by
      intro h0
      have := (hT σ₀).1
      rw [h0, norm_zero] at this
      norm_num at this
    refine ⟨T σ₀, hd_mem, ?_⟩
    rw [hz_eq]
    exact relIlluminates_fiber_of_illuminates_preimage π ι hz₀
      (illuminates_of_mem_interior hd_ne hxint)
  · have hxfr : x ∈ frontier (ι ⁻¹' fiberInKer π K z₀) := by
      rw [hC.frontier_eq_sdiff]; exact ⟨hxC, hxint⟩
    obtain ⟨d, hd_mem, hd_ill⟩ := hT_ill T hT x hxfr
    refine ⟨d, hd_mem, ?_⟩
    rw [hz_eq]
    exact relIlluminates_fiber_of_illuminates_preimage π ι hz₀ hd_ill

end Helpers

/-! ## Section 2: Lemma `lem:common-trans` (Common Open-Orthant Transversal for Two Bases) -/

section CommonTransversal

/-- If `f ≠ 0` and `ker f ≤ ker g` for linear forms `f, g : V →ₗ[ℝ] ℝ`, then `g = c • f`. -/
private lemma exists_smul_eq_of_ker_le {V : Type} [AddCommGroup V] [Module ℝ V]
    {f g : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) (hker : LinearMap.ker f ≤ LinearMap.ker g) :
    ∃ c : ℝ, g = c • f := by
  have ⟨u₀, hu₀⟩ : ∃ u₀ : V, f u₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext h)
  refine ⟨g u₀ / f u₀, LinearMap.ext fun x => ?_⟩
  have hmem : x - (f x / f u₀) • u₀ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀, sub_self]
  have hg := LinearMap.mem_ker.mp (hker hmem)
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [hg]
  ring

/-- The kernel of a nonzero linear form on an `(r + 2)`-dimensional real vector space has
dimension `r + 1`. -/
private lemma finrank_ker_linearForm {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (hdim : Module.finrank ℝ V = r + 2)
    {f : V →ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) = r + 1 := by
  have ⟨u₀, hu₀⟩ : ∃ u₀ : V, f u₀ ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext h)
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact ⟨(y / f u₀) • u₀, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hu₀]⟩
  have hadd := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, Module.finrank_self, hdim] at hadd
  omega

/-- Finite perturbation preserving strict positivity of finitely many linear inequalities. -/
private lemma exists_pos_perturb {V : Type} [AddCommGroup V] [Module ℝ V]
    {ι : Type*} [Fintype ι] (φ : ι → V →ₗ[ℝ] ℝ) (c : ι → ℝ) (w u : V)
    (hw : ∀ i : ι, 0 < c i * φ i w) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, 0 < c i * φ i (w + ε • u) := by
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · let m₀ : ℝ := Finset.univ.inf' hne (fun i => c i * φ i w)
    have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff hne).mpr (fun i _ => hw i)
    let M : ℝ := 1 + ∑ i : ι, |c i * φ i u|
    have hM : 0 < M := by
      have hsum : 0 ≤ ∑ i : ι, |c i * φ i u| := Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    let ε : ℝ := m₀ / (2 * M)
    have hε : 0 < ε := by positivity
    refine ⟨ε, hε, fun i => ?_⟩
    rw [map_add, map_smul, smul_eq_mul, mul_add]
    have hle_m₀ : m₀ ≤ c i * φ i w := Finset.inf'_le (f := fun j => c j * φ j w) (Finset.mem_univ i)
    have hle_M : |c i * φ i u| ≤ M := by
      have h1 : |c i * φ i u| ≤ ∑ j : ι, |c j * φ j u| :=
        Finset.single_le_sum (f := fun j => |c j * φ j u|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      linarith
    have hbound : |ε * (c i * φ i u)| ≤ m₀ / 2 := by
      rw [abs_mul, abs_of_pos hε]
      calc ε * |c i * φ i u| ≤ ε * M := mul_le_mul_of_nonneg_left hle_M hε.le
        _ = m₀ / 2 := by dsimp [ε]; field_simp [hM.ne']
    have hneg : -(m₀ / 2) ≤ ε * (c i * φ i u) := by
      linarith [neg_abs_le (ε * (c i * φ i u))]
    have hmul : c i * (ε * φ i u) = ε * (c i * φ i u) := by ring
    linarith
  · refine ⟨1, one_pos, fun i => False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

private lemma finsupp_sum_apply {α β : Type*} [AddCommMonoid β] {ι : Type*}
    (s : Finset ι) (g : ι → α →₀ β) (a : α) :
    (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih => simp [ih]

/-- Induction step core for Lemma `lem:common-trans`: on any finite-dimensional real vector space
`V` of dimension `r + 1`, two linearly independent `(r + 1)`-tuples of linear forms `A, B` have
a bijection `e` on sign patterns and vectors `v σ` lying in both open orthant `(A, σ)` and
open orthant `(B, e σ)`. -/
private lemma exists_common_orthant_vec :
    ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      Module.finrank ℝ V = r + 1 →
      ∀ (A B : Fin (r + 1) → V →ₗ[ℝ] ℝ),
        LinearIndependent ℝ A → LinearIndependent ℝ B →
        ∃ (e : (Fin (r + 1) → Bool) ≃ (Fin (r + 1) → Bool))
          (v : (Fin (r + 1) → Bool) → V),
          (∀ σ i, 0 < signVal (σ i) * A i (v σ)) ∧
          (∀ σ j, 0 < signVal (e σ j) * B j (v σ)) := by
  intro r
  induction r with
  | zero =>
    intro V _ _ _ hdim A B hA hB
    have hA0 : A 0 ≠ 0 := hA.ne_zero 0
    have hB0 : B 0 ≠ 0 := hB.ne_zero 0
    have ⟨w, hwA⟩ : ∃ w : V, A 0 w = 1 := by
      have ⟨u, hu⟩ : ∃ u : V, A 0 u ≠ 0 := by
        by_contra h; push_neg at h; exact hA0 (LinearMap.ext h)
      exact ⟨(A 0 u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    have hwB_ne : B 0 w ≠ 0 := by
      intro h0
      have hsub : LinearMap.ker (A 0) = ⊥ := by
        have hadd := LinearMap.finrank_range_add_finrank_ker (A 0)
        have hrange : LinearMap.range (A 0) = ⊤ := by
          rw [eq_top_iff]; intro y _; exact ⟨y • w, by rw [map_smul, smul_eq_mul, hwA, mul_one]⟩
        rw [hrange, finrank_top, Module.finrank_self, hdim] at hadd
        exact Submodule.finrank_eq_zero.mp (by omega)
      have ⟨c, hc⟩ := exists_smul_eq_of_ker_le (g := B 0) hA0 (by rw [hsub]; exact bot_le)
      have h1 : B 0 w = c * A 0 w := by rw [hc]; rfl
      rw [hwA, mul_one, h0] at h1
      apply hB0
      rw [hc, ← h1, zero_smul]
    by_cases hwB_pos : 0 < B 0 w
    · refine ⟨Equiv.refl _, fun σ => signVal (σ 0) • w, ?_, ?_⟩
      · intro σ i
        have hi0 : i = 0 := Fin.ext (by omega); subst hi0
        rw [map_smul, smul_eq_mul, hwA, mul_one]
        cases σ 0 <;> simp [signVal]
      · intro σ j
        have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        simp only [Equiv.refl_apply, map_smul, smul_eq_mul]
        have hsq : signVal (σ 0) * (signVal (σ 0) * B 0 w) = B 0 w := by
          cases σ 0 <;> simp [signVal]
        rw [hsq]; exact hwB_pos
    · have hwB_neg : B 0 w < 0 := lt_of_le_of_ne (not_lt.mp hwB_pos) hwB_ne
      let flip : (Fin 1 → Bool) ≃ (Fin 1 → Bool) :=
        { toFun := fun σ i => !(σ i)
          invFun := fun σ i => !(σ i)
          left_inv := fun σ => by ext i; simp
          right_inv := fun σ => by ext i; simp }
      refine ⟨flip, fun σ => signVal (σ 0) • w, ?_, ?_⟩
      · intro σ i
        have hi0 : i = 0 := Fin.ext (by omega); subst hi0
        rw [map_smul, smul_eq_mul, hwA, mul_one]
        cases σ 0 <;> simp [signVal]
      · intro σ j
        have hj0 : j = 0 := Fin.ext (by omega); subst hj0
        simp only [flip, Equiv.coe_fn_mk, map_smul, smul_eq_mul]
        have hsq : signVal (!(σ 0)) * (signVal (σ 0) * B 0 w) = -B 0 w := by
          cases σ 0 <;> simp [signVal]
        rw [hsq]; linarith
  | succ r ih =>
    intro V _ _ _ hdim A B hA hB
    have hcard : Fintype.card (Fin (r + 2)) = Module.finrank ℝ (Module.Dual ℝ V) := by
      rw [Fintype.card_fin, Subspace.dual_finrank_eq, hdim]
    let bA : Module.Basis (Fin (r + 2)) ℝ (Module.Dual ℝ V) :=
      basisOfLinearIndependentOfCardEqFinrank hA hcard
    let bB : Module.Basis (Fin (r + 2)) ℝ (Module.Dual ℝ V) :=
      basisOfLinearIndependentOfCardEqFinrank hB hcard
    have hbA_eq : ∀ i, bA i = A i := fun i =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hA hcard) i
    have hbB_eq : ∀ j, bB j = B j := fun j =>
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hB hcard) j
    -- Find `j` such that `M 0 j ≠ 0` and `N j 0 ≠ 0` (since `∑ j, M 0 j * N j 0 = 1`).
    let M0 : Fin (r + 2) → ℝ := fun j => bB.repr (A 0) j
    let N0 : Fin (r + 2) → ℝ := fun j => bA.repr (B j) 0
    have hsum_one : ∑ j : Fin (r + 2), M0 j * N0 j = 1 := by
      have hdecomp : A 0 = ∑ j : Fin (r + 2), M0 j • B j := by
        have h1 := (bB.sum_repr (A 0)).symm
        simpa [M0, hbB_eq] using h1
      have h2 := congrArg (fun φ => bA.repr φ 0) hdecomp
      rw [← hbA_eq 0, bA.repr_self, Finsupp.single_eq_same] at h2
      rw [map_sum, finsupp_sum_apply] at h2
      simpa [N0, map_smul, Finsupp.smul_apply, smul_eq_mul] using h2.symm
    have ⟨j, hMj, hNj⟩ : ∃ j : Fin (r + 2), M0 j ≠ 0 ∧ N0 j ≠ 0 := by
      by_contra h
      push_neg at h
      have hzero : ∑ j : Fin (r + 2), M0 j * N0 j = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hMk : M0 k = 0
        · simp [hMk]
        · simp [h k hMk]
      linarith
    -- Define the reduced families `A' = A ∘ Fin.succ` and `B' = B ∘ j.succAbove`.
    let WA : Submodule ℝ V := LinearMap.ker (A 0)
    let WB : Submodule ℝ V := LinearMap.ker (B j)
    have hA0_ne : A 0 ≠ 0 := hA.ne_zero 0
    have hBj_ne : B j ≠ 0 := hB.ne_zero j
    have hdimWA : Module.finrank ℝ WA = r + 1 := finrank_ker_linearForm hdim hA0_ne
    have hdimWB : Module.finrank ℝ WB = r + 1 := finrank_ker_linearForm hdim hBj_ne
    let A'_WA : Fin (r + 1) → WA →ₗ[ℝ] ℝ := fun k => (A k.succ).domRestrict WA
    let B'_WA : Fin (r + 1) → WA →ₗ[ℝ] ℝ := fun k => (B (j.succAbove k)).domRestrict WA
    let A'_WB : Fin (r + 1) → WB →ₗ[ℝ] ℝ := fun k => (A k.succ).domRestrict WB
    let B'_WB : Fin (r + 1) → WB →ₗ[ℝ] ℝ := fun k => (B (j.succAbove k)).domRestrict WB
    -- Linear independence of all four restricted families!
    have hLI_AWA : LinearIndependent ℝ A'_WA := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hker : LinearMap.ker (A 0) ≤ LinearMap.ker (∑ k : Fin (r + 1), c k • A k.succ) := by
        intro x hx
        rw [LinearMap.mem_ker]
        have hx' := LinearMap.congr_fun hc ⟨x, hx⟩
        simpa [A'_WA] using hx'
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_ker_le hA0_ne hker
      let d : Fin (r + 2) → ℝ := Fin.cons (-lam) c
      have hcomb : ∑ i : Fin (r + 2), d i • A i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [d, Fin.cons_zero, Fin.cons_succ, neg_smul]
        rw [hlam]; abel
      have hd0 := Fintype.linearIndependent_iff.mp hA d hcomb
      intro k
      exact hd0 k.succ
    have hLI_BWA : LinearIndependent ℝ B'_WA := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hker : LinearMap.ker (A 0) ≤
          LinearMap.ker (∑ k : Fin (r + 1), c k • B (j.succAbove k)) := by
        intro x hx
        rw [LinearMap.mem_ker]
        have hx' := LinearMap.congr_fun hc ⟨x, hx⟩
        simpa [B'_WA] using hx'
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_ker_le hA0_ne hker
      have hlam0 : lam = 0 := by
        have h1 := congrArg (fun φ => bB.repr φ j) hlam
        rw [map_sum, finsupp_sum_apply] at h1
        have hlhs : ∑ k : Fin (r + 1), (bB.repr (c k • B (j.succAbove k))) j = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hbB_eq, bB.repr_self,
            Finsupp.single_eq_of_ne (j.succAbove_ne k).symm, mul_zero]
        rw [hlhs, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hMj
      rw [hlam0, zero_smul] at hlam
      have hBsub : LinearIndependent ℝ (B ∘ j.succAbove) := hB.comp j.succAbove j.succAbove_right_injective
      exact Fintype.linearIndependent_iff.mp hBsub c hlam
    have hLI_BWB : LinearIndependent ℝ B'_WB := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hker : LinearMap.ker (B j) ≤
          LinearMap.ker (∑ k : Fin (r + 1), c k • B (j.succAbove k)) := by
        intro x hx
        rw [LinearMap.mem_ker]
        have hx' := LinearMap.congr_fun hc ⟨x, hx⟩
        simpa [B'_WB] using hx'
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_ker_le hBj_ne hker
      have hlam0 : lam = 0 := by
        have h1 := congrArg (fun φ => bB.repr φ j) hlam
        rw [map_sum, finsupp_sum_apply] at h1
        have hlhs : ∑ k : Fin (r + 1), (bB.repr (c k • B (j.succAbove k))) j = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hbB_eq, bB.repr_self,
            Finsupp.single_eq_of_ne (j.succAbove_ne k).symm, mul_zero]
        rw [hlhs, map_smul, Finsupp.smul_apply, smul_eq_mul, ← hbB_eq, bB.repr_self,
          Finsupp.single_eq_same, mul_one] at h1
        exact h1.symm
      rw [hlam0, zero_smul] at hlam
      have hBsub : LinearIndependent ℝ (B ∘ j.succAbove) := hB.comp j.succAbove j.succAbove_right_injective
      exact Fintype.linearIndependent_iff.mp hBsub c hlam
    have hLI_AWB : LinearIndependent ℝ A'_WB := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hker : LinearMap.ker (B j) ≤ LinearMap.ker (∑ k : Fin (r + 1), c k • A k.succ) := by
        intro x hx
        rw [LinearMap.mem_ker]
        have hx' := LinearMap.congr_fun hc ⟨x, hx⟩
        simpa [A'_WB] using hx'
      obtain ⟨lam, hlam⟩ := exists_smul_eq_of_ker_le hBj_ne hker
      have hlam0 : lam = 0 := by
        have h1 := congrArg (fun φ => bA.repr φ 0) hlam
        rw [map_sum, finsupp_sum_apply] at h1
        have hlhs : ∑ k : Fin (r + 1), (bA.repr (c k • A k.succ)) 0 = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ← hbA_eq, bA.repr_self,
            Finsupp.single_eq_of_ne (Fin.succ_ne_zero k).symm, mul_zero]
        rw [hlhs, map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hNj
      rw [hlam0, zero_smul] at hlam
      have hAsub : LinearIndependent ℝ (A ∘ Fin.succ) := hA.comp Fin.succ (Fin.succ_injective _)
      exact Fintype.linearIndependent_iff.mp hAsub c hlam
    -- Equivs splitting `Fin (r + 2) → Bool` at `0` and at `j`.
    let splitA : (Fin (r + 2) → Bool) ≃ Bool × (Fin (r + 1) → Bool) :=
      { toFun := fun σ => (σ 0, fun k => σ k.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun σ => by ext i; refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p => by ext <;> simp }
    let splitB : (Fin (r + 2) → Bool) ≃ Bool × (Fin (r + 1) → Bool) :=
      { toFun := fun σ => (σ j, fun k => σ (j.succAbove k))
        invFun := fun p => j.insertNth p.1 p.2
        left_inv := fun σ => by
          ext i
          by_cases hij : i = j
          · subst hij; simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
            simp
        right_inv := fun p => by ext <;> simp }
    -- Pick `uA : V` with `A 0 uA = 1` and `uB : V` with `B j uB = 1`.
    have ⟨uA, huA⟩ : ∃ uA : V, A 0 uA = 1 := by
      have ⟨u, hu⟩ : ∃ u : V, A 0 u ≠ 0 := by
        by_contra h; push_neg at h; exact hA0_ne (LinearMap.ext h)
      exact ⟨(A 0 u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    have ⟨uB, huB⟩ : ∃ uB : V, B j uB = 1 := by
      have ⟨u, hu⟩ : ∃ u : V, B j u ≠ 0 := by
        by_contra h; push_neg at h; exact hBj_ne (LinearMap.ext h)
      exact ⟨(B j u)⁻¹ • u, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hu]⟩
    -- Case split: is `WA ≤ WB` (i.e. `A 0` and `B j` are proportional)?
    by_cases hprop : WA ≤ WB
    · -- Case 1: `A 0` and `B j` are scalar multiples of each other (`B j = c • A 0`).
      obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le hA0_ne hprop
      have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hBj_ne hc
      obtain ⟨e', w, hwA', hwB'⟩ := ih WA hdimWA A'_WA B'_WA hLI_AWA hLI_BWA
      let boolNotEquiv : Bool ≃ Bool :=
        { toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not, right_inv := Bool.not_not }
      let flipS : Bool ≃ Bool := if 0 < c then Equiv.refl Bool else boolNotEquiv
      let eProd : Bool × (Fin (r + 1) → Bool) ≃ Bool × (Fin (r + 1) → Bool) :=
        Equiv.prodCongr flipS e'
      let e : (Fin (r + 2) → Bool) ≃ (Fin (r + 2) → Bool) :=
        (splitA.trans eProd).trans splitB.symm
      -- For each `σ`, perturb `(w (σ ∘ Fin.succ) : V)` along `(signVal (σ 0)) • uA`.
      have hvec : ∀ σ : Fin (r + 2) → Bool, ∃ v : V,
          (∀ i, 0 < signVal (σ i) * A i v) ∧ (∀ l, 0 < signVal (e σ l) * B l v) := by
        intro σ
        let τ : Fin (r + 1) → Bool := fun k => σ k.succ
        let φ : Fin (r + 1) ⊕ Fin (r + 1) → V →ₗ[ℝ] ℝ :=
          Sum.elim (fun k => A k.succ) (fun k => B (j.succAbove k))
        let sgn : Fin (r + 1) ⊕ Fin (r + 1) → ℝ :=
          Sum.elim (fun k => signVal (τ k)) (fun k => signVal (e' τ k))
        have hpos0 : ∀ idx, 0 < sgn idx * φ idx (w τ : V) := by
          intro idx
          cases idx with
          | inl k => simpa [φ, sgn, A'_WA] using hwA' τ k
          | inr k => simpa [φ, sgn, B'_WA] using hwB' τ k
        obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb φ sgn (w τ : V) (signVal (σ 0) • uA) hpos0
        refine ⟨(w τ : V) + ε • (signVal (σ 0) • uA), ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · have hw0 : A 0 (w τ : V) = 0 := (w τ).2
            rw [map_add, map_smul, map_smul, hw0, zero_add, smul_eq_mul, smul_eq_mul, huA, mul_one]
            have hsq : signVal (σ 0) * (ε * signVal (σ 0)) = ε := by
              cases σ 0 <;> simp [signVal]
            rw [hsq]; exact hε
          · intro k
            simpa [φ, sgn, τ] using hpert (Sum.inl k)
        · intro l
          by_cases hlj : l = j
          · subst hlj
            have hej : e σ l = flipS (σ 0) := by simp [e, splitA, splitB, eProd]
            rw [hej, hc, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul, map_smul,
              (w τ).2, zero_add, smul_eq_mul, smul_eq_mul, huA, mul_one]
            by_cases hcpos : 0 < c
            · have hfl : flipS (σ 0) = σ 0 := by simp [flipS, hcpos]
              rw [hfl]
              have hsq : signVal (σ 0) * (c * (ε * signVal (σ 0))) = c * ε := by
                cases σ 0 <;> simp [signVal] <;> ring
              rw [hsq]; positivity
            · have hcneg : c < 0 := lt_of_le_of_ne (not_lt.mp hcpos) hc_ne
              have hfl : flipS (σ 0) = !(σ 0) := by simp [flipS, hcpos, boolNotEquiv]
              rw [hfl]
              have hsq : signVal (!(σ 0)) * (c * (ε * signVal (σ 0))) = (-c) * ε := by
                cases σ 0 <;> simp [signVal] <;> ring
              rw [hsq]
              exact mul_pos (by linarith) hε
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
            have hel : e σ (j.succAbove k) = e' τ k := by
              simp [e, splitA, splitB, eProd, τ]
            rw [hel]
            simpa [φ, sgn] using hpert (Sum.inr k)
      choose v hvA hvB using hvec
      exact ⟨e, v, hvA, hvB⟩
    · -- Case 2: `A 0` and `B j` are NOT proportional (`¬ WA ≤ WB` and `¬ WB ≤ WA`).
      have hnot_WA_WB : ∃ dA : WA, B j (dA : V) ≠ 0 := by
        by_contra h
        push_neg at h
        apply hprop
        intro x hx
        exact LinearMap.mem_ker.mpr (h ⟨x, hx⟩)
      have hnot_WB_WA : ∃ dB : WB, A 0 (dB : V) ≠ 0 := by
        by_contra h
        push_neg at h
        have hsub : WB ≤ WA := fun x hx => LinearMap.mem_ker.mpr (h ⟨x, hx⟩)
        obtain ⟨c, hc⟩ := exists_smul_eq_of_ker_le hBj_ne hsub
        have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hA0_ne hc
        apply hprop
        intro x hx
        rw [LinearMap.mem_ker] at hx ⊢
        rw [hc, LinearMap.smul_apply, smul_eq_mul] at hx
        exact (mul_eq_zero.mp hx).resolve_left hc_ne
      obtain ⟨dA, hdA⟩ := hnot_WA_WB
      obtain ⟨dB, hdB⟩ := hnot_WB_WA
      -- Apply IH on `WA` and perturb each representative inside `WA` off `ker (B j)`.
      obtain ⟨e₁, w₁_raw, hw₁A_raw, hw₁B_raw⟩ := ih WA hdimWA A'_WA B'_WA hLI_AWA hLI_BWA
      have hw₁_off : ∀ τ : Fin (r + 1) → Bool, ∃ w : WA,
          (∀ k, 0 < signVal (τ k) * A'_WA k w) ∧
          (∀ k, 0 < signVal (e₁ τ k) * B'_WA k w) ∧
          B j (w : V) ≠ 0 := by
        intro τ
        by_cases h0 : B j (w₁_raw τ : V) ≠ 0
        · exact ⟨w₁_raw τ, hw₁A_raw τ, hw₁B_raw τ, h0⟩
        · push_neg at h0
          let φ : Fin (r + 1) ⊕ Fin (r + 1) → WA →ₗ[ℝ] ℝ := Sum.elim A'_WA B'_WA
          let sgn : Fin (r + 1) ⊕ Fin (r + 1) → ℝ :=
            Sum.elim (fun k => signVal (τ k)) (fun k => signVal (e₁ τ k))
          have hpos0 : ∀ idx, 0 < sgn idx * φ idx (w₁_raw τ) := fun idx => by
            cases idx with
            | inl k => simpa [φ, sgn] using hw₁A_raw τ k
            | inr k => simpa [φ, sgn] using hw₁B_raw τ k
          obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb φ sgn (w₁_raw τ) dA hpos0
          refine ⟨w₁_raw τ + ε • dA,
            fun k => by simpa [φ, sgn] using hpert (Sum.inl k),
            fun k => by simpa [φ, sgn] using hpert (Sum.inr k), ?_⟩
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
            smul_eq_mul, h0, zero_add]
          exact mul_ne_zero hε.ne' hdA
      choose w₁ hw₁A hw₁B hw₁_ne using hw₁_off
      let β₁ : (Fin (r + 1) → Bool) → Bool := fun τ => decide (0 < B j (w₁ τ : V))
      have hβ₁_pos : ∀ τ, 0 < signVal (β₁ τ) * B j (w₁ τ : V) := by
        intro τ
        dsimp [β₁]
        by_cases hpos : 0 < B j (w₁ τ : V)
        · simp [hpos, signVal]
        · have hneg : B j (w₁ τ : V) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hw₁_ne τ)
          simp [hpos, signVal]; linarith
      -- Apply IH on `WB` and perturb each representative inside `WB` off `ker (A 0)`.
      obtain ⟨e₂, w₂_raw, hw₂A_raw, hw₂B_raw⟩ := ih WB hdimWB A'_WB B'_WB hLI_AWB hLI_BWB
      have hw₂_off : ∀ τ : Fin (r + 1) → Bool, ∃ w : WB,
          (∀ k, 0 < signVal (τ k) * A'_WB k w) ∧
          (∀ k, 0 < signVal (e₂ τ k) * B'_WB k w) ∧
          A 0 (w : V) ≠ 0 := by
        intro τ
        by_cases h0 : A 0 (w₂_raw τ : V) ≠ 0
        · exact ⟨w₂_raw τ, hw₂A_raw τ, hw₂B_raw τ, h0⟩
        · push_neg at h0
          let φ : Fin (r + 1) ⊕ Fin (r + 1) → WB →ₗ[ℝ] ℝ := Sum.elim A'_WB B'_WB
          let sgn : Fin (r + 1) ⊕ Fin (r + 1) → ℝ :=
            Sum.elim (fun k => signVal (τ k)) (fun k => signVal (e₂ τ k))
          have hpos0 : ∀ idx, 0 < sgn idx * φ idx (w₂_raw τ) := fun idx => by
            cases idx with
            | inl k => simpa [φ, sgn] using hw₂A_raw τ k
            | inr k => simpa [φ, sgn] using hw₂B_raw τ k
          obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb φ sgn (w₂_raw τ) dB hpos0
          refine ⟨w₂_raw τ + ε • dB,
            fun k => by simpa [φ, sgn] using hpert (Sum.inl k),
            fun k => by simpa [φ, sgn] using hpert (Sum.inr k), ?_⟩
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, map_add, map_smul,
            smul_eq_mul, h0, zero_add]
          exact mul_ne_zero hε.ne' hdB
      choose w₂ hw₂A hw₂B hw₂_ne using hw₂_off
      let α₂ : (Fin (r + 1) → Bool) → Bool := fun τ => decide (0 < A 0 (w₂ τ : V))
      have hα₂_pos : ∀ τ, 0 < signVal (α₂ τ) * A 0 (w₂ τ : V) := by
        intro τ
        dsimp [α₂]
        by_cases hpos : 0 < A 0 (w₂ τ : V)
        · simp [hpos, signVal]
        · have hneg : A 0 (w₂ τ : V) < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hw₂_ne τ)
          simp [hpos, signVal]; linarith
      -- Construct the global bijection on `Bool × (Fin (r + 1) → Bool)`.
      let eProd : Bool × (Fin (r + 1) → Bool) ≃ Bool × (Fin (r + 1) → Bool) :=
        { toFun := fun p =>
            if p.1 = α₂ p.2 then (!(β₁ (e₁.symm (e₂ p.2))), e₂ p.2) else (β₁ p.2, e₁ p.2)
          invFun := fun q =>
            if q.1 = β₁ (e₁.symm q.2) then (!(α₂ (e₁.symm q.2)), e₁.symm q.2)
            else (α₂ (e₂.symm q.2), e₂.symm q.2)
          left_inv := fun ⟨s, τ⟩ => by
            by_cases hs : s = α₂ τ
            · subst hs
              simp
            · simp only [hs, ↓reduceIte, Equiv.symm_apply_apply]
              ext
              · cases s <;> cases hα : α₂ τ <;> simp_all
              · rfl
          right_inv := fun ⟨t, ρ⟩ => by
            by_cases ht : t = β₁ (e₁.symm ρ)
            · subst ht
              simp
            · simp only [ht, ↓reduceIte, Equiv.apply_symm_apply]
              ext
              · cases t <;> cases hβ : β₁ (e₁.symm ρ) <;> simp_all
              · rfl }
      let e : (Fin (r + 2) → Bool) ≃ (Fin (r + 2) → Bool) :=
        (splitA.trans eProd).trans splitB.symm
      -- Build the vector `v σ` for each `σ`: reserved (`σ 0 = α₂ τ`) uses `w₂ τ`, unreserved uses `w₁ τ`.
      have hvec : ∀ σ : Fin (r + 2) → Bool, ∃ v : V,
          (∀ i, 0 < signVal (σ i) * A i v) ∧ (∀ l, 0 < signVal (e σ l) * B l v) := by
        intro σ
        let τ : Fin (r + 1) → Bool := fun k => σ k.succ
        by_cases hres : σ 0 = α₂ τ
        · -- Reserved: perturb `w₂ τ ∈ WB` along `signVal t • uB` where `t = !(β₁ (e₁.symm (e₂ τ)))`.
          let t : Bool := !(β₁ (e₁.symm (e₂ τ)))
          have he_split : splitB (e σ) = (t, e₂ τ) := by
            simp [e, splitA, eProd, τ, hres, t]
          let φ : Unit ⊕ (Fin (r + 1) ⊕ Fin (r + 1)) → V →ₗ[ℝ] ℝ :=
            Sum.elim (fun _ => A 0)
              (Sum.elim (fun k => A k.succ) (fun k => B (j.succAbove k)))
          let sgn : Unit ⊕ (Fin (r + 1) ⊕ Fin (r + 1)) → ℝ :=
            Sum.elim (fun _ => signVal (α₂ τ))
              (Sum.elim (fun k => signVal (τ k)) (fun k => signVal (e₂ τ k)))
          have hpos0 : ∀ idx, 0 < sgn idx * φ idx (w₂ τ : V) := by
            intro idx
            cases idx with
            | inl _ => simpa [φ, sgn] using hα₂_pos τ
            | inr idx' =>
              cases idx' with
              | inl k => simpa [φ, sgn, A'_WB] using hw₂A τ k
              | inr k => simpa [φ, sgn, B'_WB] using hw₂B τ k
          obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb φ sgn (w₂ τ : V) (signVal t • uB) hpos0
          refine ⟨(w₂ τ : V) + ε • (signVal t • uB), ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · rw [hres]
              simpa [φ, sgn] using hpert (Sum.inl ())
            · intro k
              simpa [φ, sgn, τ] using hpert (Sum.inr (Sum.inl k))
          · intro l
            by_cases hlj : l = j
            · subst hlj
              have hel : e σ l = t := by
                have := congrArg Prod.fst he_split; simpa [splitB] using this
              rw [hel, map_add, map_smul, map_smul, (w₂ τ).2, zero_add, smul_eq_mul, smul_eq_mul,
                huB, mul_one]
              have hsq : signVal t * (ε * signVal t) = ε := by cases t <;> simp [signVal]
              rw [hsq]; exact hε
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
              have hel : e σ (j.succAbove k) = e₂ τ k := by
                have := congrFun (congrArg Prod.snd he_split) k; simpa [splitB] using this
              rw [hel]
              simpa [φ, sgn] using hpert (Sum.inr (Sum.inr k))
        · -- Unreserved: perturb `w₁ τ ∈ WA` along `signVal (σ 0) • uA`.
          have he_split : splitB (e σ) = (β₁ τ, e₁ τ) := by
            simp [e, splitA, eProd, τ, hres]
          let φ : Unit ⊕ (Fin (r + 1) ⊕ Fin (r + 1)) → V →ₗ[ℝ] ℝ :=
            Sum.elim (fun _ => B j)
              (Sum.elim (fun k => A k.succ) (fun k => B (j.succAbove k)))
          let sgn : Unit ⊕ (Fin (r + 1) ⊕ Fin (r + 1)) → ℝ :=
            Sum.elim (fun _ => signVal (β₁ τ))
              (Sum.elim (fun k => signVal (τ k)) (fun k => signVal (e₁ τ k)))
          have hpos0 : ∀ idx, 0 < sgn idx * φ idx (w₁ τ : V) := by
            intro idx
            cases idx with
            | inl _ => simpa [φ, sgn] using hβ₁_pos τ
            | inr idx' =>
              cases idx' with
              | inl k => simpa [φ, sgn, A'_WA] using hw₁A τ k
              | inr k => simpa [φ, sgn, B'_WA] using hw₁B τ k
          obtain ⟨ε, hε, hpert⟩ := exists_pos_perturb φ sgn (w₁ τ : V) (signVal (σ 0) • uA) hpos0
          refine ⟨(w₁ τ : V) + ε • (signVal (σ 0) • uA), ?_, ?_⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · rw [map_add, map_smul, map_smul, (w₁ τ).2, zero_add, smul_eq_mul, smul_eq_mul,
                huA, mul_one]
              have hsq : signVal (σ 0) * (ε * signVal (σ 0)) = ε := by
                cases σ 0 <;> simp [signVal]
              rw [hsq]; exact hε
            · intro k
              simpa [φ, sgn, τ] using hpert (Sum.inr (Sum.inl k))
          · intro l
            by_cases hlj : l = j
            · subst hlj
              have hel : e σ l = β₁ τ := by
                have := congrArg Prod.fst he_split; simpa [splitB] using this
              rw [hel]
              simpa [φ, sgn] using hpert (Sum.inl ())
            · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
              have hel : e σ (j.succAbove k) = e₁ τ k := by
                have := congrFun (congrArg Prod.snd he_split) k; simpa [splitB] using this
              rw [hel]
              simpa [φ, sgn] using hpert (Sum.inr (Sum.inr k))
      choose v hvA hvB using hvec
      exact ⟨e, v, hvA, hvB⟩

/-- **Lemma `lem:common-trans`:** Any two bases of linear forms on `ℝ^r` (`r ≥ 1`) have a common
open-orthant transversal of `2^r` unit vectors. -/
theorem exists_common_orthantTransversal {r : ℕ} (hr : 1 ≤ r)
    (A B : Fin r → (Euc r →ₗ[ℝ] ℝ))
    (hA : LinearIndependent ℝ A) (hB : LinearIndependent ℝ B) :
    ∃ (T : (Fin r → Bool) → Euc r) (e : (Fin r → Bool) ≃ (Fin r → Bool)),
      IsOrthantTransversal A T ∧ IsOrthantTransversal B (T ∘ e.symm) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel hr).symm⟩
  obtain ⟨e, v, hvA, hvB⟩ := exists_common_orthant_vec k (Euc (k + 1))
    (finrank_euclideanSpace_fin) A B hA hB
  have hv_ne : ∀ σ, v σ ≠ 0 := by
    intro σ h0
    have h1 := hvA σ 0
    rw [h0, map_zero, mul_zero] at h1
    exact lt_irrefl 0 h1
  let T : (Fin (k + 1) → Bool) → Euc (k + 1) := fun σ => (‖v σ‖)⁻¹ • v σ
  have hnorm : ∀ σ, ‖T σ‖ = 1 := by
    intro σ
    have hpos : 0 < ‖v σ‖ := norm_pos_iff.mpr (hv_ne σ)
    simp [T, norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  refine ⟨T, e, ?_, ?_⟩
  · intro σ
    refine ⟨hnorm σ, fun i => ?_⟩
    have hpos : 0 < (‖v σ‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hv_ne σ))
    have h1 : signVal (σ i) * A i (T σ) = (‖v σ‖)⁻¹ * (signVal (σ i) * A i (v σ)) := by
      simp [T, map_smul, smul_eq_mul]; ring
    rw [h1]
    exact mul_pos hpos (hvA σ i)
  · intro ρ
    refine ⟨hnorm (e.symm ρ), fun j => ?_⟩
    have hpos : 0 < (‖v (e.symm ρ)‖)⁻¹ := inv_pos.mpr (norm_pos_iff.mpr (hv_ne (e.symm ρ)))
    have h1 : signVal (ρ j) * B j (T (e.symm ρ)) =
        (‖v (e.symm ρ)‖)⁻¹ * (signVal (e (e.symm ρ) j) * B j (v (e.symm ρ))) := by
      simp [T, map_smul, smul_eq_mul]; ring
    change 0 < signVal (ρ j) * B j (T (e.symm ρ))
    rw [h1]
    exact mul_pos hpos (hvB (e.symm ρ) j)

end CommonTransversal

/-! ## Section 3: Proof of Theorem 10.7(a) -/

section PartA

private theorem thm_matching_part_a {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
    (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
    (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
    (K : Set (Euc (n + r))) (hK : IsConvexBody K)
    (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
    (f : vertSet (π '' K) → Fin r → (Euc r →ₗ[ℝ] ℝ))
    (hfib : ∀ p : vertSet (π '' K), HasFiberOrthantTransversalWith π K p.1 ι (f p))
    (β : ℝ) (hβ0 : 0 ≤ β) (hβlt : β < Real.pi / 2)
    (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) → HasCapRadiusBound π K z β)
    {m : ℕ} (pM qM : Fin m → Euc n) (hm : IsCompatibleMatching (π '' K) pM qM)
    {N : ℕ} (hN1 : 1 ≤ N)
    (hNcov : ∃ L : Finset (Euc r),
      L.card = N ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ Real.sin β < centeredInradius L)
    (hunm :
      (∀ x y : vertSet (π '' K),
        x.1 ∈ unmatchedVerts (π '' K) pM qM →
        y.1 ∈ unmatchedVerts (π '' K) pM qM →
        ¬ (polytopeGraph (π '' K)).Adj x y) ∨
      (∃ T : vertSet (π '' K) → (Fin r → Bool) → Euc r,
        (∀ x, x.1 ∈ unmatchedVerts (π '' K) pM qM → IsOrthantTransversal (f x) (T x)) ∧
        ∀ x y : vertSet (π '' K),
          x.1 ∈ unmatchedVerts (π '' K) pM qM →
          y.1 ∈ unmatchedVerts (π '' K) pM qM →
          (polytopeGraph (π '' K)).Adj x y →
          Real.sin β < centeredInradius (transversalSet (T x) ∪ transversalSet (T y)))) :
    illuminationNumber K + (2 ^ r + 1) * m ≤ 2 ^ r * (vertSet (π '' K)).ncard + N * m := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨L_cov, hLcov_card, hLcov_unit, hLcov_rad⟩ := hNcov
  have hLcov_ne' : L_cov.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀_mem⟩ := hLcov_ne'
  have hLcov_ne : L_cov.Nonempty := ⟨u₀, hu₀_mem⟩
  have hu₀_norm : ‖u₀‖ = 1 := hLcov_unit u₀ hu₀_mem
  -- Build `L_M i` for each matched pair `(pM i, qM i)`.
  have hLM_exists : ∀ i : Fin m, ∃ L : Finset (Euc r),
      L.card + 1 ≤ 2 ^ r + N ∧
      (∀ d ∈ L, ‖d‖ = 1) ∧
      (∀ z ∈ fiber π K (pM i), ∃ d ∈ L, RelIlluminates (fiber π K (pM i)) (ι d : Euc (n + r)) z) ∧
      (∀ z ∈ fiber π K (qM i), ∃ d ∈ L, RelIlluminates (fiber π K (qM i)) (ι d : Euc (n + r)) z) ∧
      centeredInradius L_cov ≤ centeredInradius L ∧ L.Nonempty := by
    intro i
    have hp_v : pM i ∈ vertSet (π '' K) := (hm.1 i).1
    have hq_v : qM i ∈ vertSet (π '' K) := (hm.1 i).2.1
    have hf_p : LinearIndependent ℝ (f ⟨pM i, hp_v⟩) := by
      obtain ⟨_, _, hli, _, _⟩ := hfib ⟨pM i, hp_v⟩; exact hli
    have hf_q : LinearIndependent ℝ (f ⟨qM i, hq_v⟩) := by
      obtain ⟨_, _, hli, _, _⟩ := hfib ⟨qM i, hq_v⟩; exact hli
    obtain ⟨T_i, e_i, hTp, hTq⟩ := exists_common_orthantTransversal hr1 _ _ hf_p hf_q
    let σ₀ : Fin r → Bool := fun _ => true
    have hv₀_norm : ‖T_i σ₀‖ = 1 := (hTp σ₀).1
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_unit hu₀_norm hv₀_norm
    let L_rot : Finset (Euc r) := L_cov.image U
    let L : Finset (Euc r) := transversalSet T_i ∪ L_rot
    have hshared : T_i σ₀ ∈ transversalSet T_i ∩ L_rot := by
      rw [Finset.mem_inter]
      refine ⟨Finset.mem_image_of_mem T_i (Finset.mem_univ σ₀), ?_⟩
      rw [Finset.mem_image]
      exact ⟨u₀, hu₀_mem, hU⟩
    have hinter_pos : 1 ≤ (transversalSet T_i ∩ L_rot).card :=
      Finset.card_pos.mpr ⟨T_i σ₀, hshared⟩
    have hcard_T : (transversalSet T_i).card ≤ 2 ^ r := by
      calc (transversalSet T_i).card ≤ (Finset.univ : Finset (Fin r → Bool)).card :=
            Finset.card_image_le
        _ = 2 ^ r := by simp [Fintype.card_pi]
    have hcard_rot : L_rot.card ≤ N := by
      calc L_rot.card ≤ L_cov.card := Finset.card_image_le
        _ = N := hLcov_card
    have hcard_L : L.card + 1 ≤ 2 ^ r + N := by
      have h1 := Finset.card_union_add_card_inter (transversalSet T_i) L_rot
      change (transversalSet T_i ∪ L_rot).card + 1 ≤ 2 ^ r + N
      omega
    have hL_unit : ∀ d ∈ L, ‖d‖ = 1 := by
      intro d hd
      rcases Finset.mem_union.mp hd with hdT | hdR
      · obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hdT
        exact (hTp σ).1
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hdR
        rw [U.norm_map]; exact hLcov_unit u hu
    have hT_eq : transversalSet (T_i ∘ e_i.symm) = transversalSet T_i := by
      ext x
      simp only [transversalSet, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      constructor
      · rintro ⟨ρ, rfl⟩; exact ⟨e_i.symm ρ, rfl⟩
      · rintro ⟨σ, rfl⟩; exact ⟨e_i σ, by simp⟩
    have hrel_p : ∀ z ∈ fiber π K (pM i),
        ∃ d ∈ L, RelIlluminates (fiber π K (pM i)) (ι d : Euc (n + r)) z := by
      intro z hz
      obtain ⟨d, hd, hill⟩ := relIlluminates_fiber_of_orthantTransversal π ι (hfib ⟨pM i, hp_v⟩) hTp z hz
      exact ⟨d, Finset.mem_union_left _ hd, hill⟩
    have hrel_q : ∀ z ∈ fiber π K (qM i),
        ∃ d ∈ L, RelIlluminates (fiber π K (qM i)) (ι d : Euc (n + r)) z := by
      intro z hz
      obtain ⟨d, hd, hill⟩ := relIlluminates_fiber_of_orthantTransversal π ι (hfib ⟨qM i, hq_v⟩) hTq z hz
      rw [hT_eq] at hd
      exact ⟨d, Finset.mem_union_left _ hd, hill⟩
    have hrad : centeredInradius L_cov ≤ centeredInradius L := by
      rw [← centeredInradius_image_linearIsometryEquiv U L_cov]
      exact centeredInradius_mono hr1 (hLcov_ne.image U) Finset.subset_union_right
    exact ⟨L, hcard_L, hL_unit, hrel_p, hrel_q, hrad, (hLcov_ne.image U).mono Finset.subset_union_right⟩
  choose L_M hLM_card hLM_unit hLM_relp hLM_relq hLM_rad hLM_ne using hLM_exists
  -- Build `T_u` and `L_u` for unmatched vertices.
  have hTu_exists : ∃ T_u : vertSet (π '' K) → (Fin r → Bool) → Euc r,
      (∀ x, x.1 ∈ unmatchedVerts (π '' K) pM qM → IsOrthantTransversal (f x) (T_u x)) ∧
      (∀ x y : vertSet (π '' K),
        x.1 ∈ unmatchedVerts (π '' K) pM qM →
        y.1 ∈ unmatchedVerts (π '' K) pM qM →
        (polytopeGraph (π '' K)).Adj x y →
        Real.sin β < centeredInradius (transversalSet (T_u x) ∪ transversalSet (T_u y))) := by
    rcases hunm with hind | ⟨T, hT_orth, hT_adj⟩
    · have hex : ∀ x : vertSet (π '' K), ∃ T : (Fin r → Bool) → Euc r,
          IsOrthantTransversal (f x) T := by
        intro x
        obtain ⟨_, _, hli, _, _⟩ := hfib x
        exact exists_orthantTransversal' hr1 hli
      choose T hT using hex
      exact ⟨T, fun x _ => hT x, fun x y hx hy hadj => absurd hadj (hind x y hx hy)⟩
    · exact ⟨T, hT_orth, hT_adj⟩
  obtain ⟨T_u, hTu_orth, hTu_adj⟩ := hTu_exists
  let L_u : Euc n → Finset (Euc r) := fun p =>
    if hp : p ∈ vertSet (π '' K) then transversalSet (T_u ⟨p, hp⟩) else ∅
  let W_u : Euc n → Finset (Euc (n + r)) := fun _ => ∅
  -- Choose uniform margin `γ > sin β` across `L_cov` and all adjacent unmatched pairs.
  have hV_fin : (vertSet (π '' K)).Finite := hB_poly.extremePoints_finite
  let V_fin : Finset (Euc n) := hV_fin.toFinset
  let adjPairs : Finset (Euc n × Euc n) :=
    (V_fin ×ˢ V_fin).filter fun pq =>
      ∃ (hp : pq.1 ∈ vertSet (π '' K)) (hq : pq.2 ∈ vertSet (π '' K)),
        pq.1 ∈ unmatchedVerts (π '' K) pM qM ∧
        pq.2 ∈ unmatchedVerts (π '' K) pM qM ∧
        (polytopeGraph (π '' K)).Adj ⟨pq.1, hp⟩ ⟨pq.2, hq⟩
  let radSet : Finset ℝ :=
    insert (centeredInradius L_cov)
      (adjPairs.image fun pq => centeredInradius (L_u pq.1 ∪ L_u pq.2))
  have hradSet_ne : radSet.Nonempty := Finset.insert_nonempty _ _
  let γ : ℝ := radSet.inf' hradSet_ne id
  have hγ_gt : Real.sin β < γ := by
    rw [Finset.lt_inf'_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hLcov_rad
    · obtain ⟨pq, hpq, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨_, hp, hq, hpu, hqu, hadj⟩ := Finset.mem_filter.mp hpq
      simp only [L_u, hp, hq, ↓reduceDIte]
      exact hTu_adj ⟨pq.1, hp⟩ ⟨pq.2, hq⟩ hpu hqu hadj
  have hγ_le_cov : γ ≤ centeredInradius L_cov :=
    Finset.inf'_le (f := id) (Finset.mem_insert_self _ _)
  have hγ_le_one : γ ≤ 1 := by
    have hcov_le : centeredInradius L_cov ≤ 1 := by
      let e₀ : Euc r := WithLp.toLp 2 (Pi.single ⟨0, hr1⟩ (1 : ℝ))
      have he₀ : ‖e₀‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ i : Fin r, ‖e₀ i‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single ⟨0, hr1⟩]
          · simp [e₀]
          · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
          · intro hab; exact absurd (Finset.mem_univ _) hab
        rw [hsum, Real.sqrt_one]
      have h1 := centeredInradius_le_supportFunc (L := L_cov) he₀
      simp only [supportFunc, hLcov_ne, ↓reduceDIte] at h1
      have h2 : L_cov.sup' hLcov_ne (fun u => inner ℝ e₀ u) ≤ 1 := by
        rw [Finset.sup'_le_iff]
        intro u hu
        have := real_inner_le_norm e₀ u
        rw [he₀, hLcov_unit u hu, mul_one] at this
        exact this
      linarith
    linarith
  let c : ℝ := Real.cos (Real.arccos γ + β)
  have hc_pos : 0 < c := by
    let e₀ : Euc r := WithLp.toLp 2 (Pi.single ⟨0, hr1⟩ (1 : ℝ))
    have he₀ : ‖e₀‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin r, ‖e₀ i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hr1⟩]
        · simp [e₀]
        · intro i _ hi; simp [e₀, Pi.single_eq_of_ne hi]
        · intro hab; exact absurd (Finset.mem_univ _) hab
      rw [hsum, Real.sqrt_one]
    have hsm := spherical_cap_margin_inner (u := e₀) (c := e₀) (d := -e₀) he₀ he₀
      (by rw [norm_neg, he₀]) hβ0 hβlt hγ_gt hγ_le_one
      (by rw [real_inner_self_eq_norm_sq, he₀, one_pow]; exact Real.cos_le_one β)
      (by rw [real_inner_self_eq_norm_sq, norm_neg, he₀, one_pow]; exact hγ_le_one)
    exact hsm.2
  -- Wait: even cleaner, get `0 < c` from `spherical_cap_margin_inner` directly!
  -- Apply `inward_tilt_global_matching`!
  have hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p :=
    fun p hp => hasFullFiber_of_hasFiberOrthantTransversalWith (hfib ⟨p, hp⟩)
  have hLu_unit : ∀ p ∈ unmatchedVerts (π '' K) pM qM, ∀ d ∈ L_u p, ‖d‖ = 1 := by
    intro p hp d hd
    have hpv : p ∈ vertSet (π '' K) := hp.1
    simp only [L_u, hpv, ↓reduceDIte] at hd
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd
    exact (hTu_orth ⟨p, hpv⟩ hp σ).1
  have hLu_rel : ∀ p ∈ unmatchedVerts (π '' K) pM qM, ∀ z ∈ fiber π K p,
      (∃ w ∈ W_u p, Illuminates K w z) ∨
      (∃ d ∈ L_u p, RelIlluminates (fiber π K p) (ι d : Euc (n + r)) z) := by
    intro p hp z hz
    right
    have hpv : p ∈ vertSet (π '' K) := hp.1
    simp only [L_u, hpv, ↓reduceDIte]
    exact relIlluminates_fiber_of_orthantTransversal π ι (hfib ⟨p, hpv⟩) (hTu_orth ⟨p, hpv⟩ hp) z hz
  have hmargin : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
      ∀ p q : vertSet (π '' K), (polytopeGraph (π '' K)).Adj p q →
        p.1 ∈ minExposedFace (π '' K) (π z) → q.1 ∈ minExposedFace (π '' K) (π z) →
        ∃ v ∈ ({p.1, q.1} : Set (Euc n)),
          (∃ i : Fin m, (v = pM i ∨ v = qM i) ∧
            ∃ d ∈ L_M i, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) ∨
          (v ∈ unmatchedVerts (π '' K) pM qM ∧
            ∃ d ∈ L_u v, ∀ u ∈ restrictedNormals π K z, inner ℝ u (ι d) ≤ -c) := by
    intro z hz_ext hz_nv p q hadj _ _
    have hcap_z := hcap z hz_ext hz_nv
    by_cases hp_unm : p.1 ∈ unmatchedVerts (π '' K) pM qM
    · by_cases hq_unm : q.1 ∈ unmatchedVerts (π '' K) pM qM
      · -- Both `p` and `q` are unmatched!
        have hpq_mem : (p.1, q.1) ∈ adjPairs := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_product.mpr ⟨hV_fin.mem_toFinset.mpr p.2, hV_fin.mem_toFinset.mpr q.2⟩,
            p.2, q.2, hp_unm, hq_unm, hadj⟩
        have hγ_le_pq : γ ≤ centeredInradius (L_u p.1 ∪ L_u q.1) :=
          Finset.inf'_le (f := id)
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpq_mem))
        have hLpq_ne : (L_u p.1 ∪ L_u q.1).Nonempty := by
          refine Finset.Nonempty.inl ?_
          simp only [L_u, p.2, ↓reduceDIte]
          exact ⟨T_u p (fun _ => true), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have hLpq_unit : ∀ d ∈ L_u p.1 ∪ L_u q.1, ‖d‖ = 1 := by
          intro d hd
          rcases Finset.mem_union.mp hd with hd1 | hd2
          · exact hLu_unit p.1 hp_unm d hd1
          · exact hLu_unit q.1 hq_unm d hd2
        obtain ⟨d, hd_mem, hd_neg⟩ :=
          cap_margin_test π ι hβ0 hβlt hcap_z hLpq_ne hLpq_unit hγ_gt hγ_le_pq
        rcases Finset.mem_union.mp hd_mem with hdp | hdq
        · exact ⟨p.1, Or.inl rfl, Or.inr ⟨hp_unm, d, hdp, hd_neg⟩⟩
        · exact ⟨q.1, Or.inr rfl, Or.inr ⟨hq_unm, d, hdq, hd_neg⟩⟩
      · -- `q` is matched!
        have hq_m : q.1 ∈ Set.range pM ∪ Set.range qM := by
          by_contra h
          exact hq_unm ⟨q.2, h⟩
        rcases hq_m with ⟨i, hi⟩ | ⟨i, hi⟩
        · obtain ⟨d, hd_mem, hd_neg⟩ :=
            cap_margin_test π ι hβ0 hβlt hcap_z (hLM_ne i) (hLM_unit i) hγ_gt
              (hγ_le_cov.trans (hLM_rad i))
          exact ⟨q.1, Or.inr rfl, Or.inl ⟨i, Or.inl hi.symm, d, hd_mem, hd_neg⟩⟩
        · obtain ⟨d, hd_mem, hd_neg⟩ :=
            cap_margin_test π ι hβ0 hβlt hcap_z (hLM_ne i) (hLM_unit i) hγ_gt
              (hγ_le_cov.trans (hLM_rad i))
          exact ⟨q.1, Or.inr rfl, Or.inl ⟨i, Or.inr hi.symm, d, hd_mem, hd_neg⟩⟩
    · -- `p` is matched!
      have hp_m : p.1 ∈ Set.range pM ∪ Set.range qM := by
        by_contra h
        exact hp_unm ⟨p.2, h⟩
      rcases hp_m with ⟨i, hi⟩ | ⟨i, hi⟩
      · obtain ⟨d, hd_mem, hd_neg⟩ :=
          cap_margin_test π ι hβ0 hβlt hcap_z (hLM_ne i) (hLM_unit i) hγ_gt
            (hγ_le_cov.trans (hLM_rad i))
        exact ⟨p.1, Or.inl rfl, Or.inl ⟨i, Or.inl hi.symm, d, hd_mem, hd_neg⟩⟩
      · obtain ⟨d, hd_mem, hd_neg⟩ :=
          cap_margin_test π ι hβ0 hβlt hcap_z (hLM_ne i) (hLM_unit i) hγ_gt
            (hγ_le_cov.trans (hLM_rad i))
        exact ⟨p.1, Or.inl rfl, Or.inl ⟨i, Or.inr hi.symm, d, hd_mem, hd_neg⟩⟩
  have hbound := inward_tilt_global_matching hn hr1 π hπ ι hK hB_body hB_poly hfull
    pM qM hm L_M hLM_unit (fun i => ⟨hLM_relp i, hLM_relq i⟩) L_u W_u hLu_unit hLu_rel hc_pos hmargin
  -- Arithmetic: count matched and unmatched vertices.
  let S_unm : Finset (Euc n) :=
    (hB_poly.extremePoints_finite.subset
      (Set.sdiff_subset : unmatchedVerts (π '' K) pM qM ⊆ vertSet (π '' K))).toFinset
  have hLu_card : ∀ p ∈ S_unm, (L_u p).card + (W_u p).card ≤ 2 ^ r := by
    intro p hp
    have hp_unm : p ∈ unmatchedVerts (π '' K) pM qM :=
      (hB_poly.extremePoints_finite.subset Set.sdiff_subset).mem_toFinset.mp hp
    simp only [L_u, W_u, hp_unm.1, ↓reduceDIte, Finset.card_empty, add_zero]
    calc (transversalSet (T_u ⟨p, hp_unm.1⟩)).card
        ≤ (Finset.univ : Finset (Fin r → Bool)).card := Finset.card_image_le
      _ = 2 ^ r := by simp [Fintype.card_pi]
  have hsum_unm : ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card) ≤ S_unm.card * 2 ^ r := by
    calc ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)
        ≤ ∑ _p ∈ S_unm, 2 ^ r := Finset.sum_le_sum hLu_card
      _ = S_unm.card * 2 ^ r := by simp
  have hsum_M : (∑ i : Fin m, (L_M i).card) + m ≤ (2 ^ r + N) * m := by
    have h1 : (∑ i : Fin m, (L_M i).card) + m = ∑ i : Fin m, ((L_M i).card + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [h1]
    calc ∑ i : Fin m, ((L_M i).card + 1)
        ≤ ∑ _i : Fin m, (2 ^ r + N) := Finset.sum_le_sum fun i _ => hLM_card i
      _ = (2 ^ r + N) * m := by simp [mul_comm]
  -- Show `S_unm.card + 2 * m = (vertSet (π '' K)).ncard`.
  let M_set : Finset (Euc n) := Finset.univ.image (Sum.elim pM qM)
  have hM_card : M_set.card = 2 * m := by
    rw [Finset.card_image_of_injective _ hm.2]
    simp [two_mul]
  have hM_sub : M_set ⊆ V_fin := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hV_fin.mem_toFinset]
    cases s with
    | inl i => exact (hm.1 i).1
    | inr i => exact (hm.1 i).2.1
  have hSunm_eq : S_unm = V_fin \ M_set := by
    ext x
    simp only [S_unm, V_fin, M_set, Set.Finite.mem_toFinset, Finset.mem_sdiff, Finset.mem_image,
      Finset.mem_univ, true_and, unmatchedVerts, Set.mem_diff, Set.mem_union, Set.mem_range]
    constructor
    · rintro ⟨hxV, hnot⟩
      refine ⟨hxV, ?_⟩
      rintro ⟨s, rfl⟩
      cases s with
      | inl i => exact hnot (Or.inl ⟨i, rfl⟩)
      | inr i => exact hnot (Or.inr ⟨i, rfl⟩)
    · rintro ⟨hxV, hnot⟩
      refine ⟨hxV, ?_⟩
      rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact hnot ⟨Sum.inl i, rfl⟩
      · exact hnot ⟨Sum.inr i, rfl⟩
  have hvert_card : S_unm.card + 2 * m = (vertSet (π '' K)).ncard := by
    rw [hSunm_eq, ← hM_card, Finset.card_sdiff_add_card_eq_card hM_sub]
    rw [Set.ncard_eq_toFinset_card _ hV_fin]
  have hcalc : illuminationNumber K + (2 ^ r + 1) * m ≤
      2 ^ r * (S_unm.card + 2 * m) + N * m := by
    calc illuminationNumber K + (2 ^ r + 1) * m
        ≤ ((∑ i : Fin m, (L_M i).card) + ∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)) +
            (2 ^ r + 1) * m := Nat.add_le_add_right hbound _
      _ = ((∑ i : Fin m, (L_M i).card) + m) +
            (∑ p ∈ S_unm, ((L_u p).card + (W_u p).card)) + 2 ^ r * m := by ring
      _ ≤ (2 ^ r + N) * m + S_unm.card * 2 ^ r + 2 ^ r * m := by
            gcongr
      _ = 2 ^ r * (S_unm.card + 2 * m) + N * m := by ring
  rwa [hvert_card] at hcalc

end PartA

/-! ## Section 4: Proof of Theorem 10.7(b) (Spherical Cap Covering Number Asymptotics) -/

section PartB

/-- Bernoulli's inequality for `1 - a`: if `0 ≤ a` and `a ≤ 1`, then `1 - n * a ≤ (1 - a) ^ n`. -/
private lemma one_sub_mul_le_one_sub_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    have h1 : 0 ≤ 1 - a := by linarith
    have h2 : (1 - (k : ℝ) * a) * (1 - a) ≤ (1 - a) ^ k * (1 - a) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg a)]

/-- Volume-preserving coordinate split `Euc (k + 1) ≃ᵐ ℝ × Euc k` sending `x` to `(x 0, tail x)`. -/
private noncomputable def splitEuc (k : ℕ) : Euc (k + 1) ≃ᵐ ℝ × Euc k :=
  (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm.trans <|
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))).trans <|
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin k → ℝ))

private lemma splitEuc_fst (k : ℕ) (x : Euc (k + 1)) : (splitEuc k x).1 = x 0 := rfl

private lemma splitEuc_snd (k : ℕ) (x : Euc (k + 1)) (i : Fin k) :
    (splitEuc k x).2 i = x i.succ := rfl

private lemma norm_sq_splitEuc (k : ℕ) (x : Euc (k + 1)) :
    ‖x‖ ^ 2 = (splitEuc k x).1 ^ 2 + ‖(splitEuc k x).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitEuc_fst, splitEuc_snd]

private lemma measurePreserving_splitEuc (k : ℕ) :
    MeasurePreserving (splitEuc k) volume volume := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1))).trans ?_
  exact (MeasurePreserving.id volume).prod
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm

private lemma volume_preimage_splitEuc_prod (k : ℕ) (a b ρ : ℝ) (hab : a ≤ b) (hρ : 0 ≤ ρ) :
    volume ((splitEuc k) ⁻¹' (Set.Icc a b ×ˢ Metric.closedBall (0 : Euc k) ρ)) =
      ENNReal.ofReal (b - a) * ENNReal.ofReal (ρ ^ k) * volume (Metric.closedBall (0 : Euc k) 1) := by
  rw [(measurePreserving_splitEuc k).measure_preimage
    ((measurableSet_Icc.prod measurableSet_closedBall).nullMeasurableSet)]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  rw [Measure.addHaar_closedBall' volume (0 : Euc k) hρ, finrank_euclideanSpace_fin]
  rw [mul_assoc]

/-- The spherical-cap cone inside the unit ball `B_2^r`: `{x ∈ closedBall 0 1 | s * ‖x‖ < ⟪x, u⟫}`. -/
private def unitBallCone (r : ℕ) (u : Euc r) (s : ℝ) : Set (Euc r) :=
  {x ∈ Metric.closedBall (0 : Euc r) 1 | s * ‖x‖ < inner ℝ x u}

private lemma measurableSet_unitBallCone (r : ℕ) (u : Euc r) (s : ℝ) :
    MeasurableSet (unitBallCone r u s) := by
  have hc1 : Continuous fun x : Euc r => s * ‖x‖ := continuous_const.mul continuous_norm
  have hc2 : Continuous fun x : Euc r => inner ℝ x u := continuous_id.inner continuous_const
  exact (measurableSet_closedBall (x := (0 : Euc r)) (ε := 1)).inter (isOpen_lt hc1 hc2).measurableSet

private lemma volume_unitBallCone_eq {r : ℕ} {u v : Euc r} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (s : ℝ) :
    volume (unitBallCone r u s) = volume (unitBallCone r v s) := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_map_unit hu hv
  have hpre : U ⁻¹' unitBallCone r v s = unitBallCone r u s := by
    ext x
    simp only [Set.mem_preimage, unitBallCone, Set.mem_setOf_eq, Metric.mem_closedBall,
      dist_zero_right, U.norm_map, ← hU, U.inner_map_map]
  rw [← hpre]
  exact U.measurePreserving.measure_preimage (measurableSet_unitBallCone r v s).nullMeasurableSet

/-- First standard basis vector `e₀` in `Euc (k + 1)`. -/
private def e0 (k : ℕ) : Euc (k + 1) :=
  WithLp.toLp 2 (Pi.single (0 : Fin (k + 1)) (1 : ℝ))

private lemma norm_e0 (k : ℕ) : ‖e0 k‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin (k + 1), ‖e0 k i‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [e0]
    · intro i _ hi; simp [e0, hi]
    · intro hab; exact absurd (Finset.mem_univ _) hab
  rw [hsum, Real.sqrt_one]

private lemma inner_e0 (k : ℕ) (x : Euc (k + 1)) : inner ℝ x (e0 k) = x 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, e0]
  rw [Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hab; exact absurd (Finset.mem_univ _) hab

private lemma ennreal_le_of_mul_le_mul_right {a b c : ENNReal} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : a * c ≤ b * c) : a ≤ b := by
  calc a = a * c / c := (ENNReal.mul_div_cancel_right hc0 hctop).symm
    _ ≤ b * c / c := ENNReal.div_le_div_right h c
    _ = b := ENNReal.mul_div_cancel_right hc0 hctop

private lemma volume_closedBall_unit_pos (d : ℕ) :
    0 < volume (Metric.closedBall (0 : Euc d) 1) :=
  Metric.measure_closedBall_pos volume 0 one_pos

private lemma volume_closedBall_unit_ne_top (d : ℕ) :
    volume (Metric.closedBall (0 : Euc d) 1) ≠ ⊤ :=
  (isCompact_closedBall (0 : Euc d) 1).measure_lt_top.ne

/-- Lower bound on any cap cover of `S^{k}` with `sin β < centeredInradius L`. -/
private lemma capCovering_lower_bound {β : ℝ} (hβ0 : 0 < β) (hβlt : β < Real.pi / 2)
    (k : ℕ) (hk : 1 ≤ k) {L : Finset (Euc (k + 1))}
    (hLunit : ∀ u ∈ L, ‖u‖ = 1) (hLrad : Real.sin β < centeredInradius L) :
    Real.cos β / Real.sqrt (k + 1 : ℝ) ≤ (L.card : ℝ) * (Real.cos β) ^ (k + 1) := by
  let t : ℝ := Real.sin β
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβlt⟩
  have hLne : L.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    subst h
    have h0 : centeredInradius (∅ : Finset (Euc (k + 1))) = 0 := by
      unfold centeredInradius
      have hset : {x : ℝ | ∃ y : Euc (k + 1), ‖y‖ = 1 ∧ x = supportFunc ∅ y} = {0} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, supportFunc, Finset.not_nonempty_empty,
          ↓reduceDIte]
        exact ⟨fun ⟨_, _, hx⟩ => hx, fun hx => ⟨e0 k, norm_e0 k, hx⟩⟩
      rw [hset, csInf_singleton]
    linarith
  -- Step 1: `closedBall 0 1 \ {0} ⊆ ⋃ u ∈ L, unitBallCone (k + 1) u t`.
  have hcov : Metric.closedBall (0 : Euc (k + 1)) 1 \ {(0 : Euc (k + 1))} ⊆
      ⋃ u ∈ L, unitBallCone (k + 1) u t := by
    intro x ⟨hxB, hx0⟩
    have hx_ne : x ≠ 0 := by simpa using hx0
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    let y : Euc (k + 1) := (‖x‖)⁻¹ • x
    have hy_norm : ‖y‖ = 1 := by
      simp [y, norm_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
    obtain ⟨u, huL, hu_ge⟩ := exists_mem_ge_centeredInradius hLne hy_norm
    refine Set.mem_biUnion huL ⟨hxB, ?_⟩
    have hlt : t < inner ℝ y u := lt_of_lt_of_le hLrad hu_ge
    have h1 : inner ℝ y u = (‖x‖)⁻¹ * inner ℝ x u := by
      simp [y, inner_smul_left]
    rw [h1] at hlt
    have h2 := mul_lt_mul_of_pos_left hlt hx_pos
    rw [← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul] at h2
    linarith
  -- Step 2: `volume (closedBall 0 1) ≤ L.card * volume (unitBallCone (k + 1) (e0 k) t)`.
  have hvol_le : volume (Metric.closedBall (0 : Euc (k + 1)) 1) ≤
      (L.card : ENNReal) * volume (unitBallCone (k + 1) (e0 k) t) := by
    have hzero : volume ({(0 : Euc (k + 1))} : Set (Euc (k + 1))) = 0 := measure_singleton 0
    calc volume (Metric.closedBall (0 : Euc (k + 1)) 1)
        = volume (Metric.closedBall (0 : Euc (k + 1)) 1 \ {(0 : Euc (k + 1))}) := by
            rw [measure_diff_null hzero]
      _ ≤ volume (⋃ u ∈ L, unitBallCone (k + 1) u t) := measure_mono hcov
      _ ≤ ∑ u ∈ L, volume (unitBallCone (k + 1) u t) := measure_biUnion_finset_le L _
      _ = ∑ _u ∈ L, volume (unitBallCone (k + 1) (e0 k) t) :=
            Finset.sum_congr rfl fun u hu => volume_unitBallCone_eq (hLunit u hu) (norm_e0 k) t
      _ = (L.card : ENNReal) * volume (unitBallCone (k + 1) (e0 k) t) := by simp
  -- Step 3: `unitBallCone (k + 1) (e0 k) t ⊆ (splitEuc k) ⁻¹' ([0, 1] × closedBall 0 (cos β))`.
  have hcone_sub : unitBallCone (k + 1) (e0 k) t ⊆
      (splitEuc k) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc k) (Real.cos β)) := by
    intro x ⟨hxB, hxcone⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxB
    rw [inner_e0] at hxcone
    have hnorm_sq : x 0 ^ 2 + ‖(splitEuc k x).2‖ ^ 2 ≤ 1 := by
      have h1 := norm_sq_splitEuc k x
      rw [splitEuc_fst] at h1
      nlinarith [norm_nonneg x]
    have hx0_pos : 0 ≤ x 0 := by nlinarith [norm_nonneg x]
    have hx0_le1 : x 0 ≤ 1 := by nlinarith [sq_nonneg ‖(splitEuc k x).2‖]
    have htail_sq : ‖(splitEuc k x).2‖ ^ 2 ≤ (Real.cos β) ^ 2 := by
      have hsq_cone : t ^ 2 * ‖x‖ ^ 2 ≤ (x 0) ^ 2 := by
        have h1 : t * ‖x‖ ≤ x 0 := hxcone.le
        have h2 : 0 ≤ t * ‖x‖ := mul_nonneg ht_pos.le (norm_nonneg x)
        nlinarith
      have h1 := norm_sq_splitEuc k x
      rw [splitEuc_fst] at h1
      have htrig : t ^ 2 + (Real.cos β) ^ 2 = 1 := Real.sin_sq_add_cos_sq β
      have hnorm_le : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
      nlinarith
    refine ⟨⟨hx0_pos, hx0_le1⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (splitEuc k x).2]
  -- Step 4: slab `[-a, a] × closedBall 0 ρ ⊆ closedBall 0 1` with `a = 1 / √(2(k+1))`, `ρ = √(1 - 1/(2(k+1)))`.
  let rR : ℝ := (k + 1 : ℝ)
  have hrR_ge2 : 2 ≤ rR := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [rR]; linarith
  let a : ℝ := 1 / Real.sqrt (2 * rR)
  let ρ : ℝ := Real.sqrt (1 - 1 / (2 * rR))
  have ha_pos : 0 < a := by positivity
  have h1sub_pos : 0 < 1 - 1 / (2 * rR) := by
    have : 1 / (2 * rR) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hρ_nonneg : 0 ≤ ρ := Real.sqrt_nonneg _
  have hslab_sub : (splitEuc k) ⁻¹' (Set.Icc (-a) a ×ˢ Metric.closedBall (0 : Euc k) ρ) ⊆
      Metric.closedBall (0 : Euc (k + 1)) 1 := by
    intro x ⟨hx0, hxtail⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxtail ⊢
    have hx0_sq : (splitEuc k x).1 ^ 2 ≤ 1 / (2 * rR) := by
      have ha_sq : a ^ 2 = 1 / (2 * rR) := by
        dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
      nlinarith [hx0.1, hx0.2]
    have htail_sq : ‖(splitEuc k x).2‖ ^ 2 ≤ 1 - 1 / (2 * rR) := by
      have hρ_sq : ρ ^ 2 = 1 - 1 / (2 * rR) := Real.sq_sqrt h1sub_pos.le
      nlinarith [norm_nonneg (splitEuc k x).2]
    have hsum := norm_sq_splitEuc k x
    nlinarith [norm_nonneg x]
  -- Compare volumes and cancel `volume (closedBall (0 : Euc k) 1)`.
  have hvol_slab : ENNReal.ofReal (2 * a) * ENNReal.ofReal (ρ ^ k) *
      volume (Metric.closedBall (0 : Euc k) 1) ≤
      volume (Metric.closedBall (0 : Euc (k + 1)) 1) := by
    have h1 := measure_mono (μ := (volume : Measure (Euc (k + 1)))) hslab_sub
    rw [volume_preimage_splitEuc_prod k (-a) a ρ (by linarith) hρ_nonneg] at h1
    have hsub : a - -a = 2 * a := by ring
    rwa [hsub] at h1
  have hvol_cone : volume (unitBallCone (k + 1) (e0 k) t) ≤
      ENNReal.ofReal ((Real.cos β) ^ k) * volume (Metric.closedBall (0 : Euc k) 1) := by
    have h1 := measure_mono (μ := (volume : Measure (Euc (k + 1)))) hcone_sub
    rw [volume_preimage_splitEuc_prod k 0 1 (Real.cos β) (by norm_num) hcos_pos.le] at h1
    simpa using h1
  have hcomb : ENNReal.ofReal (2 * a) * ENNReal.ofReal (ρ ^ k) *
      volume (Metric.closedBall (0 : Euc k) 1) ≤
      (L.card : ENNReal) * ENNReal.ofReal ((Real.cos β) ^ k) *
      volume (Metric.closedBall (0 : Euc k) 1) := by
    calc ENNReal.ofReal (2 * a) * ENNReal.ofReal (ρ ^ k) * volume (Metric.closedBall (0 : Euc k) 1)
        ≤ volume (Metric.closedBall (0 : Euc (k + 1)) 1) := hvol_slab
      _ ≤ (L.card : ENNReal) * volume (unitBallCone (k + 1) (e0 k) t) := hvol_le
      _ ≤ (L.card : ENNReal) * (ENNReal.ofReal ((Real.cos β) ^ k) *
            volume (Metric.closedBall (0 : Euc k) 1)) := by gcongr
      _ = (L.card : ENNReal) * ENNReal.ofReal ((Real.cos β) ^ k) *
            volume (Metric.closedBall (0 : Euc k) 1) := by ring
  have hcancel : ENNReal.ofReal (2 * a) * ENNReal.ofReal (ρ ^ k) ≤
      (L.card : ENNReal) * ENNReal.ofReal ((Real.cos β) ^ k) :=
    ennreal_le_of_mul_le_mul_right (volume_closedBall_unit_pos k).ne'
      (volume_closedBall_unit_ne_top k) hcomb
  have hreal : (2 * a) * (ρ ^ k) ≤ (L.card : ℝ) * (Real.cos β) ^ k := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
  -- Lower bound `ρ ^ k ≥ 1 / √2` via Bernoulli's inequality!
  have hρ_pow : 1 / Real.sqrt 2 ≤ ρ ^ k := by
    have hsq : (1 / Real.sqrt 2) ^ 2 ≤ (ρ ^ k) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num), ← pow_mul, mul_comm k 2, pow_mul,
        Real.sq_sqrt h1sub_pos.le]
      have hbern := one_sub_mul_le_one_sub_pow (a := 1 / (2 * rR)) (by positivity)
        (by
          rw [div_le_one (by positivity)]; linarith) k
      have hk_le : (k : ℝ) * (1 / (2 * rR)) ≤ 1 / 2 := by
        dsimp [rR]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
    nlinarith [pow_nonneg hρ_nonneg k, show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
  have h2a_prod : 1 / Real.sqrt rR ≤ (2 * a) * (ρ ^ k) := by
    have hsqrt_mul : Real.sqrt (2 * rR) = Real.sqrt 2 * Real.sqrt rR :=
      Real.sqrt_mul (by norm_num) rR
    have h1 : (2 * a) * (1 / Real.sqrt 2) = 1 / Real.sqrt rR := by
      dsimp [a]
      rw [hsqrt_mul]
      have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hrne : Real.sqrt rR ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [h2ne, hrne]
      linarith
    calc 1 / Real.sqrt rR = (2 * a) * (1 / Real.sqrt 2) := h1.symm
      _ ≤ (2 * a) * (ρ ^ k) := mul_le_mul_of_nonneg_left hρ_pow (by positivity)
  have hfinal : 1 / Real.sqrt rR ≤ (L.card : ℝ) * (Real.cos β) ^ k := h2a_prod.trans hreal
  have hmul := mul_le_mul_of_nonneg_right hfinal hcos_pos.le
  calc Real.cos β / Real.sqrt (k + 1 : ℝ)
      = (1 / Real.sqrt rR) * Real.cos β := by dsimp [rR]; ring
    _ ≤ ((L.card : ℝ) * (Real.cos β) ^ k) * Real.cos β := hmul
    _ = (L.card : ℝ) * (Real.cos β) ^ (k + 1) := by rw [pow_succ]; ring

/-- Existence of a `δ`-net on `S^{r-1}` of size at most `(1 + 2 / δ) ^ r`. -/
private lemma exists_sphere_net {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : Finset (Euc r),
      (∀ x ∈ M, ‖x‖ = 1) ∧
      (M.card : ℝ) ≤ (1 + 2 / δ) ^ r ∧
      ∀ y : Euc r, ‖y‖ = 1 → ∃ x ∈ M, ‖y - x‖ < δ := by
  haveI : Nontrivial (Euc r) := by
    refine ⟨⟨0, WithLp.toLp 2 (Pi.single ⟨0, hr⟩ (1 : ℝ)), fun h => ?_⟩⟩
    have h0 := congrArg (fun v : Euc r => v ⟨0, hr⟩) h; simp at h0
  let isSep (F : Finset (Euc r)) : Prop :=
    (∀ x ∈ F, ‖x‖ = 1) ∧ ∀ x ∈ F, ∀ y ∈ F, x ≠ y → δ ≤ ‖x - y‖
  have hcard_bound : ∀ F : Finset (Euc r), isSep F → (F.card : ℝ) ≤ (1 + 2 / δ) ^ r := by
    intro F ⟨hunit, hsep⟩
    have hdisj : Set.PairwiseDisjoint (F : Set (Euc r)) (fun x => Metric.ball x (δ / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      rw [Metric.mem_ball, dist_eq_norm] at hzx hzy
      have h1 : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
        have : x - y = (x - z) + (z - y) := by abel
        rw [this]; exact norm_add_le _ _
      rw [norm_sub_rev x z] at h1
      have h2 := hsep x hx y hy hxy
      linarith
    have hsub : (⋃ x ∈ F, Metric.ball x (δ / 2)) ⊆ Metric.closedBall (0 : Euc r) (1 + δ / 2) := by
      intro z hz
      obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm] at hzx
      have h1 : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
        have hadd := norm_add_le (z - x) x
        rwa [sub_add_cancel] at hadd
      rw [hunit x hxF] at h1
      linarith
    have hvol_le : ∑ x ∈ F, volume (Metric.ball x (δ / 2)) ≤
        volume (Metric.closedBall (0 : Euc r) (1 + δ / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun x _ => measurableSet_ball)]
      exact measure_mono hsub
    have hball_eq : ∀ x : Euc r, volume (Metric.ball x (δ / 2)) =
        ENNReal.ofReal ((δ / 2) ^ r) * volume (Metric.closedBall (0 : Euc r) 1) := by
      intro x
      rw [← Measure.addHaar_closedBall_eq_addHaar_ball,
        Measure.addHaar_closedBall' volume x (by positivity : 0 ≤ δ / 2),
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by positivity)]
    have hbig_eq : volume (Metric.closedBall (0 : Euc r) (1 + δ / 2)) =
        ENNReal.ofReal ((1 + δ / 2) ^ r) * volume (Metric.closedBall (0 : Euc r) 1) := by
      rw [Measure.addHaar_closedBall' volume 0 (by positivity : 0 ≤ 1 + δ / 2),
        finrank_euclideanSpace_fin, ENNReal.ofReal_pow (by positivity)]
    simp_rw [hball_eq] at hvol_le
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hbig_eq] at hvol_le
    have hcancel := ennreal_le_of_mul_le_mul_right (volume_closedBall_unit_pos r).ne'
      (volume_closedBall_unit_ne_top r) hvol_le
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at hcancel
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcancel
    have hdiv : (1 + δ / 2) / (δ / 2) = 1 + 2 / δ := by field_simp [hδ.ne']; ring
    calc (F.card : ℝ) = ((F.card : ℝ) * (δ / 2) ^ r) / (δ / 2) ^ r := by
          field_simp [show (δ / 2) ^ r ≠ 0 by positivity]
      _ ≤ (1 + δ / 2) ^ r / (δ / 2) ^ r := div_le_div_of_nonneg_right hreal (by positivity)
      _ = ((1 + δ / 2) / (δ / 2)) ^ r := (div_pow _ _ r).symm
      _ = (1 + 2 / δ) ^ r := by rw [hdiv]
  let S : Set ℕ := {m : ℕ | ∃ F : Finset (Euc r), isSep F ∧ F.card = m}
  have hSne : S.Nonempty := ⟨0, ∅, ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl⟩
  have hSbdd : BddAbove S := by
    refine ⟨Nat.floor ((1 + 2 / δ) ^ r), ?_⟩
    rintro m ⟨F, hF, rfl⟩
    exact Nat.le_floor (hcard_bound F hF)
  let mMax : ℕ := sSup S
  have hmMax_mem : mMax ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨M, hMsep, hMcard⟩ := hmMax_mem
  refine ⟨M, hMsep.1, hcard_bound M hMsep, fun y hy => ?_⟩
  by_contra h
  push_neg at h
  have hy_not : y ∉ M := by
    intro hym
    have := h y hym
    rw [sub_self, norm_zero] at this
    linarith
  let M' : Finset (Euc r) := insert y M
  have hM'_sep : isSep M' := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxM
      · exact hy
      · exact hMsep.1 x hxM
    · intro x hx z hz hxz
      rcases Finset.mem_insert.mp hx with rfl | hxM <;>
      rcases Finset.mem_insert.mp hz with rfl | hzM
      · exact absurd rfl hxz
      · exact h z hzM
      · rw [norm_sub_rev]; exact h x hxM
      · exact hMsep.2 x hxM z hzM hxz
  have hM'_card : M'.card = mMax + 1 := by
    rw [Finset.card_insert_of_notMem hy_not, hMcard]
  have hle : mMax + 1 ≤ mMax := le_csSup hSbdd ⟨M', hM'_sep, hM'_card⟩
  omega

private lemma exists_nat_gt_le_add_two {x : ℝ} (hx : 0 ≤ x) :
    ∃ L : ℕ, 0 < L ∧ x < (L : ℝ) ∧ (L : ℝ) ≤ x + 2 := by
  refine ⟨Nat.ceil x + 1, Nat.succ_pos _, ?_, ?_⟩
  · have h1 := Nat.le_ceil x
    rw [Nat.cast_add, Nat.cast_one]; linarith
  · have h1 := (Nat.ceil_lt_add_one hx).le
    rw [Nat.cast_add, Nat.cast_one]; linarith

/-- Lower bound on the volume of the spherical-cap cone `unitBallCone (k+1) (e0 k) (t + 2δ)`. -/
private lemma unitBallCone_volume_lower_bound {β : ℝ} (hβ0 : 0 < β) (hβlt : β < Real.pi / 2)
    (k : ℕ) (hk : 1 ≤ k) :
    let r : ℕ := k + 1
    let t : ℝ := Real.sin β
    let δ : ℝ := (1 - t) / (8 * (r : ℝ))
    let p0 : ℝ := ((1 - t) / (32 * (r : ℝ))) * (Real.cos β) ^ r
    ENNReal.ofReal p0 * volume (Metric.closedBall (0 : Euc r) 1) ≤
      volume (unitBallCone r (e0 k) (t + 2 * δ)) := by
  intro r t δ p0
  have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have ht_lt1 : t < 1 := by
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := β) (y := Real.pi / 2)
      (by linarith [Real.pi_pos]) le_rfl hβlt
    simpa [Real.sin_pi_div_two] using h1
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβlt⟩
  have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  let s : ℝ := t + 2 * δ
  let b : ℝ := t + 3 * δ
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hsb : s < b := by dsimp [s, b]; linarith
  have hb_lt1 : b < 1 := by
    have h3 : 3 * δ = (3 / (8 * (r : ℝ))) * (1 - t) := by dsimp [δ]; ring
    have hfrac : 3 / (8 * (r : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      linarith
    dsimp [b]
    nlinarith
  have h1b2_pos : 0 < 1 - b ^ 2 := by nlinarith
  let ρ : ℝ := Real.sqrt (1 - b ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr h1b2_pos
  have hcyl_sub : (splitEuc k) ⁻¹' (Set.Icc s b ×ˢ Metric.closedBall (0 : Euc k) ρ) ⊆
      unitBallCone r (e0 k) s := by
    intro x ⟨hx0, hxtail⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hxtail
    have hρ_sq : ρ ^ 2 = 1 - b ^ 2 := Real.sq_sqrt h1b2_pos.le
    have htail_sq : ‖(splitEuc k x).2‖ ^ 2 ≤ 1 - b ^ 2 := by
      nlinarith [norm_nonneg (splitEuc k x).2]
    have hx0_sq_le : (splitEuc k x).1 ^ 2 ≤ b ^ 2 := by nlinarith [hx0.1, hx0.2]
    have hx0_sq_ge : s ^ 2 ≤ (splitEuc k x).1 ^ 2 := by nlinarith [hx0.1, hx0.2]
    have hnsq := norm_sq_splitEuc k x
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      nlinarith [norm_nonneg x]
    · rw [inner_e0, ← splitEuc_fst k x]
      have hsq_lt : (s * ‖x‖) ^ 2 < (splitEuc k x).1 ^ 2 := by
        rw [mul_pow, hnsq]
        have h1 : s ^ 2 * ‖(splitEuc k x).2‖ ^ 2 ≤ s ^ 2 * (1 - b ^ 2) :=
          mul_le_mul_of_nonneg_left htail_sq (sq_nonneg s)
        have h2 : s ^ 2 * (1 - b ^ 2) < s ^ 2 * (1 - s ^ 2) := by
          have : b ^ 2 > s ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hs_pos]
        have h3 : s ^ 2 * (1 - s ^ 2) ≤ (splitEuc k x).1 ^ 2 * (1 - s ^ 2) :=
          mul_le_mul_of_nonneg_right hx0_sq_ge (by nlinarith)
        nlinarith
      nlinarith [mul_nonneg hs_pos.le (norm_nonneg x), hx0.1]
  have hball_sub : Metric.closedBall (0 : Euc r) 1 ⊆
      (splitEuc k) ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Metric.closedBall (0 : Euc k) 1) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    have hnsq := norm_sq_splitEuc k x
    have h1 : (splitEuc k x).1 ^ 2 + ‖(splitEuc k x).2‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg x]
    refine ⟨⟨by nlinarith [sq_nonneg ‖(splitEuc k x).2‖],
             by nlinarith [sq_nonneg ‖(splitEuc k x).2‖]⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg (splitEuc k x).2, sq_nonneg (splitEuc k x).1]
  have hvol_cyl : ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ k) *
      volume (Metric.closedBall (0 : Euc k) 1) ≤ volume (unitBallCone r (e0 k) s) := by
    have h1 := measure_mono (μ := (volume : Measure (Euc r))) hcyl_sub
    rw [volume_preimage_splitEuc_prod k s b ρ hsb.le hρ_pos.le] at h1
    have hbs : b - s = δ := by dsimp [b, s]; ring
    rwa [hbs] at h1
  have hvol_B_le : volume (Metric.closedBall (0 : Euc r) 1) ≤
      ENNReal.ofReal 2 * volume (Metric.closedBall (0 : Euc k) 1) := by
    have h1 := measure_mono (μ := (volume : Measure (Euc r))) hball_sub
    rw [volume_preimage_splitEuc_prod k (-1) 1 1 (by norm_num) (by norm_num)] at h1
    simpa [show (1 : ℝ) - (-1) = 2 by norm_num] using h1
  have hρ_pow : (1 / 2 : ℝ) * (Real.cos β) ^ r ≤ ρ ^ k := by
    have h1b2_ge : (Real.cos β) ^ 2 * (1 - 3 / (8 * (r : ℝ))) ≤ 1 - b ^ 2 := by
      have h1mb : 1 - b = (1 - t) * (1 - 3 / (8 * (r : ℝ))) := by
        dsimp [b, δ]; field_simp [hr_pos.ne']; ring
      have h1pb : 1 + t ≤ 1 + b := by dsimp [b]; linarith
      have htrig : (1 - t) * (1 + t) = (Real.cos β) ^ 2 := by
        have := Real.sin_sq_add_cos_sq β
        dsimp [t]; nlinarith
      have hfac : 1 - b ^ 2 = (1 - b) * (1 + b) := by ring
      rw [hfac, h1mb]
      have hnn : 0 ≤ (1 - t) * (1 - 3 / (8 * (r : ℝ))) := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
        have : 3 / (8 * (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
      calc (Real.cos β) ^ 2 * (1 - 3 / (8 * (r : ℝ)))
          = (1 - t) * (1 - 3 / (8 * (r : ℝ))) * (1 + t) := by rw [← htrig]; ring
        _ ≤ (1 - t) * (1 - 3 / (8 * (r : ℝ))) * (1 + b) :=
          mul_le_mul_of_nonneg_left h1pb hnn
    have hsq : ((1 / 2 : ℝ) * (Real.cos β) ^ k) ^ 2 ≤ (ρ ^ k) ^ 2 := by
      have hρk_sq : (ρ ^ k) ^ 2 = (1 - b ^ 2) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, show ρ ^ 2 = 1 - b ^ 2 from Real.sq_sqrt h1b2_pos.le]
      rw [mul_pow, hρk_sq]
      have hpow_ge : ((Real.cos β) ^ 2 * (1 - 3 / (8 * (r : ℝ)))) ^ k ≤ (1 - b ^ 2) ^ k :=
        pow_le_pow_left₀ (by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
          have : 3 / (8 * (r : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
          nlinarith [sq_nonneg (Real.cos β)]) h1b2_ge k
      rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul] at hpow_ge
      have hbern := one_sub_mul_le_one_sub_pow (a := 3 / (8 * (r : ℝ))) (by positivity)
        (by
          have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
          rw [div_le_one (by positivity)]; linarith) k
      have hfrac : (k : ℝ) * (3 / (8 * (r : ℝ))) ≤ 3 / 8 := by
        have hk_le_r : (k : ℝ) ≤ (r : ℝ) := by dsimp [r]; push_cast; linarith
        calc (k : ℝ) * (3 / (8 * (r : ℝ)))
            ≤ (r : ℝ) * (3 / (8 * (r : ℝ))) :=
              mul_le_mul_of_nonneg_right hk_le_r (by positivity)
          _ = 3 / 8 := by field_simp [hr_pos.ne']
      have hge_quarter : (1 / 2 : ℝ) ^ 2 ≤ (1 - 3 / (8 * (r : ℝ))) ^ k := by linarith
      calc (1 / 2 : ℝ) ^ 2 * ((Real.cos β) ^ k) ^ 2
          ≤ (1 - 3 / (8 * (r : ℝ))) ^ k * ((Real.cos β) ^ k) ^ 2 :=
            mul_le_mul_of_nonneg_right hge_quarter (sq_nonneg _)
        _ = ((Real.cos β) ^ k) ^ 2 * (1 - 3 / (8 * (r : ℝ))) ^ k := by ring
        _ ≤ (1 - b ^ 2) ^ k := hpow_ge
    have h1 : (1 / 2 : ℝ) * (Real.cos β) ^ k ≤ ρ ^ k :=
      le_of_pow_le_pow_left₀ (by norm_num) (pow_nonneg hρ_pos.le k) hsq
    have h2 : (Real.cos β) ^ r ≤ (Real.cos β) ^ k := by
      calc (Real.cos β) ^ r = (Real.cos β) ^ k * Real.cos β := pow_succ (Real.cos β) k
        _ ≤ (Real.cos β) ^ k * 1 := mul_le_mul_of_nonneg_left hcos_le1 (pow_nonneg hcos_pos.le k)
        _ = (Real.cos β) ^ k := mul_one _
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h1
  have hp0_le : p0 * 2 ≤ δ * (ρ ^ k) := by
    have h1 : p0 * 2 = δ * ((1 / 2 : ℝ) * (Real.cos β) ^ r) := by
      dsimp [p0, δ]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hρ_pow hδ_pos.le
  calc ENNReal.ofReal p0 * volume (Metric.closedBall (0 : Euc r) 1)
      ≤ ENNReal.ofReal p0 * (ENNReal.ofReal 2 * volume (Metric.closedBall (0 : Euc k) 1)) := by
        gcongr
    _ = ENNReal.ofReal (p0 * 2) * volume (Metric.closedBall (0 : Euc k) 1) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hp0_pos.le]
    _ ≤ ENNReal.ofReal (δ * (ρ ^ k)) * volume (Metric.closedBall (0 : Euc k) 1) := by
        gcongr
    _ = ENNReal.ofReal δ * ENNReal.ofReal (ρ ^ k) * volume (Metric.closedBall (0 : Euc k) 1) := by
        rw [ENNReal.ofReal_mul hδ_pos.le]
    _ ≤ volume (unitBallCone r (e0 k) s) := hvol_cyl

/-- Upper bound construction for `capCoveringNumber (k + 1) β` via probabilistic volume method. -/
private lemma capCovering_upper_bound {β : ℝ} (hβ0 : 0 < β) (hβlt : β < Real.pi / 2)
    (k : ℕ) (hk : 1 ≤ k) :
    let r : ℕ := k + 1
    let t : ℝ := Real.sin β
    let δ : ℝ := (1 - t) / (8 * (r : ℝ))
    let p0 : ℝ := ((1 - t) / (32 * (r : ℝ))) * (Real.cos β) ^ r
    ∃ S : Finset (Euc r), 1 ≤ S.card ∧
      (S.card : ℝ) ≤ ((r : ℝ) * Real.log (1 + 2 / δ) + 1) / p0 + 2 ∧
      (∀ u ∈ S, ‖u‖ = 1) ∧ Real.sin β < centeredInradius S := by
  intro r t δ p0
  have hr_ge2 : 2 ≤ r := by dsimp [r]; omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have ht_lt1 : t < 1 := by
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := β) (y := Real.pi / 2)
      (by linarith [Real.pi_pos]) le_rfl hβlt
    simpa [Real.sin_pi_div_two] using h1
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβlt⟩
  have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
  let s : ℝ := t + 2 * δ
  have hcone_vol_ge : ENNReal.ofReal p0 * volume (Metric.closedBall (0 : Euc r) 1) ≤
      volume (unitBallCone r (e0 k) s) :=
    unitBallCone_volume_lower_bound hβ0 hβlt k hk
  -- Note `p0 ≤ 1`.
  have hp0_le1 : p0 ≤ 1 := by
    have h1 : (Real.cos β) ^ r ≤ 1 := pow_le_one₀ hcos_pos.le hcos_le1
    have h2 : (1 - t) / (32 * (r : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge2
      linarith
    calc p0 = ((1 - t) / (32 * (r : ℝ))) * (Real.cos β) ^ r := rfl
      _ ≤ 1 * 1 := mul_le_mul h2 h1 (pow_nonneg hcos_pos.le r) zero_le_one
      _ = 1 := one_mul 1
  -- Step 4: Take a `δ`-net `M` on `S^{r-1}` of size `≤ (1 + 2 / δ) ^ r`, and opaque integer `L`.
  obtain ⟨M, hMunit, hMcard, hMnet⟩ := exists_sphere_net (r := r) (by omega) hδ_pos
  have hlog_nn : 0 ≤ Real.log (1 + 2 / δ) :=
    Real.log_nonneg (by linarith [show 0 < 2 / δ by positivity])
  have htarget_nn : 0 ≤ ((r : ℝ) * Real.log (1 + 2 / δ) + 1) / p0 := by positivity
  obtain ⟨L, hL_pos, hL_gt, hL_le⟩ := exists_nat_gt_le_add_two htarget_nn
  -- Step 5: Product measure union bound on `(Fin L → Euc r)` with `μ = volume.restrict B`.
  let B : Set (Euc r) := Metric.closedBall (0 : Euc r) 1
  let μ : Measure (Euc r) := volume.restrict B
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by simp [μ, B, lt_top_iff_ne_top.mpr (volume_closedBall_unit_ne_top r)]⟩
  let ν : Measure (Fin L → Euc r) := Measure.pi (fun _ : Fin L => μ)
  have hvolB_pos : 0 < volume B := volume_closedBall_unit_pos r
  have hvolB_ne_top : volume B ≠ ⊤ := volume_closedBall_unit_ne_top r
  have hgood_vol : ν (Set.univ.pi (fun _ : Fin L => B \ {(0 : Euc r)})) = (volume B) ^ L := by
    rw [Measure.pi_pi]
    have h1 : μ (B \ {(0 : Euc r)}) = volume B := by
      rw [Measure.restrict_apply (measurableSet_closedBall.diff (measurableSet_singleton 0)),
        Set.inter_eq_left.mpr Set.sdiff_subset, measure_sdiff_null (measure_singleton 0)]
    simp [h1]
  have hbad_vol : ∀ x ∈ M,
      ν (Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s)) ≤
        (ENNReal.ofReal (1 - p0)) ^ L * (volume B) ^ L := by
    intro x hxM
    rw [Measure.pi_pi]
    have hcone_sub_B : unitBallCone r x s ⊆ B := fun _ hz => hz.1
    have hcone_ge : ENNReal.ofReal p0 * volume B ≤ volume (unitBallCone r x s) := by
      rw [volume_unitBallCone_eq (hMunit x hxM) (norm_e0 k) s]
      exact hcone_vol_ge
    have hdiff_le : μ (B \ unitBallCone r x s) ≤ ENNReal.ofReal (1 - p0) * volume B := by
      rw [Measure.restrict_apply (measurableSet_closedBall.diff (measurableSet_unitBallCone r x s)),
        Set.inter_eq_left.mpr Set.sdiff_subset,
        measure_sdiff hcone_sub_B (measurableSet_unitBallCone r x s).nullMeasurableSet
          (ne_top_of_le_ne_top hvolB_ne_top (measure_mono hcone_sub_B))]
      have h1 : volume B - volume (unitBallCone r x s) ≤ volume B - ENNReal.ofReal p0 * volume B :=
        tsub_le_tsub_left hcone_ge (volume B)
      have h2 : volume B - ENNReal.ofReal p0 * volume B = ENNReal.ofReal (1 - p0) * volume B := by
        have hadd : ENNReal.ofReal (1 - p0) * volume B + ENNReal.ofReal p0 * volume B = volume B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hp0_pos.le, sub_add_cancel,
            ENNReal.ofReal_one, one_mul]
        exact ENNReal.sub_eq_of_eq_add
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvolB_ne_top) hadd.symm
      rw [← h2]; exact h1
    calc ∏ _i : Fin L, μ (B \ unitBallCone r x s)
        ≤ ∏ _i : Fin L, (ENNReal.ofReal (1 - p0) * volume B) :=
          Finset.prod_le_prod fun _ _ => hdiff_le
      _ = (ENNReal.ofReal (1 - p0) * volume B) ^ L := by simp
      _ = (ENNReal.ofReal (1 - p0)) ^ L * (volume B) ^ L := mul_pow _ _ L
  -- Show `(M.card : ℝ) * (1 - p0) ^ L < 1`.
  have hprob_lt1 : (M.card : ℝ) * (1 - p0) ^ L < 1 := by
    have hLp : (r : ℝ) * Real.log (1 + 2 / δ) + 1 < (L : ℝ) * p0 := by
      have := mul_lt_mul_of_pos_right hL_gt hp0_pos
      rwa [div_mul_cancel₀ _ hp0_pos.ne'] at this
    have hexp1 : 1 - p0 ≤ Real.exp (-p0) := by
      have := Real.add_one_le_exp (-p0); linarith
    have hexpL : (1 - p0) ^ L ≤ Real.exp (-(L : ℝ) * p0) := by
      have h1 : (1 - p0) ^ L ≤ (Real.exp (-p0)) ^ L := pow_le_pow_left₀ (by linarith) hexp1 L
      have h2 : (Real.exp (-p0)) ^ L = Real.exp ((L : ℝ) * (-p0)) := (Real.exp_natCast_mul L (-p0)).symm
      have h3 : (L : ℝ) * (-p0) = -(L : ℝ) * p0 := mul_neg (L : ℝ) p0 |>.trans (neg_mul (L : ℝ) p0).symm
      rw [h2, h3] at h1
      exact h1
    have hM_exp : (M.card : ℝ) ≤ Real.exp ((r : ℝ) * Real.log (1 + 2 / δ)) := by
      have hpos : 0 < 1 + 2 / δ := by positivity
      calc (M.card : ℝ) ≤ (1 + 2 / δ) ^ r := hMcard
        _ = Real.exp ((r : ℝ) * Real.log (1 + 2 / δ)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
    have hmul_le : (M.card : ℝ) * (1 - p0) ^ L ≤
        Real.exp ((r : ℝ) * Real.log (1 + 2 / δ) + -(L : ℝ) * p0) := by
      rw [Real.exp_add]
      exact mul_le_mul hM_exp hexpL (pow_nonneg (by linarith) L) (Real.exp_pos _).le
    have hlt_exp : Real.exp ((r : ℝ) * Real.log (1 + 2 / δ) + -(L : ℝ) * p0) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at hlt_exp
    exact lt_of_le_of_lt hmul_le hlt_exp
  -- Therefore `ν (⋃ x ∈ M, Bad x) < ν (Good)`, so there exists `u ∈ Good \ ⋃ x ∈ M, Bad x`!
  have hunion_lt : ν (⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s)) <
      ν (Set.univ.pi (fun _ : Fin L => B \ {(0 : Euc r)})) := by
    rw [hgood_vol]
    have h1 : ν (⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s)) ≤
        (M.card : ENNReal) * ((ENNReal.ofReal (1 - p0)) ^ L * (volume B) ^ L) := by
      calc ν (⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s))
          ≤ ∑ x ∈ M, ν (Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s)) :=
            measure_biUnion_finset_le M _
        _ ≤ ∑ _x ∈ M, ((ENNReal.ofReal (1 - p0)) ^ L * (volume B) ^ L) :=
            Finset.sum_le_sum hbad_vol
        _ = (M.card : ENNReal) * ((ENNReal.ofReal (1 - p0)) ^ L * (volume B) ^ L) := by simp
    have h2 : (M.card : ENNReal) * (ENNReal.ofReal (1 - p0)) ^ L < 1 := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by linarith),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hprob_lt1
    have hvolL_pos : 0 < (volume B) ^ L := ENNReal.pow_pos hvolB_pos L
    have hvolL_ne_top : (volume B) ^ L ≠ ⊤ := ENNReal.pow_ne_top hvolB_ne_top
    calc ν (⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s))
        ≤ ((M.card : ENNReal) * (ENNReal.ofReal (1 - p0)) ^ L) * (volume B) ^ L := by
          simpa [mul_assoc] using h1
      _ < 1 * (volume B) ^ L := by
          rw [mul_comm _ ((volume B) ^ L), mul_comm (1 : ENNReal) ((volume B) ^ L)]
          exact ENNReal.mul_lt_mul_right hvolL_pos.ne' hvolL_ne_top h2
      _ = (volume B) ^ L := one_mul _
  have hex_u : ∃ u : Fin L → Euc r,
      u ∈ Set.univ.pi (fun _ : Fin L => B \ {(0 : Euc r)}) ∧
      u ∉ ⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s) := by
    by_contra h
    push_neg at h
    have hsub : Set.univ.pi (fun _ : Fin L => B \ {(0 : Euc r)}) ⊆
        ⋃ x ∈ M, Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s) := fun u hu => h u hu
    exact not_le_of_gt hunion_lt (measure_mono hsub)
  obtain ⟨u, hu_good, hu_not_bad⟩ := hex_u
  have huB : ∀ i : Fin L, u i ∈ B := fun i => (hu_good i (Set.mem_univ i)).1
  have hu_ne : ∀ i : Fin L, u i ≠ 0 := fun i => by
    have := (hu_good i (Set.mem_univ i)).2; simpa using this
  -- Normalize `u i` to get `S`.
  let S : Finset (Euc r) := Finset.univ.image (fun i : Fin L => (‖u i‖)⁻¹ • u i)
  have hS_ne : S.Nonempty :=
    ⟨(‖u (⟨0, hL_pos⟩ : Fin L)‖)⁻¹ • u (⟨0, hL_pos⟩ : Fin L),
      Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0, hL_pos⟩ : Fin L))⟩
  have hS_unit : ∀ v ∈ S, ‖v‖ = 1 := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (hu_ne i)
    simp [norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hS_rad : t + δ ≤ centeredInradius S := by
    apply le_centeredInradius_of_forall (by omega) hS_ne
    intro y hy
    obtain ⟨x, hxM, hxy⟩ := hMnet y hy
    have hnot : u ∉ Set.univ.pi (fun _ : Fin L => B \ unitBallCone r x s) :=
      fun h => hu_not_bad (Set.mem_biUnion hxM h)
    have ⟨i, hi_cone⟩ : ∃ i : Fin L, u i ∈ unitBallCone r x s := by
      by_contra h
      push_neg at h
      exact hnot fun i _ => ⟨huB i, h i⟩
    let v : Euc r := (‖u i‖)⁻¹ • u i
    have hvS : v ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hv_norm : ‖v‖ = 1 := hS_unit v hvS
    have hpos : 0 < ‖u i‖ := norm_pos_iff.mpr (hu_ne i)
    have hxv : s < inner ℝ x v := by
      have h1 : s * ‖u i‖ < inner ℝ (u i) x := hi_cone.2
      rw [real_inner_comm] at h1
      have h2 : inner ℝ x v = (‖u i‖)⁻¹ * inner ℝ x (u i) := by
        simp [v, inner_smul_right]
      rw [h2]
      have h3 := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hpos)
      have h4 : (‖u i‖)⁻¹ * (s * ‖u i‖) = s := by field_simp [hpos.ne']
      linarith
    have hdiff : |inner ℝ (y - x) v| ≤ δ := by
      have h1 := abs_real_inner_le_norm (y - x) v
      rw [hv_norm, mul_one] at h1
      linarith
    have hyv : inner ℝ y v = inner ℝ x v + inner ℝ (y - x) v := by
      rw [inner_sub_left]; ring
    refine ⟨v, hvS, ?_⟩
    have hneg : -δ ≤ inner ℝ (y - x) v := by linarith [neg_abs_le (inner ℝ (y - x) v)]
    dsimp [s] at hxv
    linarith
  refine ⟨S, Finset.card_pos.mpr hS_ne, ?_, hS_unit, by linarith⟩
  have hcard_le : S.card ≤ L := by
    calc S.card ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_image_le
      _ = L := by simp
  exact (Nat.cast_le.mpr hcard_le).trans hL_le

private theorem thm_matching_part_b (β : ℝ) (hβ0 : 0 < β) (hβlt : β < Real.pi / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
      |Real.log (capCoveringNumber r β : ℝ) - (-(r : ℝ) * Real.log (Real.cos β))| ≤
        C * Real.log (r : ℝ) := by
  let t : ℝ := Real.sin β
  have ht_pos : 0 < t := Real.sin_pos_of_pos_of_lt_pi hβ0 (by linarith)
  have ht_lt1 : t < 1 := by
    have h1 := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := β) (y := Real.pi / 2)
      (by linarith [Real.pi_pos]) le_rfl hβlt
    simpa [Real.sin_pi_div_two] using h1
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβlt⟩
  have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Pick `C` explicitly!
  let Kconst : ℝ := 1 + 32 / (1 - t)
  have hK_ge1 : 1 ≤ Kconst := by dsimp [Kconst]; linarith [show (0 : ℝ) < 32 / (1 - t) by positivity]
  let C₁ : ℝ := 1 / 2 + (-Real.log (Real.cos β)) / Real.log 2
  let C₂ : ℝ := 4 + (Real.log (64 * Kconst / (1 - t)) + 2) / Real.log 2
  let C : ℝ := max 1 (max C₁ C₂)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun r hr => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hk : 1 ≤ k := by omega
  have hrR_ge2 : (2 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast hr
  have hrR_pos : (0 : ℝ) < (k + 1 : ℝ) := by linarith
  have hlogr_ge : Real.log 2 ≤ Real.log (k + 1 : ℝ) :=
    Real.log_le_log (by norm_num) hrR_ge2
  have hlogr_pos : 0 < Real.log (k + 1 : ℝ) := lt_of_lt_of_le hlog2_pos hlogr_ge
  -- Use `capCovering_upper_bound` to show the `capCoveringNumber` set is nonempty and bounded.
  let δ : ℝ := (1 - t) / (8 * (k + 1 : ℝ))
  let p0 : ℝ := ((1 - t) / (32 * (k + 1 : ℝ))) * (Real.cos β) ^ (k + 1)
  obtain ⟨S_up, hSup_ge1, hSup_le_real, hSup_unit, hSup_rad⟩ := capCovering_upper_bound hβ0 hβlt k hk
  let covSet : Set ℕ := {N : ℕ | 1 ≤ N ∧ ∃ S : Finset (Euc (k + 1)),
    S.card = N ∧ (∀ u ∈ S, ‖u‖ = 1) ∧ Real.sin β < centeredInradius S}
  have hcov_ne : covSet.Nonempty := ⟨S_up.card, hSup_ge1, S_up, rfl, hSup_unit, hSup_rad⟩
  have hN_mem : capCoveringNumber (k + 1) β ∈ covSet := Nat.sInf_mem hcov_ne
  obtain ⟨hN_ge1, S_min, hSmin_card, hSmin_unit, hSmin_rad⟩ := hN_mem
  have hN_pos : (0 : ℝ) < (capCoveringNumber (k + 1) β : ℝ) := by exact_mod_cast hN_ge1
  have hN_le_Sup : (capCoveringNumber (k + 1) β : ℝ) ≤ (S_up.card : ℝ) :=
    Nat.cast_le.mpr (Nat.sInf_le ⟨hSup_ge1, S_up, rfl, hSup_unit, hSup_rad⟩)
  have hN_le_real : (capCoveringNumber (k + 1) β : ℝ) ≤
      ((k + 1 : ℝ) * Real.log (1 + 2 / δ) + 1) / p0 + 2 := by
    have hSup' : (S_up.card : ℝ) ≤ ((k + 1 : ℝ) * Real.log (1 + 2 / δ) + 1) / p0 + 2 := by
      simpa [δ, p0, t, Nat.cast_add, Nat.cast_one] using hSup_le_real
    exact hN_le_Sup.trans hSup'
  -- Lower bound on `log N`.
  have hlow_raw := capCovering_lower_bound hβ0 hβlt k hk hSmin_unit hSmin_rad
  rw [hSmin_card] at hlow_raw
  have hlow_log : -((k + 1 : ℕ) : ℝ) * Real.log (Real.cos β) - Real.log (capCoveringNumber (k + 1) β : ℝ) ≤
      C * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hlog_le := Real.log_le_log (by positivity) hlow_raw
    rw [Real.log_div hcos_pos.ne' (Real.sqrt_pos.mpr hrR_pos).ne', Real.log_sqrt hrR_pos.le,
      Real.log_mul hN_pos.ne' (pow_pos hcos_pos _).ne', Real.log_pow] at hlog_le
    have hneg_cos : 0 ≤ -Real.log (Real.cos β) := by
      have := Real.log_nonpos hcos_pos.le hcos_le1; linarith
    have h1 : -Real.log (Real.cos β) ≤
        ((-Real.log (Real.cos β)) / Real.log 2) * Real.log (k + 1 : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlogr_ge (div_nonneg hneg_cos hlog2_pos.le)
      rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
    have hC1_le : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hCmul : C₁ * Real.log (k + 1 : ℝ) ≤ C * Real.log (k + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hC1_le hlogr_pos.le
    push_cast at hlog_le ⊢
    dsimp [C₁] at hCmul
    linarith
  -- Upper bound on `log N`.
  have hup_log : Real.log (capCoveringNumber (k + 1) β : ℝ) - (-((k + 1 : ℕ) : ℝ) * Real.log (Real.cos β)) ≤
      C * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hp0_pos : 0 < p0 := by dsimp [p0]; positivity
    -- Bound `1 + 2 / δ ≤ Kconst * (k + 1)` and `log (1 + 2 / δ) ≤ Kconst * (k + 1)`.
    have h12δ : 1 + 2 / δ ≤ Kconst * (k + 1 : ℝ) := by
      have h2δ : 2 / δ = (16 / (1 - t)) * (k + 1 : ℝ) := by
        dsimp [δ]; field_simp [show 1 - t ≠ 0 by linarith, hrR_pos.ne']; ring
      rw [h2δ]
      dsimp [Kconst]
      have h1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith
      have h2 : 16 / (1 - t) ≤ 32 / (1 - t) := by
        apply div_le_div_of_nonneg_right (by norm_num) (by linarith)
      nlinarith
    have hlog_12δ : Real.log (1 + 2 / δ) ≤ Kconst * (k + 1 : ℝ) := by
      have h1 : Real.log (1 + 2 / δ) ≤ 1 + 2 / δ := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 2 / δ by positivity); linarith
      exact h1.trans h12δ
    have hnum_le : (k + 1 : ℝ) * Real.log (1 + 2 / δ) + 1 ≤ 2 * Kconst * (k + 1 : ℝ) ^ 2 := by
      have h1 : (k + 1 : ℝ) * Real.log (1 + 2 / δ) ≤ Kconst * (k + 1 : ℝ) ^ 2 := by
        calc (k + 1 : ℝ) * Real.log (1 + 2 / δ)
            ≤ (k + 1 : ℝ) * (Kconst * (k + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_12δ hrR_pos.le
          _ = Kconst * (k + 1 : ℝ) ^ 2 := by ring
      have h2 : (1 : ℝ) ≤ Kconst * (k + 1 : ℝ) ^ 2 := by nlinarith
      linarith
    have hp0_inv : 1 / p0 = (32 * (k + 1 : ℝ) / (1 - t)) * ((Real.cos β) ^ (k + 1))⁻¹ := by
      dsimp [p0]
      field_simp [show 1 - t ≠ 0 by linarith, hrR_pos.ne', (pow_pos hcos_pos (k + 1)).ne']
    have hN_bound : (capCoveringNumber (k + 1) β : ℝ) ≤
        (64 * Kconst / (1 - t)) * (k + 1 : ℝ) ^ 3 * ((Real.cos β) ^ (k + 1))⁻¹ + 2 := by
      have h1 : ((k + 1 : ℝ) * Real.log (1 + 2 / δ) + 1) / p0 ≤
          (64 * Kconst / (1 - t)) * (k + 1 : ℝ) ^ 3 * ((Real.cos β) ^ (k + 1))⁻¹ := by
        rw [div_eq_mul_one_div, hp0_inv]
        have h2 := mul_le_mul_of_nonneg_right hnum_le (show (0 : ℝ) ≤ (32 * (k + 1 : ℝ) / (1 - t)) * ((Real.cos β) ^ (k + 1))⁻¹ by positivity)
        calc ((k + 1 : ℝ) * Real.log (1 + 2 / δ) + 1) * ((32 * (k + 1 : ℝ) / (1 - t)) * ((Real.cos β) ^ (k + 1))⁻¹)
            ≤ (2 * Kconst * (k + 1 : ℝ) ^ 2) * ((32 * (k + 1 : ℝ) / (1 - t)) * ((Real.cos β) ^ (k + 1))⁻¹) := h2
          _ = (64 * Kconst / (1 - t)) * (k + 1 : ℝ) ^ 3 * ((Real.cos β) ^ (k + 1))⁻¹ := by ring
      linarith
    have hinv_ge1 : 1 ≤ ((Real.cos β) ^ (k + 1))⁻¹ := by
      rw [one_le_inv₀ (pow_pos hcos_pos _)]
      exact pow_le_one₀ hcos_pos.le hcos_le1
    have h2_le : (2 : ℝ) ≤ (64 * Kconst / (1 - t)) * (k + 1 : ℝ) ^ 3 * ((Real.cos β) ^ (k + 1))⁻¹ := by
      have hA : (2 : ℝ) ≤ 64 * Kconst / (1 - t) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      have hB : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 3 := by nlinarith
      have hAB : (2 : ℝ) ≤ (64 * Kconst / (1 - t)) * (k + 1 : ℝ) ^ 3 := by nlinarith
      nlinarith
    have hN_prod : (capCoveringNumber (k + 1) β : ℝ) ≤
        (2 * (64 * Kconst / (1 - t))) * (k + 1 : ℝ) ^ 3 * ((Real.cos β) ^ (k + 1))⁻¹ := by
      linarith
    have hN_log := Real.log_le_log hN_pos hN_prod
    have hconst_pos : 0 < 64 * Kconst / (1 - t) :=
      div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
    have h2c_pos : 0 < 2 * (64 * Kconst / (1 - t)) := mul_pos (by norm_num) hconst_pos
    have hr3_pos : 0 < (k + 1 : ℝ) ^ 3 := pow_pos hrR_pos 3
    have hcosk_pos : 0 < (Real.cos β) ^ (k + 1) := pow_pos hcos_pos (k + 1)
    have hinv_pos : 0 < ((Real.cos β) ^ (k + 1))⁻¹ := inv_pos.mpr hcosk_pos
    rw [Real.log_mul (mul_pos h2c_pos hr3_pos).ne' hinv_pos.ne',
      Real.log_mul h2c_pos.ne' hr3_pos.ne',
      Real.log_mul (by norm_num) hconst_pos.ne',
      Real.log_pow, Real.log_inv, Real.log_pow] at hN_log
    have hlog_const_nn : 0 ≤ Real.log (64 * Kconst / (1 - t)) + 2 := by
      have hge1 : 1 ≤ 64 * Kconst / (1 - t) := by
        rw [le_div_iff₀ (sub_pos.mpr ht_lt1)]
        have h1 : 1 * (1 - t) ≤ 64 * 1 := by linarith only [ht_pos]
        exact h1.trans (mul_le_mul_of_nonneg_left hK_ge1 (by norm_num))
      have hlog_nn := Real.log_nonneg hge1
      linarith only [hlog_nn]
    have hlog_const_le : Real.log 2 + Real.log (64 * Kconst / (1 - t)) ≤
        Real.log (k + 1 : ℝ) + ((Real.log (64 * Kconst / (1 - t)) + 2) / Real.log 2) * Real.log (k + 1 : ℝ) := by
      have h1 : Real.log (64 * Kconst / (1 - t)) + 2 ≤
          ((Real.log (64 * Kconst / (1 - t)) + 2) / Real.log 2) * Real.log (k + 1 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hlogr_ge (div_nonneg hlog_const_nn hlog2_pos.le)
        rwa [div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
      linarith only [h1, hlogr_ge]
    have hC2_le : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
    have hCmul : C₂ * Real.log (k + 1 : ℝ) ≤ C * Real.log (k + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hC2_le hlogr_pos.le
    have hC2_eq : C₂ * Real.log (k + 1 : ℝ) =
        4 * Real.log (k + 1 : ℝ) + ((Real.log (64 * Kconst / (1 - t)) + 2) / Real.log 2) * Real.log (k + 1 : ℝ) := by
      dsimp [C₂]; ring
    have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
    rw [hcast_k] at hN_log ⊢
    norm_num at hN_log
    linarith only [hN_log, hlog_const_le, hCmul, hC2_eq]
  exact abs_le.mpr ⟨by linarith only [hlow_log], by linarith only [hup_log]⟩

end PartB

/-! ## Section 5: Proof of Theorem 10.7(c) and Main Assembly -/

section PartC

/-- Transporting `HasFiberOrthantTransversalWith` along a change of linear isometry `ι₁ ↦ ι`. -/
private lemma hasFiberOrthantTransversalWith_change_iso {n r : ℕ}
    {π : Euc (n + r) →ₗ[ℝ] Euc n} {K : Set (Euc (n + r))} {p : Euc n}
    {ι₁ ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π} {f₁ : Fin r → (Euc r →ₗ[ℝ] ℝ)}
    (h : HasFiberOrthantTransversalWith π K p ι₁ f₁) :
    HasFiberOrthantTransversalWith π K p ι (fun i => (f₁ i).comp (ι.trans ι₁.symm).toLinearMap) := by
  let U : Euc r ≃ₗᵢ[ℝ] Euc r := ι.trans ι₁.symm
  obtain ⟨z₀, hz₀, hli, hC, hill⟩ := h
  refine ⟨z₀, hz₀, ?_, ?_, ?_⟩
  · -- Linear independence preserved under invertible precomposition `U`.
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    ext v
    have h1 := LinearMap.congr_fun hc (U.symm v)
    simpa [U] using h1
  · -- Convex body preserved under `U.symm`.
    have hset : ι ⁻¹' fiberInKer π K z₀ = U.symm '' (ι₁ ⁻¹' fiberInKer π K z₀) := by
      ext v
      constructor
      · intro hv
        refine ⟨U v, ?_, by simp⟩
        have hEq : ι₁ (U v) = ι v := by simp [U]
        change ι₁ (U v) ∈ fiberInKer π K z₀
        rw [hEq]; exact hv
      · rintro ⟨w, hw, rfl⟩
        have hEq : ι (U.symm w) = ι₁ w := by simp [U]
        change ι (U.symm w) ∈ fiberInKer π K z₀
        rw [hEq]; exact hw
    rw [hset]
    exact isConvexBody_image_linearIsometryEquiv U.symm hC
  · -- Every open-orthant transversal of `f₁ ∘ U` illuminates `∂(ι ⁻¹' fiberInKer π K z₀)`.
    intro L hL x hxfr
    let L₁ : (Fin r → Bool) → Euc r := fun σ => U (L σ)
    have hL₁ : IsOrthantTransversal f₁ L₁ := by
      intro σ
      refine ⟨by rw [U.norm_map]; exact (hL σ).1, fun i => ?_⟩
      exact (hL σ).2 i
    have hset : ι ⁻¹' fiberInKer π K z₀ = U.toHomeomorph ⁻¹' (ι₁ ⁻¹' fiberInKer π K z₀) := by
      ext v; simp [U]
    have hUx_fr : U x ∈ frontier (ι₁ ⁻¹' fiberInKer π K z₀) := by
      rw [hset, ← U.toHomeomorph.preimage_frontier] at hxfr
      exact hxfr
    obtain ⟨d₁, hd₁_mem, hd₁_ne, s, hs, hxs_int⟩ := hill L₁ hL₁ (U x) hUx_fr
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hd₁_mem
    refine ⟨L σ, Finset.mem_image_of_mem L (Finset.mem_univ σ), ?_, s, hs, ?_⟩
    · intro h0; apply hd₁_ne; simp [L₁, h0]
    · rw [hset, ← U.toHomeomorph.preimage_interior]
      change U (x + s • L σ) ∈ interior (ι₁ ⁻¹' fiberInKer π K z₀)
      simpa [L₁, map_add, map_smul] using hxs_int

private theorem thm_matching_part_c (β : ℝ) (hβ0 : 0 < β) (hβlt : β < Real.pi / 3)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
        (K : Set (Euc (n + r))) (hK : IsConvexBody K)
        (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
        (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantTransversal π K p)
        (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) → HasCapRadiusBound π K z β)
        {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
        (hperf : 2 * m = (vertSet (π '' K)).ncard)
        (hv : ((vertSet (π '' K)).ncard : ℝ) ≤ (2 - δ) * (2 : ℝ) ^ n),
        illuminationNumber K < 2 ^ (n + r) := by
  have hβpi2 : β < Real.pi / 2 := by linarith [Real.pi_pos]
  obtain ⟨C, hC_pos, hC_bound⟩ := thm_matching_part_b β hβ0 hβpi2
  have hcos_gt : (1 / 2 : ℝ) < Real.cos β := by
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0.le (by linarith [Real.pi_pos]) hβlt
    simpa [Real.cos_pi_div_three] using h1
  have hcos_pos : 0 < Real.cos β := by linarith
  have hα_pos : 0 < Real.log 2 + Real.log (Real.cos β) := by
    have h1 : Real.log (1 / 2 : ℝ) < Real.log (Real.cos β) :=
      Real.log_lt_log (by norm_num) hcos_gt
    rw [one_div, Real.log_inv] at h1
    linarith
  let α : ℝ := Real.log 2 + Real.log (Real.cos β)
  let δ' : ℝ := min δ 1
  have hδ'_pos : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'_le1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'_le : δ' ≤ δ := min_le_left δ 1
  -- Choose `r₀ ≥ 2` so that for all `r ≥ r₀`, `C * log r - α * r < log (δ' / (2 - δ'))`.
  let K : ℝ := 2 * C / α
  have hK_pos : 0 < K := by positivity
  let target : ℝ := Real.log (δ' / (2 - δ'))
  let r₀ : ℕ := max 2 (Nat.ceil ((2 / α) * (C * Real.log K - target)) + 1)
  refine ⟨r₀, le_max_left _ _, fun r hr => ?_⟩
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hrR_pos : (0 : ℝ) < (r : ℝ) := by positivity
  -- Prove `(capCoveringNumber r β : ℝ) / 2 ^ r < δ' / (2 - δ')`.
  have hN_ratio : (capCoveringNumber r β : ℝ) < (δ' / (2 - δ')) * (2 : ℝ) ^ r := by
    have hup := (abs_le.mp (hC_bound r hr2)).2
    have hlog_lin : Real.log (r : ℝ) ≤ Real.log K + (r : ℝ) / K := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hrR_pos hK_pos)
      rw [Real.log_div hrR_pos.ne' hK_pos.ne'] at h1
      linarith
    have hClog : C * Real.log (r : ℝ) ≤ C * Real.log K + (α / 2) * (r : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_lin hC_pos.le
      have hCK : C * ((r : ℝ) / K) = (α / 2) * (r : ℝ) := by
        dsimp [K]; field_simp [hC_pos.ne', hα_pos.ne']
      linarith
    have hr_big : (2 / α) * (C * Real.log K - target) < (r : ℝ) := by
      have h1 : Nat.ceil ((2 / α) * (C * Real.log K - target)) + 1 ≤ r :=
        (le_max_right _ _).trans hr
      have h2 := Nat.le_ceil ((2 / α) * (C * Real.log K - target))
      have h3 : (Nat.ceil ((2 / α) * (C * Real.log K - target)) : ℝ) + 1 ≤ (r : ℝ) := by
        exact_mod_cast h1
      linarith
    have hdiff_lt : C * Real.log K - (α / 2) * (r : ℝ) < target := by
      have h1 := mul_lt_mul_of_pos_left hr_big (show 0 < α / 2 by positivity)
      have h2 : (α / 2) * ((2 / α) * (C * Real.log K - target)) = C * Real.log K - target := by
        rw [← mul_assoc, show (α / 2) * (2 / α) = 1 by field_simp [hα_pos.ne']; exact div_self hα_pos.ne', one_mul]
      linarith
    -- Nonemptiness of `capCoveringNumber` set gives `1 ≤ capCoveringNumber r β`.
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    obtain ⟨S_up, hSup_ge1, _, hSup_unit, hSup_rad⟩ := capCovering_upper_bound hβ0 hβpi2 k (by omega)
    have hN_ge1 : 1 ≤ capCoveringNumber (k + 1) β :=
      (Nat.sInf_mem (⟨S_up.card, hSup_ge1, S_up, rfl, hSup_unit, hSup_rad⟩ :
        {N : ℕ | 1 ≤ N ∧ ∃ L : Finset (Euc (k + 1)),
          L.card = N ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ Real.sin β < centeredInradius L}.Nonempty)).1
    have hN_pos : (0 : ℝ) < (capCoveringNumber (k + 1) β : ℝ) := by exact_mod_cast hN_ge1
    have h2mδ : 0 < 2 - δ' := by linarith
    have hlog_lt : Real.log (capCoveringNumber (k + 1) β : ℝ) <
        Real.log ((δ' / (2 - δ')) * (2 : ℝ) ^ (k + 1)) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      dsimp [α, target] at hdiff_lt hClog ⊢
      linarith
    exact (Real.log_lt_log_iff hN_pos (by positivity)).mp hlog_lt
  -- Now prove `illuminationNumber K < 2 ^ (n + r)`.
  intro n hn π hπ K hK hB_body hB_poly hfib hcap m hm hperf hv
  obtain ⟨pM, qM, hM⟩ := hm
  -- `vertSet (π '' K)` is nonempty (compact convex body equals convexHull of extreme points).
  have hvert_ne : (vertSet (π '' K)).Nonempty := by
    obtain ⟨x, hx⟩ := hB_body.nonempty
    rw [← hB_poly.convexHull_extremePoints] at hx
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    change (π '' K).extremePoints ℝ = ∅ at hemp
    rw [hemp, convexHull_empty] at hx
    exact hx
  obtain ⟨p₀, hp₀⟩ := hvert_ne
  obtain ⟨ι, _, _⟩ := hfib p₀ hp₀
  -- Align all vertex fiber transversals to the single isometry `ι`.
  have hfib_aligned : ∀ p : vertSet (π '' K), ∃ f : Fin r → (Euc r →ₗ[ℝ] ℝ),
      HasFiberOrthantTransversalWith π K p.1 ι f := by
    intro p
    obtain ⟨ι_p, f_p, hf_p⟩ := hfib p.1 p.2
    exact ⟨fun i => (f_p i).comp (ι.trans ι_p.symm).toLinearMap,
      hasFiberOrthantTransversalWith_change_iso hf_p⟩
  choose f hf using hfib_aligned
  -- Extract witness `L` of size `N = capCoveringNumber r β`.
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  obtain ⟨S_up, hSup_ge1, _, hSup_unit, hSup_rad⟩ := capCovering_upper_bound hβ0 hβpi2 k (by omega)
  have hN_mem := Nat.sInf_mem (⟨S_up.card, hSup_ge1, S_up, rfl, hSup_unit, hSup_rad⟩ :
    {N : ℕ | 1 ≤ N ∧ ∃ L : Finset (Euc (k + 1)),
      L.card = N ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ Real.sin β < centeredInradius L}.Nonempty)
  obtain ⟨hN1, L_cov, hLcov_card, hLcov_unit, hLcov_rad⟩ := hN_mem
  -- Because `2 * m = (vertSet (π '' K)).ncard`, there are NO unmatched vertices!
  have hunm_empty : unmatchedVerts (π '' K) pM qM = ∅ := by
    have hV_fin := hB_poly.extremePoints_finite
    let V_fin := hV_fin.toFinset
    let M_set : Finset (Euc n) := Finset.univ.image (Sum.elim pM qM)
    have hM_card : M_set.card = 2 * m := by
      rw [Finset.card_image_of_injective _ hM.2]; simp [two_mul]
    have hM_sub : M_set ⊆ V_fin := by
      intro x hx
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
      rw [hV_fin.mem_toFinset]
      cases s with
      | inl i => exact (hM.1 i).1
      | inr i => exact (hM.1 i).2.1
    have hV_card : V_fin.card = 2 * m := by
      rw [← Set.ncard_eq_toFinset_card _ hV_fin]
      exact hperf.symm
    have hEq : M_set = V_fin := Finset.eq_of_subset_of_card_le hM_sub (by omega)
    ext x
    simp only [unmatchedVerts, Set.mem_diff, Set.mem_union, Set.mem_range, Set.mem_empty_iff_false,
      iff_false, not_and, not_not]
    intro hxV
    have hxM : x ∈ M_set := hEq.symm ▸ hV_fin.mem_toFinset.mpr hxV
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hxM
    cases s with
    | inl i => exact Or.inl ⟨i, rfl⟩
    | inr i => exact Or.inr ⟨i, rfl⟩
  have hpart_a := thm_matching_part_a hn hr2 π hπ ι K hK hB_body hB_poly f hf β hβ0.le hβpi2 hcap
    pM qM hM hN1 ⟨L_cov, hLcov_card, hLcov_unit, hLcov_rad⟩
    (Or.inl fun x _ hx => by rw [hunm_empty] at hx; exact False.elim hx)
  -- Algebra: `I(K) + (2^r + 1) * m ≤ 2^r * (2 * m) + N * m`, so `I(K) ≤ (2^r + N) * m < 2^(n + r)`!
  rw [← hperf] at hpart_a
  have hpart_a' : illuminationNumber K + (2 ^ (k + 1) + 1) * m ≤
      2 ^ (k + 1) * (2 * m) + capCoveringNumber (k + 1) β * m := hpart_a
  have hIK_le : illuminationNumber K ≤ (2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m := by
    have h1 : illuminationNumber K + 2 ^ (k + 1) * m ≤
        (2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m + 2 ^ (k + 1) * m := by
      have h2 : (2 ^ (k + 1) + 1) * m = 2 ^ (k + 1) * m + m := by ring
      have h3 : 2 ^ (k + 1) * (2 * m) + capCoveringNumber (k + 1) β * m =
          (2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m + 2 ^ (k + 1) * m := by ring
      omega
    exact Nat.le_of_add_le_add_right h1
  have hm_le : (m : ℝ) ≤ (1 - δ' / 2) * (2 : ℝ) ^ n := by
    have h1 : (2 * m : ℝ) = ((vertSet (π '' K)).ncard : ℝ) := by exact_mod_cast hperf
    have h2 : (2 - δ) * (2 : ℝ) ^ n ≤ (2 - δ') * (2 : ℝ) ^ n := by
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n]
    linarith
  have h2mδ : 0 < 2 - δ' := by linarith
  have hstrict : ((2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m : ℝ) < (2 : ℝ) ^ (n + (k + 1)) := by
    have h1 : (2 : ℝ) ^ (k + 1) + (capCoveringNumber (k + 1) β : ℝ) <
        (2 / (2 - δ')) * (2 : ℝ) ^ (k + 1) := by
      have h2 : 1 + δ' / (2 - δ') = 2 / (2 - δ') := by
        field_simp [h2mδ.ne']; ring
      calc (2 : ℝ) ^ (k + 1) + (capCoveringNumber (k + 1) β : ℝ)
          < (2 : ℝ) ^ (k + 1) + (δ' / (2 - δ')) * (2 : ℝ) ^ (k + 1) := by linarith
        _ = (1 + δ' / (2 - δ')) * (2 : ℝ) ^ (k + 1) := by ring
        _ = (2 / (2 - δ')) * (2 : ℝ) ^ (k + 1) := by rw [h2]
    have hprod_eq : (2 / (2 - δ')) * (1 - δ' / 2) = 1 := by
      field_simp [h2mδ.ne']
    have hfactor : (2 / (2 - δ')) * (2 : ℝ) ^ (k + 1) * ((1 - δ' / 2) * (2 : ℝ) ^ n) =
        (2 : ℝ) ^ (n + (k + 1)) := by
      rw [show (2 : ℝ) ^ (n + (k + 1)) = (2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1) from pow_add 2 n (k + 1)]
      calc (2 / (2 - δ')) * (2 : ℝ) ^ (k + 1) * ((1 - δ' / 2) * (2 : ℝ) ^ n)
          = ((2 / (2 - δ')) * (1 - δ' / 2)) * ((2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1)) := by ring
        _ = (2 : ℝ) ^ n * (2 : ℝ) ^ (k + 1) := by rw [hprod_eq, one_mul]
    by_cases hm0 : m = 0
    · rw [hm0]; simp
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
      calc ((2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m : ℝ)
          < ((2 / (2 - δ')) * (2 : ℝ) ^ (k + 1)) * (m : ℝ) :=
            mul_lt_mul_of_pos_right h1 hm_pos
        _ ≤ ((2 / (2 - δ')) * (2 : ℝ) ^ (k + 1)) * ((1 - δ' / 2) * (2 : ℝ) ^ n) :=
            mul_le_mul_of_nonneg_left hm_le (by positivity)
        _ = (2 : ℝ) ^ (n + (k + 1)) := hfactor
  have hcast : (illuminationNumber K : ℝ) < ((2 ^ (n + (k + 1)) : ℕ) : ℝ) := by
    have h1 : (illuminationNumber K : ℝ) ≤ ((2 ^ (k + 1) + capCoveringNumber (k + 1) β) * m : ℝ) := by
      exact_mod_cast hIK_le
    push_cast at h1 ⊢
    linarith
  exact_mod_cast hcast

end PartC

/-- **Theorem 10.7 (`thm:matching`):** Compatible matchings, large caps, and kernels of high
dimension. -/
theorem thm_matching_proof :
    (∀ {n r : ℕ} (hn : 1 ≤ n) (hr : 2 ≤ r)
      (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (ι : Euc r ≃ₗᵢ[ℝ] LinearMap.ker π)
      (K : Set (Euc (n + r))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (f : vertSet (π '' K) → Fin r → (Euc r →ₗ[ℝ] ℝ))
      (hfib : ∀ p : vertSet (π '' K), HasFiberOrthantTransversalWith π K p.1 ι (f p))
      (β : ℝ) (hβ0 : 0 ≤ β) (hβlt : β < Real.pi / 2)
      (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) → HasCapRadiusBound π K z β)
      {m : ℕ} (pM qM : Fin m → Euc n) (hm : IsCompatibleMatching (π '' K) pM qM)
      {N : ℕ} (hN1 : 1 ≤ N)
      (hNcov : ∃ L : Finset (Euc r),
        L.card = N ∧ (∀ u ∈ L, ‖u‖ = 1) ∧ Real.sin β < centeredInradius L)
      (hunm :
        (∀ x y : vertSet (π '' K),
          x.1 ∈ unmatchedVerts (π '' K) pM qM →
          y.1 ∈ unmatchedVerts (π '' K) pM qM →
          ¬ (polytopeGraph (π '' K)).Adj x y) ∨
        (∃ T : vertSet (π '' K) → (Fin r → Bool) → Euc r,
          (∀ x, x.1 ∈ unmatchedVerts (π '' K) pM qM → IsOrthantTransversal (f x) (T x)) ∧
          ∀ x y : vertSet (π '' K),
            x.1 ∈ unmatchedVerts (π '' K) pM qM →
            y.1 ∈ unmatchedVerts (π '' K) pM qM →
            (polytopeGraph (π '' K)).Adj x y →
            Real.sin β < centeredInradius (transversalSet (T x) ∪ transversalSet (T y)))),
      illuminationNumber K + (2 ^ r + 1) * m ≤ 2 ^ r * (vertSet (π '' K)).ncard + N * m) ∧
    (∀ β : ℝ, 0 < β → β < Real.pi / 2 →
      ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ, 2 ≤ r →
        |Real.log (capCoveringNumber r β : ℝ) - (-(r : ℝ) * Real.log (Real.cos β))| ≤
          C * Real.log (r : ℝ)) ∧
    (∀ β : ℝ, 0 < β → β < Real.pi / 3 → ∀ δ : ℝ, 0 < δ →
      ∃ r₀ : ℕ, 2 ≤ r₀ ∧ ∀ r : ℕ, r₀ ≤ r →
        ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + r) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
          (K : Set (Euc (n + r))) (hK : IsConvexBody K)
          (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
          (hfib : ∀ p ∈ vertSet (π '' K), HasFiberOrthantTransversal π K p)
          (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) → HasCapRadiusBound π K z β)
          {m : ℕ} (hm : HasCompatibleMatching (π '' K) m)
          (hperf : 2 * m = (vertSet (π '' K)).ncard)
          (hv : ((vertSet (π '' K)).ncard : ℝ) ≤ (2 - δ) * (2 : ℝ) ^ n),
          illuminationNumber K < 2 ^ (n + r)) :=
  ⟨@thm_matching_part_a,
   thm_matching_part_b,
   thm_matching_part_c⟩

end HadwigerChromatic.ThreeDim
