-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HadwigerChromatic.Defs
import HadwigerChromatic.Planar.Circumference
import HadwigerChromatic.Planar.OrthantWidth
import HadwigerChromatic.Planar.Sixty
import HadwigerChromatic.Planar.Measure
import HadwigerChromatic.ThreeDim.ClosedCap
import HadwigerChromatic.ThreeDim.EightColors
import HadwigerChromatic.ThreeDim.Quadratic
import HadwigerChromatic.ThreeDim.Matching
import HadwigerChromatic.Paper.Assembly

/-!
# Top-Level Paper Statements (version 1)

Ten of the fourteen main theorems of
*Graph Coloring Proves Hadwiger's (1957) Illumination Conjecture for New Classes of Convex Bodies*
(version 1) are proved in this release:

- **Section 1 (Introductory Headline Theorems):**
  1. `thm_main_planar` (`thm:main-planar`, Theorem 1.1)
  - *Not formalized in this release:* Theorem 1.2 (`thm:main-three`).
- **Part I (Planar Kernels — complete):**
  2. `thm_circumference` (`thm:circumference`, Theorem 3.1)
  3. `thm_orthant_width` (`thm:orthant-width`, Theorem 3.2)
  4. `thm_sixty` (`thm:sixty`, Theorem 3.3)
  5. `thm_measure` (`thm:measure`, Theorem 3.4)
  6. `thm_chromatic` (`thm:chromatic`, Theorem 3.5)
- **Part II (3D and Higher-Dimensional Kernels — partial):**
  7. `thm_closed_cap` (`thm:closed-cap`, Theorem 10.1)
  8. `thm_eight_colors` (`thm:eight-colors`, Theorem 10.2)
  9. `thm_quadratic` (`thm:quadratic`, Theorem 10.3)
  10. `thm_matching` (`thm:matching`, Theorem 10.7)
  - *Not formalized in this release:* Theorem 10.4 (`thm:fourth-power`),
    Theorem 10.5 (`thm:realizations`), and Theorem 10.6 (`thm:rigidity`).
-/

open Set Finset Filter Topology
open scoped RealInnerProductSpace Classical

@[expose] public section

namespace HadwigerChromatic.Paper

/-! ## Section 1: Introductory Headline Theorems -/

/-- **Theorem 1.1 (`thm:main-planar`):** Critical angles for planar kernels.
(a) For every `q ≥ 2` and `φ ∈ (t_q, 90]`, there exists `η > 0` (depending only on `q` and `φ`)
such that any convex body `K ⊆ ℝ^{n+2}` (`n ≥ 1`) projecting onto an `n`-polytope `B` with `v`
vertices and `q`-colorable 1-skeleton, full vertex fibers of minimum light angle `≥ φ`, and
restricted normal-arc bound `90 + η` over `B \ vert(B)` satisfies `I(K) ≤ 4v`; if `v ≤ 2^n`, then
`I(K) ≤ 2^{n+2}`, with equality iff `K` is a parallelotope.
(b) Sharpness for `q = 3` and every `q ≥ 5`: for every `δ > 0`, there exist a finite graph `G`
with `χ(G) = q` and planar bodies `C_u` of minimum light angle `≥ t_q` such that for every choice
of four unit illuminating rays at each vertex, some edge union misses an open arc of length
`90 - δ`. -/
theorem thm_main_planar :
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
            Disjoint ((L u ∪ L v : Finset (Euc 2)) : Set (Euc 2)) (openArcDeg a (90 - δ))) :=
  thm_main_planar_proof

/-! ## Part I: Planar Kernels -/

/-- **Theorem 3.1 (`thm:circumference`):** Exact circumference law on bipartite graphs. -/
theorem thm_circumference :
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
      ((vertSet (π '' K)).ncard < 2 ^ n → illuminationNumber K < 2 ^ (n + 2))) :=
  Planar.thm_circumference_proof

/-- **Theorem 3.2 (`thm:orthant-width`):** Positive-width orthant transversals and exact clique law.
(a) Exact formula for `Δ_φ(K_q)` (with and without antipodal lists, omitting `φ/(q-2)` at `q=2`),
uniform large-`q` limit `q Δ_φ(K_q) / φ → 1`, and attainment by a common system of sector widths
`φ` and `180 - φ`.
(b) Chromatic lower bound `90 / (q k_orth(φ)) ≥ φ / (2q)`, nonbipartite upper bound `8φ/q`, and
large-`q` exact sharpness on complete `q`-partite graphs of bounded part size (both with and without
antipodal pairing).
(c) Dimension-independent rigidity at `α < 90 + g / 5` (`P = 90 / ⌈180/φ⌉`, `g = P / q`), plus weak
bounds `α < 90 + 90 / (q k_orth(φ))` and factored homomorphism bound `α < 90 + Δ_φ(K_q)`. -/
theorem thm_orthant_width :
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
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard)) :=
  Planar.thm_orthant_width_proof

/-- **Theorem 3.3 (`thm:sixty`):** General planar bodies above `60°`: three-arc law and sharp cliques.
(a) `60°` threshold (`Δ(φ, G) = 0` for `χ(G) ≥ 7`, `φ ≤ 60`), common equilateral triangle criterion
(`maxEdgeGap < 90`, indeed `≤ 80`, iff `6`-colorable), lower bound `90/(q k_body(φ)) ≥ ε/(3q)` for
`q`-colorable graphs (`q ≥ 2`), upper bound `24ε/q` for `χ(G) ≥ 7`, and exact large-`q` sharpness
on complete `q`-partite graphs (with and without antipodal pairing).
(b) Exact leading clique constant for `q > 12`, uniform limit `q Δ(φ, K_q)/(3ε) → 1`, and same
lower bound for all `(q - 1)`-degenerate graphs (`q ≥ 2`).
(c) Projection and parallelotope rigidity at `α < 90 + (φ - 60) / (24q)` plus weak bounds. -/
theorem thm_sixty :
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
          illuminationNumber K ≤ 4 * (vertSet (π '' K)).ncard)) :=
  Planar.thm_sixty_proof

/-- **Theorem 3.4 (`thm:measure`):** Exact universal single-color start measure.
`M(φ) = 180 - φ` on `(0, 45]`, `180 - 2φ` on `(45, 60]`, and `0` on `(60, 90]`; never attained;
upper bounds hold with uniform gain `η > 0`; triangles force the lower bounds for `φ ≤ 60`; and
for `60 < φ ≤ 90` and sufficiently small `η > 0`, `M_η(φ) = 4 k_body(φ) η`. -/
theorem thm_measure :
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
        universalStartMeasureGain φ η = 4 * (kBody φ : ℝ) * η) :=
  Planar.thm_measure_proof

/-- **Theorem 3.5 (`thm:chromatic`):** Exact chromatic phase transitions and parallelotope rigidity
for `q = 2, 3, 4, 5, 6` colors (with compatible matching savings and sharp order bounds). -/
theorem thm_chromatic :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      -- (a) Two colors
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
      -- (b) Three colors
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
      -- (c) Four colors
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
      -- (d) Five colors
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
      -- (e) Six colors
      ((∀ φ : ℝ, 0 < φ → φ ≤ 60 → deltaChromatic 6 φ = 0) ∧
        (∀ φ : ℝ, 60 < φ → φ ≤ 90 →
          (φ - 60) / 18 ≤ deltaChromatic 6 φ ∧ deltaChromatic 6 φ ≤ φ - 60)) :=
  thm_chromatic_proof

/-! ## Part II: Three-Dimensional and Higher-Dimensional Kernels -/

/-- **Theorem 10.1 (`thm:closed-cap`):** Rigid hexagonal bipyramids and closed-cap illumination.
(a) Open set of `SO(3)` rotations of the unit regular hexagonal bipyramid placing one vertex in
each open orthant of any basis of 3 independent linear forms; centered inradius `R = √(3/7)`
attained precisely at its 12 unit outward facet normals.
(b) Closed-cap (`β ≤ arcsin R`) projection bound `I(K) ≤ 8v - ℓ ≤ 2^{n+3}` with parallelotope
rigidity when lower-rank vertices form an independent set and `v ≤ 2^n`.
(c) Two-list base cover bound `I(K) ≤ 8v + 4b` (strict unless `b = 0` and affine product with a
3D box), and `2v + b ≤ 2 · 2^n` (satisfied by all binary-cube towers) implies `I(K) ≤ 2^{n+3}`
with parallelotope rigidity. -/
theorem thm_closed_cap :
    (centeredInradius regHexBipyramid = R_const ∧
      {y : Euc 3 | ‖y‖ = 1 ∧ supportFunc regHexBipyramid y = R_const} =
        (regHexBipyramidNormals : Set (Euc 3)) ∧
      ∀ f : Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), LinearIndependent ℝ f →
        ∃ U₀ : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U₀ ∧
          ∃ δ : ℝ, 0 < δ ∧ ∀ U : Euc 3 ≃ₗᵢ[ℝ] Euc 3, IsRotation3 U →
            ‖U.toContinuousLinearMap - U₀.toContinuousLinearMap‖ < δ →
            ∃ L : (Fin 3 → Bool) → Euc 3,
              IsOrthantTransversal f L ∧ transversalSet L = regHexBipyramid.image U) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
      (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
      (hind : ∀ p q : vertSet (π '' K), ¬ HasFullFiber π K p.1 → ¬ HasFullFiber π K q.1 →
        ¬ (polytopeGraph (π '' K)).Adj p q)
      (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        HasCapRadiusBound π K z (Real.arcsin R_const)),
      let ℓ := {p ∈ vertSet (π '' K) | ¬ HasFullFiber π K p}.ncard
      illuminationNumber K + ℓ ≤ 8 * (vertSet (π '' K)).ncard ∧
      illuminationNumber K ≤ 2 ^ (n + 3) ∧
      (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K)) ∧
    (∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
      (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
      (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
      (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
      {b : ℕ} (hcov : HasTwoListBaseCover (π '' K) b)
      (hcap : ∀ z ∈ K.extremePoints ℝ, π z ∉ vertSet (π '' K) →
        HasCapRadiusBound π K z (Real.arcsin R_const)),
      illuminationNumber K ≤ 8 * (vertSet (π '' K)).ncard + 4 * b ∧
      (illuminationNumber K < 8 * (vertSet (π '' K)).ncard + 4 * b ∨
        (b = 0 ∧ IsAffineProductWithBox (r := 3) K (π '' K))) ∧
      (2 * (vertSet (π '' K)).ncard + b ≤ 2 * 2 ^ n →
        illuminationNumber K ≤ 2 ^ (n + 3) ∧
        (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K))) ∧
    (∀ {n : ℕ} {B : Set (Euc n)}, IsBinaryCubeTower B →
      ∃ b : ℕ, HasTwoListBaseCover B b ∧ 2 * (vertSet B).ncard + b ≤ 2 * 2 ^ n) :=
  ThreeDim.thm_closed_cap_proof

/-- **Theorem 10.2 (`thm:eight-colors`):** Point fibers with seven or eight colors.
Existence of 8 lists of 7 unit vectors (and 7 lists of sizes 7,7,7,7,7,7,6) with pairwise union
inradius strictly above `R`, plus the resulting `β_+ > arcsin R` projection bounds for 8- and
7-colorable point-vertex subgraphs. -/
theorem thm_eight_colors :
    (∃ L : Fin 8 → Finset (Euc 3),
      (∀ i, (L i).card = 7 ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 8, i ≠ j → R_const < centeredInradius (L i ∪ L j)) ∧
    (∃ L : Fin 7 → Finset (Euc 3),
      (∀ i : Fin 7, (L i).card = (if i.val = 6 then 6 else 7) ∧ ∀ u ∈ L i, ‖u‖ = 1) ∧
      ∀ i j : Fin 7, i ≠ j → R_const < centeredInradius (L i ∪ L j)) ∧
    (∃ β_plus : ℝ, Real.arcsin R_const < β_plus ∧
      ∀ {n : ℕ} (hn : 1 ≤ n) (π : Euc (n + 3) →ₗ[ℝ] Euc n) (hπ : Function.Surjective π)
        (K : Set (Euc (n + 3))) (hK : IsConvexBody K)
        (hB_body : IsConvexBody (π '' K)) (hB_poly : IsPolytope (π '' K))
        (hv : (vertSet (π '' K)).ncard ≤ 2 ^ n)
        (hfull : ∀ p ∈ vertSet (π '' K), HasFullFiber π K p → HasFiberOrthantTransversal π K p)
        (hseq : ∀ (z : ℕ → Euc (n + 3)) (z_lim : Euc (n + 3)),
          (∀ j, z j ∈ K.extremePoints ℝ ∧ π (z j) ∉ vertSet (π '' K)) →
          Tendsto z atTop (𝓝 z_lim) →
          let F := minExposedFace (π '' K) (π z_lim)
          ((∃ p ∈ vertSet (π '' K) ∩ F, 0 < fiberDim π K p) →
            limsup (fun j => capRadius π K (z j)) atTop < Real.arcsin R_const) ∧
          ((∃ p ∈ vertSet (π '' K) ∩ F, ∃ q ∈ vertSet (π '' K) ∩ F, p ≠ q) →
            (∀ p ∈ vertSet (π '' K) ∩ F, fiberDim π K p = 0) →
            limsup (fun j => capRadius π K (z j)) atTop ≤ β_plus)),
        let P_pt : Set (vertSet (π '' K)) := {p | fiberDim π K p.1 = 0}
        let G_pt := (polytopeGraph (π '' K)).induce P_pt
        let a := P_pt.ncard
        (G_pt.Colorable 8 → illuminationNumber K ≤ 2 ^ (n + 3)) ∧
        (G_pt.Colorable 7 →
          illuminationNumber K ≤ 2 ^ (n + 3) ∧
          (illuminationNumber K = 2 ^ (n + 3) ↔ IsParallelotope K) ∧
          (1 ≤ a → illuminationNumber K + (a + 6) / 7 ≤ 8 * (vertSet (π '' K)).ncard))) :=
  ThreeDim.thm_eight_colors_proof

/-- **Theorem 10.3 (`thm:quadratic`):** Quadratic law for cliques and degenerate graphs.
(a) Strict valid-choice existence and lower bound `Γ(G) ≥ R + 10^{-20} / (d + 1)^2` for
`d`-degenerate graphs.
(b) Upper bound `Γ(G) ≤ R + C / χ(G)^2`, even for constant Vandermonde assignments. -/
theorem thm_quadratic :
    (∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      HasEdge G → IsDegenerate G d →
      (∀ f : V → Fin 3 → (Euc 3 →ₗ[ℝ] ℝ), (∀ x, LinearIndependent ℝ (f x)) →
        HasStrictEdgeInradiusGain G f (R_const + (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2)) ∧
      R_const + (10 : ℝ) ^ (-20 : ℤ) / ((d : ℝ) + 1) ^ 2 ≤ gammaGraph G) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V), HasEdge G →
      gammaGraph G ≤ R_const + C / (finChromaticNumber G : ℝ) ^ 2 ∧
      gammaGraphVandermonde G ≤ R_const + C / (finChromaticNumber G : ℝ) ^ 2) :=
  ThreeDim.thm_quadratic_proof

/-- **Theorem 10.7 (`thm:matching`):** Compatible matchings, large caps, and kernels of high
dimension.
(a) For `r ≥ 2`, a compatible matching of size `m`, and `N` unit vectors with centered inradius
`> sin β`, if the unmatched vertices are independent or have transversals with edgewise inradius
`> sin β`, then `I(K) + (2^r + 1) m ≤ 2^r v + N m` (i.e., `I(K) ≤ 2^r v - (2^r + 1 - N) m`).
(b) `log N_r(β) = -r log cos β + O_β(log r)` for every fixed `β ∈ (0, π/2)`, and for
`β ∈ (0, π/3)` and `δ > 0`, sufficiently large `r` yields `I(K) < 2^{n+r}` whenever `B` has a
perfect compatible matching and `v ≤ (2 - δ) 2^n`. -/
theorem thm_matching :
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
  ThreeDim.thm_matching_proof

end HadwigerChromatic.Paper
