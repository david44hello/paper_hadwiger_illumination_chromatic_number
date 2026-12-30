# What to read

This folder contains a partial Lean 4 formalization (with Mathlib, Lean 4.37.1) of version 1 of *Graph Coloring Proves Hadwiger's (1957) Illumination Conjecture for New Classes of Convex Bodies*.

Ten of the fourteen main theorems of version 1 of the paper are proved completely in Lean 4 using only Lean's three standard axioms, with no custom axioms, no external literature theorems assumed, and no external computer checks assumed. Four main theorems of version 1 (Theorems 1.2, 10.4, 10.5, and 10.6) are not formalized in this release. Version 2 of the paper adds Part 3 (Theorems 19.1 and 19.2 on four colors) and strengthens the four-color parts of Theorems 1.1(b) and 3.5(c); those version 2 additions are also not formalized in this release.

The comments above the main theorems in `HadwigerChromatic/Paper/Statements.lean` summarize the main statements; the full list of hypotheses is given by the Lean statement below each comment. All other comments in the library, including file headers, are short descriptions that do not always repeat each hypothesis. What is proved is always the Lean statement below the comment.

## Where things live

- [CLAIM_MAP.tsv](CLAIM_MAP.tsv): row-by-row map of all fourteen main theorems of version 1 of the paper to their Lean declarations (or `not formalized`).
- [HadwigerChromatic/Defs.lean](HadwigerChromatic/Defs.lean): all geometric, combinatorial, and illumination definitions used in the statements (`IsConvexBody`, `IsPolytope`, `IsParallelotope`, `illuminationNumber`, `polytopeGraph`, `circularGapDeg`, `deltaBodyAngle`, `deltaOrthWidth`, `deltaChromatic`, `universalStartMeasure`, `centeredInradius`, `gammaGraph`, `IsBinaryCubeTower`, `HasCompatibleMatching`, `capCoveringNumber`, and related predicates).
- [HadwigerChromatic/Core/Witnesses.lean](HadwigerChromatic/Core/Witnesses.lean): non-vacuity and definition-agreement theorems confirming that the unit cube `[0, 1]^d` is a convex body and a parallelotope (`witness_unitCube_isConvexBody`), that `unitVecDeg θ` has norm `1` (`unitVecDeg_norm`), that `closedArcDeg` agrees with the inner-product spherical cap (`closedArcDeg_eq_inner_cap`), and that `RelIlluminates` agrees with `Illuminates` on full-dimensional convex bodies (`relIlluminates_iff_illuminates_of_isConvexBody`).
- [HadwigerChromatic/Paper/Statements.lean](HadwigerChromatic/Paper/Statements.lean): all ten proved main theorems restated as clean top-level declarations.
- [HadwigerChromatic/Paper/Assembly.lean](HadwigerChromatic/Paper/Assembly.lean): assembly of Theorem 3.5 (`thm_chromatic`) and the headline planar theorem Theorem 1.1 (`thm_main_planar`).
- [PrintAxioms.lean](PrintAxioms.lean): standalone check file printing the type and axiom dependencies of all ten proved main theorems.

## Proved main theorems (10 of 14)

- **Theorem 1.1 (`thm_main_planar`):** Sufficient angle thresholds `t_q` (`0°`, `45°`, `360°/7`, `54°`, `60°`; exact critical angles for `q = 2, 3` and `q >= 5`, with the exact four-color threshold open in version 1) for planar kernels, giving `I(K) <= 4v` and `I(K) <= 2^{n+2}` with parallelotope rigidity for `v <= 2^n` under the fiber-angle (`phi > t_q`, `phi <= 90°`) and restricted normal-arc (`90° + eta`) hypotheses of Theorem 1.1, together with sharpness obstructions for `q = 3` and every `q >= 5`.
- **Theorem 3.1 (`thm_circumference`, `Planar/Circumference.lean`):** Exact worst-case circumference law on bipartite graphs for orthant gaps, together with order `1/l` body-gap bounds and sufficient planar-kernel projection bounds.
- **Theorem 3.2 (`thm_orthant_width`, `Planar/OrthantWidth.lean`):** Positive-width orthant transversals, exact clique formula `Delta_phi(K_q)` with uniform large-`q` limit, chromatic bounds, large-`q` complete multipartite sharpness, and projection rigidity for `alpha < 90 + g / 5`.
- **Theorem 3.3 (`thm_sixty`, `Planar/Sixty.lean`):** General planar bodies above `60°`: `60°` threshold for `chi(G) >= 7`, equilateral triangle 6-colorability criterion, three-arc chromatic bounds, sharp large-`q` multipartite values, leading clique bounds (`q > 12`), `(q - 1)`-degenerate lower bounds (`q >= 2`), and projection rigidity.
- **Theorem 3.4 (`thm_measure`, `Planar/Measure.lean`):** Exact universal single-color start measure `M(phi)` on `(0, 90]`, non-attainment, uniform-gain upper bounds, triangle lower bounds on `(0, 60]`, and exact small-gain formula `4 k_body(phi) eta` on `(60, 90]`.
- **Theorem 3.5 (`thm_chromatic`, `Planar/Chromatic23.lean`, `Planar/Chromatic456.lean`, `Paper/Assembly.lean`):** Exact chromatic phase transitions for `q = 2, 3, 5, 6`, positive gain above `360°/7` for `q = 4`, and compatible matching savings and parallelotope rigidity for `q = 2, 3, 4, 5` (six-color projection rigidity is proved in Theorem 3.3).
- **Theorem 10.1 (`thm_closed_cap`, `ThreeDim/ClosedCap.lean`, `ThreeDim/ClosedCapTower.lean`):** Regular hexagonal bipyramid rotation transversality and inradius `R = sqrt(3/7)`, closed-cap projection rigidity (assuming every full-dimensional vertex fiber is orthant-transversal, with independent lower-rank vertices), two-list base cover bounds, and existence of a two-list base cover with `2v + b <= 2 * 2^n` for every binary-cube tower.
- **Theorem 10.2 (`thm_eight_colors`, `ThreeDim/EightColors.lean`):** Explicit 8-color and 7-color spherical families of 7-element (and 6-element) lists with pairwise union inradius strictly above `R`, and the resulting enlarged-cap bounds for 8- and 7-colorable point-fiber subgraphs under Theorem 10.2's orthant-transversal full-fiber and limiting-face cap hypotheses (with the strict limit `< arcsin R` on faces containing a positive-dimensional fiber and `<= beta_+` on pure point-fiber faces).
- **Theorem 10.3 (`thm_quadratic`, `ThreeDim/Quadratic.lean`):** Quadratic law `Gamma(G) >= R + 10^(-20) / (d + 1)^2` for `d`-degenerate finite simple graphs with at least one edge, and `Gamma(G) <= R + C / chi(G)^2` (including constant Vandermonde assignments) for finite simple graphs with at least one edge.
- **Theorem 10.7 (`thm_matching`, `ThreeDim/Matching.lean`):** Compatible matching illumination savings in arbitrary kernel dimension `r >= 2` (under Theorem 10.7's fiber, cap, and unmatched-vertex hypotheses), asymptotic log cap covering number `-r log cos(beta) + O_beta(log r)`, and strict Hadwiger inequality `I(K) < 2^{n+r}` for sufficiently large `r` under Theorem 10.7(b)'s cap (`0 < beta < pi/3`), full orthant-transversal fiber, perfect compatible matching, and size (`v <= (2 - delta) 2^n`, `delta > 0`) hypotheses.

## Supporting foundation modules

- `HadwigerChromatic/Core/Basic.lean`: illumination, outward supporting functionals, antipodality, and extreme-point/vertex lemmas.
- `HadwigerChromatic/Core/Parallelotope.lean`: unit cube, affine invariance, and parallelotope illumination characterizations.
- `HadwigerChromatic/Core/FiberTilt.lean` and `HadwigerChromatic/Core/FiberTiltBridge.lean`: support-function and polytope-edge lemmas, and the fiber-tilt illumination lift from full vertex fibers, serving lists, and a uniform positive edge margin to ambient illumination of `K`.
- `HadwigerChromatic/Core/DanzerGrunbaum.lean`: Danzer–Grünbaum equality characterization (`2^d` pairwise antipodal boundary points force a parallelotope) proved from scratch in Lean, orthant-transversal characterizations, missing-corner savings, and affine-product-with-box rigidity.
- `HadwigerChromatic/Core/PlanarCross.lean`: illumination by arbitrarily small perturbations of an orthogonal cross for arbitrary planar convex bodies (and Levi's planar illumination bound).
- `HadwigerChromatic/Planar/KForcing.lean`: planar `k`-forcing (for `q >= 2`, `q > 1080 / epsilon_0` under the cross-exclusion hypothesis) and circular arc covering machinery.

## Not formalized in this release

- **Theorem 1.2 (`thm:main-three`):** Introductory three-dimensional headline theorem (combines Theorems 10.3, 10.4, and 10.6).
- **Theorem 10.4 (`thm:fourth-power`):** Log-free fourth-power chromatic law `inf_{chi(G)=q} Gamma(G) = R + Theta(q^(-4))`.
- **Theorem 10.5 (`thm:realizations`):** Sharp centrally symmetric polytope realizations with `Gamma(G_B) = R + Theta(n^(-4))` and short ambient illumination `I(B) <= I(K) <= 9 I(B)`.
- **Theorem 10.6 (`thm:rigidity`):** Enlarged-cap parallelotope rigidity for varying frames, arbitrary lower-rank fibers, and binary-cube towers.
- **Version 2 additions:** Part 3 (Theorems 19.1 and 19.2 on four colors) and the strengthened four-color parts of Theorems 1.1(b) and 3.5(c) in version 2 of the paper are not formalized in this release.

## How this release was checked

The complete library builds cleanly with Lean 4.37.1 (`lake build`), with zero open proofs and zero custom axioms across all source files. Running `lake env lean PrintAxioms.lean` confirms that all ten proved main theorems depend only on Lean's three standard axioms. Each of the ten proved main theorems was also exported and checked independently with both the toolchain-bundled `nanoda` (0.4.31) and standalone `nanoda` (0.4.32) — two runs of one independent proof checker implementation.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
