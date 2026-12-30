<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda.**

Partial formalization: ten of the fourteen main theorems of version 1 of the paper (Theorems 1.1, 3.1, 3.2, 3.3, 3.4, 3.5, 10.1, 10.2, 10.3, and 10.7) are proved using only Lean's three standard axioms, with no external results assumed; Theorems 1.2, 10.4, 10.5, and 10.6 (as well as version 2 additions) are not formalized in this release.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | every proof in this release compiles with zero open proofs and zero custom axioms | passed |
| nanoda | an independent proof checker, run on the exported declarations of all ten proved theorems | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hadwiger_illumination_chromatic_number/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Graph Coloring Proves Hadwiger's (1957) Illumination Conjecture for New Classes of Convex Bodies

Theorem numbers as in version 1 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number).

## What is proved and what is not formalized

This partial formalization proves ten of the fourteen main theorems of version 1 of the paper directly in Lean 4 with Mathlib, using only Lean's three standard axioms and with no external literature results or computer checks assumed:

- **Section 1 (Planar headline theorem):** Theorem 1.1 (`thm_main_planar`), giving projection and parallelotope rigidity bounds for every chromatic number `q >= 2` above the sufficient angle thresholds `t_q` (`0°`, `45°`, `360°/7`, `54°`, `60°`; exact for `q = 2, 3` and `q >= 5`, with the exact four-color threshold open in version 1) under the fiber-angle (`phi > t_q`, `phi <= 90°`) and restricted normal-arc (`90° + eta`) hypotheses of Theorem 1.1, together with sharpness for `q = 3` and `q >= 5`.
- **Part I (Planar kernels — complete):** Theorem 3.1 (`thm_circumference`), Theorem 3.2 (`thm_orthant_width`), Theorem 3.3 (`thm_sixty`), Theorem 3.4 (`thm_measure`), and Theorem 3.5 (`thm_chromatic`).
- **Part II (Three-dimensional and higher-dimensional kernels — partial):** Theorem 10.1 (`thm_closed_cap`, all three parts including binary-cube towers), Theorem 10.2 (`thm_eight_colors`), Theorem 10.3 (`thm_quadratic`), and Theorem 10.7 (`thm_matching`).

**Not formalized in this release:**

- Theorem 1.2 (three-dimensional fourth-power headline theorem),
- Theorem 10.4 (fourth-power chromatic law),
- Theorem 10.5 (sharp polytope realizations and short ambient illumination), and
- Theorem 10.6 (enlarged-cap parallelotope rigidity for varying frames, lower ranks, and binary towers).

Version 2 of the paper adds Part 3 (Theorems 19.1 and 19.2 on four colors) and strengthens the four-color parts of Theorems 1.1(b) and 3.5(c); those version 2 additions are not formalized in this release.

All fourteen main theorems and their exact status are mapped in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). A detailed guide to the definitions, proof modules, and checks is in [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

1. Install Lean's toolchain manager `elan`: <https://lean-lang.org/install/>.
2. In this folder, run

       bash scripts/check.sh

   It builds the entire Lean library, scans all source files for forbidden tokens and custom axiom declarations, checks the axiom dependencies of all ten proved main theorems via `PrintAxioms.lean`, and prints:

       PASS: Build, source scan, and axiom check for all 10 proved main theorems.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
