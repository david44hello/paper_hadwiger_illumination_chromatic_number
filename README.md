# Graph Coloring Proves Hadwiger's (1957) Illumination Conjecture for New Classes of Convex Bodies

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/SZVTR.FMLKG  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25773119  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25763963

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝ^d can be illuminated by at most 2^d directions, and that only parallelotopes need all 2^d. We prove it for classes of convex bodies that have a projection onto an n-polytope B with at most 2^n vertices, where the kernel of the projection has dimension two or three. The conditions concern the fibers over the vertices of B and the outward normals over the rest of B. If the directions at each vertex of B have to do their work alone, then these normals, restricted to the kernel, may fill arcs of length less than 90° in dimension two and, if for example the fibers over the vertices are parallelepipeds, caps of radius less than arcsin(√(3/7)) in dimension three. We let the directions at neighboring vertices work together, and we determine how much is gained. In the worst case, the answer depends on the chromatic number q of the graph of B. For planar kernels there is a gain for all graphs of chromatic number q if all angles of the fibers over the vertices are larger than a critical angle. This angle is 0°, 45°, 360°/7 and 54° for q = 2, 3, 4, 5 and 60° for all q ≥ 6. For q = 4, the proof that there is no gain at the critical angle is computer-assisted. It ends with a finite search, which the paper specifies in full. For three-dimensional kernels and such parallelepipeds there is always a gain. Its worst case has order q^(-4), and for complete graphs the order is q^(-2). We also construct polytopes for which this method cannot give more, although few directions illuminate them, and we treat kernels of high dimension. The conjecture remains open in general.

## Lean 4 verification

Lean 4 source: https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/tree/main/lean (checked by Lean 4 and `nanoda`). Partial formalization: ten of the fourteen main theorems of version 1 of the paper (Theorems 1.1, 3.1, 3.2, 3.3, 3.4, 3.5, 10.1, 10.2, 10.3, and 10.7) are proved using only Lean's three standard axioms, with no custom axioms, no external literature results, and no computer checks assumed. Version 1 Theorems 1.2, 10.4, 10.5, and 10.6, as well as the version 2 additions (Part 3, Theorems 19.1 and 19.2 on four colors, and the strengthened four-color parts of Theorems 1.1(b) and 3.5(c)), are not formalized in this release. See `lean/CLAIM_MAP.tsv` and `lean/WHAT_TO_READ.md` for the theorem-by-theorem map and verification instructions.

## Contents

- `paper/hadwiger_illumination_chromatic_number_v2.pdf`: the paper (v2, 102 pages).
- `paper/hadwiger_illumination_chromatic_number_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `LICENSE`: license for the Lean 4 files and repository documentation.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:50:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 00:45:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982231** (`2026-12-30 00:58:51 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hadwiger_illumination_chromatic_number/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (32 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-30 01:31:49 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2026-12-30 01:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
