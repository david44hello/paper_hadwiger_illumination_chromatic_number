# Graph Coloring Proves Hadwiger's (1957) Illumination Conjecture for New Classes of Convex Bodies

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/SZVTR.FMLKG  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25763964  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25763963

## Abstract

Hadwiger's illumination conjecture says that the boundary of every convex body in ℝ^d can be illuminated by at most 2^d directions, and that only parallelotopes need all 2^d. We prove it for classes of convex bodies that have a projection onto an n-polytope B with at most 2^n vertices, where the kernel of the projection has dimension two or three. The conditions concern the fibers over the vertices of B and the outward normals over the rest of B. If the directions at each vertex of B have to do their work alone, then these normals, restricted to the kernel, may fill arcs of length less than 90° in dimension two and, if for example the fibers over the vertices are parallelepipeds, caps of radius less than arcsin(√(3/7)) in dimension three. We let the directions at neighboring vertices work together, and we determine how much is gained. In the worst case, the answer depends on the chromatic number q of the graph of B. For planar kernels there is a gain for all graphs of chromatic number q if all angles of the fibers over the vertices are larger than a critical angle. This angle is 0°, 45° and 54° for q = 2, 3, 5 and 60° for all q ≥ 6. For q = 4 it lies between 45° and 360°/7. For three-dimensional kernels and such parallelepipeds there is always a gain. Its worst case has order q^(-4), and for complete graphs the order is q^(-2). We also construct polytopes for which this method cannot give more, although few directions illuminate them, and we treat kernels of high dimension. The conjecture remains open in general.

## Contents

- `paper/hadwiger_illumination_chromatic_number_v1.pdf`: the paper (v1, 72 pages).
- `paper/hadwiger_illumination_chromatic_number_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:50:31 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
