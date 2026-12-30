# The Nakano–Nakamura (1978) Magnetic Threshold Against Gravitational Collapse to a Point Holds for Every Cloud Shape

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/LKDSZ.BPWJV  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25790367  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25576641  
**Hexagon Math:** https://hexagonmath.org/2612.07016

## Abstract

Stars form only where gravity overcomes the magnetic field that threads interstellar gas. For seventy years this contest has been judged by the ratio of mass to magnetic flux, but a critical value was proved only for thin disks with the same ratio on every field line and for small disturbances of flat layers. We prove that $1/(2\pi\sqrt G)$, with Newton's constant $G$ and in Gaussian units, is the threshold for three-dimensional clouds of every shape and disturbances of every size, if it is applied to each field line and not to the average over the cloud. Below it, as long as mass and flux move together and no energy is supplied, a cloud may break up, but no part of it can collapse to a point. This holds for every gas with nonnegative internal energy, and for isothermal gas under an external pressure. Above it, a cold disk of zero thickness does collapse. For isothermal filaments across the field we find the exact critical mass per length. The proof of the main inequality is short and rests on Thomson's principle of electrostatics.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32).
Palomar registry entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000202&version=1

Theorems 1–11, Propositions 1–3 and Lemmas 1 and 2 are proved in Lean, with no step of this paper assumed. Only Theorem 11 is proved from one cited theorem of others, passed as a theorem input (not formalized in Lean, and not a custom Lean axiom): the positive mass theorem with charge (Bartnik and Chruściel, J. reine angew. Math. 579, 2005, Theorem 11.9). A motion is in Lean a family of states to which mass and flux are carried, with the stated bounds for the energies; the equations of motion are not solved.

New in version 3 of the paper and not formalized: Corollary 1 (clouds at the threshold), Proposition 4 (for gas at rest the constant in general relativity is the best possible), the remark after Theorem 1 that its inequality is strict, and the lower bound for filaments without pressure at the end of Appendix C. Conjecture 1 is open.

Also not formalized: that real gas gains no energy and that flows with shocks are Lipschitz in both directions, the link between h and the loads of the lines on a manifold, the paragraph on black holes, the existence of h for a layer and layers with an uneven load, that the energy W of a flat thin sheet is 0, the critical mass for equal load and the comparison with computed equilibria and fits (Table 2, Figure 2), the numbers for stars, among them "at least about one half" in the introduction (Table 1), the value 4.555 of the Chandrasekhar mass, the remarks on other pressure laws, on fragmentation, on the size of a star and on the energies of the disk, the limit that leads to the medium without mass around the disk in Proposition 2, some shorter remarks that the reading guide in the repository lists, and the simulations (Figure 4, Appendix G).

Theorem numbers as in version 3 of the paper; those of versions 1 and 2 are the same. The reading guide in lean/ counts equations, tables, figures and sections as in version 1.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_magnetic-fields-prevent-gravitational-collapse/

## Contents

- `paper/magnetic_fields_prevent_gravitational_collapse_v3.pdf`: the paper (v3, 43 pages).
- `paper/magnetic_fields_prevent_gravitational_collapse_v3.tex`: its LaTeX source.
- `paper/figures/fig_front_energy.pdf, paper/figures/fig_front_filaments.pdf, paper/figures/fig_idea.pdf, paper/figures/simulation.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 18:05:43 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981335** (`2026-12-23 18:27:53 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 05:42:11 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981402** (`2026-12-24 06:27:04 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 12:15:07 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982305** (`2026-12-30 12:19:26 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
