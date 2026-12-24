# Below a sharp mass-to-flux threshold, magnetic fields prevent gravitational collapse to a point

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/LKDSZ.BPWJV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25587373  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25576641

## Abstract

Stars form where gravity overcomes the magnetic field in interstellar gas. For sixty years this contest has been judged by a critical ratio of mass to magnetic flux, known only for thin disks, small disturbances and computed equilibria. We prove that $1/(2\pi\sqrt G)$ is the exact energy threshold in three dimensions, for clouds of every shape and disturbances of every size. The most heavily loaded field lines decide, not the mean. As long as they stay below the threshold by a fixed margin, however small, and no energy is supplied, a cloud of finite mass and energy may break up, but no part of it can collapse to a point, whatever its rotation, turbulence, shocks and cooling. This holds for every pressure law with nonnegative internal energy, and for isothermal gas under an outer pressure. In a perfect conductor the loads of the lines do not change as long as the motion is regular. Real gas slips through its field. Then the same inequality bounds from below the share of a star's gas that must have come from other field lines. For a model of the first young star, far more strongly bound than its cloud core, this bound is about one half if the core began with at most half the threshold on its lines, under further conditions stated in the text. Above the threshold an ideal thin disk at rest collapses to a point in finite time. For isothermal filaments across the field, uniform along their length and held by an outer pressure, we find the exact critical mass per length; twelve published equilibria reach 91 to 97 percent of it. The proof of the main inequality is short: the mass per flux, counted along each field line, turns the field into a rival of gravity in Thomson's variational principle.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse/tree/main/lean (the main theorems are checked with lake comparator using nanoda 0.4.32). Theorems 1–11, Propositions 1–3 and Lemmas 1 and 2 are proved in Lean, with no step of this paper assumed. Only Theorem 11 is proved from a result of others, passed as a theorem input (not formalized in Lean, and not a custom Lean axiom): the positive mass theorem with charge (Bartnik and Chruściel, J. reine angew. Math. 579, 2005, Theorem 11.9). A motion is in Lean a family of states to which mass and flux are carried, with the stated bounds for the energies; the equations of motion are not solved. Not formalized: that real gas gains no energy and that flows with shocks are Lipschitz in both directions, the link between h and the loads of the lines on a manifold, the paragraph on black holes, the existence of h for a layer and layers with an uneven load, the critical mass for equal load with its comparison with computed equilibria (Table 1, Figure 1), the numbers for stars, among them “about one half” in the abstract (Table 2), the value 4.555 of the Chandrasekhar mass, the remarks on other pressure laws, on fragmentation, on the size of a star and on the energies of the disk, the limit that leads to the medium without mass around the disk in Proposition 2, some shorter remarks that the reading guide in the repository lists, and Section 12.

Theorem numbers as in version 2 of the paper.

Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000202&version=1

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_magnetic-fields-prevent-gravitational-collapse/

## Contents

- `paper/magnetic_fields_prevent_gravitational_collapse_v2.pdf`: the paper (v2, 32 pages).
- `paper/magnetic_fields_prevent_gravitational_collapse_v2.tex`: its LaTeX source.
- `paper/figures/simulation.pdf`: the figures.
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

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
