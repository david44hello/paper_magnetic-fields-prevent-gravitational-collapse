# Below a sharp mass-to-flux threshold, magnetic fields prevent gravitational collapse to a point: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_magnetic-fields-prevent-gravitational-collapse).

This folder proves the numbered theorems of the paper in Lean 4: Theorems 1 to 11, Propositions 1 to 3 and Lemmas 1 and 2. They compare the gravitational energy of a cloud of gas with the energy of its magnetic field. The threshold is the mass per flux `1 / (2π√G)`, counted along each field line.

One result of others is a hypothesis: the positive mass theorem with charge, in Theorem 11. All other theorems rest on Lean's axioms alone. The theorem of Pólya and Szegő, the Sobolev inequality in three dimensions with its sharp constant (both for Lipschitz functions `≥ 0` with compact support) and the formula of Schrödinger and Lichnerowicz, which the paper takes from the literature, are proved here. That no better constant exists is not proved.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the definitions and the places where a proof takes another route than the paper, and lists what is not formalized.

`RegistryChallenge.lean` is the one file with open proofs. It states the compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 53 distinct declarations across 48 mapped rows (10 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

The library has 109 files with about 36,000 lines. The first build takes about five minutes on 24 processors.

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the compared theorems, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE. One file contains material of another author, see `NOTICE` in the main folder.
