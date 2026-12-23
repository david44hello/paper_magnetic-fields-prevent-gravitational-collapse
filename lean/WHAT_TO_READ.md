# What to read

## The short way

1. `MagneticThreshold/Paper/Main.lean` holds the compared theorems, in the order of the paper.
2. `MagneticThreshold/Defs/Main.lean` holds every definition that these theorems use.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED` or `NOT FORMALIZED`) and a note on its form.

`MagneticThreshold/Paper/Further.lean` holds statements of the paper without a number, and statements that show that the definitions mean what they should. The proofs are in `MagneticThreshold/Proofs/`. All numbers are those of version 1 of the paper, and equations are counted through the whole paper, from (1) to (18).

The comments above the compared theorems name all hypotheses. Only that an outer field is measurable is not repeated there, because it follows from the others. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis, for example `0 < G`, a test function or a density in `L¹ ∩ L^(6/5)`. What is proved is the Lean statement below the comment.

## What is proved

| Paper | Lean |
| --- | --- |
| Lemma 1 | `lemma_loading` |
| Theorem 1, (5) and (6) | `theorem_static_weighted`, `theorem_static_identity` |
| Theorem 2 | `theorem_outer` |
| Proposition 1 | `proposition_frozen` |
| Theorem 3, and the consequence that no mass gathers in a point or on a curve | `theorem_time`, `newtonCapacity_closedBall` |
| Theorem 4 | `theorem_outertime` |
| Theorem 5 | `theorem_sharp` |
| Proposition 2 | `proposition_disk`, `proposition_disk_motion` |
| Theorem 6 | `theorem_iff` |
| Theorem 7, and the condition (10) on the load | `theorem_filament_a`, `theorem_filament_b`, `filament_admissible` |
| Theorem 8, and the inequality (14) | `theorem_excess`, `chandrasekhar_inequality` |
| Proposition 3 | `proposition_soft`, `proposition_soft_barrier` |
| Theorem 9 | `theorem_layer`, `layer_potential_exists` |
| Theorem 10 | `theorem_slip_a`, `theorem_slip_a_limsup`, `theorem_slip_b` |
| Theorem 11 | `theorem_gr` |
| Lemma 2 | `lemma_witten_frame`, `lemma_witten_eigenvalue` |

**What a motion is.** A motion is in Lean a family of states, one for each time of a set of times. Each state comes from the first one by a map with positive determinant that is Lipschitz in both directions and carries mass and flux along. The kinetic and the internal energy enter as numbers `K t` and `U t` with the inequalities that the theorem names. No equation of motion is solved, and no theorem says that a motion exists. The one exception is the thin disk, where `proposition_disk_motion` treats the equation `a'' = -k / a²` for the radius. Its first part says that all parts of the disk move with the force of `proposition_disk` exactly if this equation holds. The medium around the disk has no mass, and the limit that leads to it is not treated in Lean.

## A result of others that is a hypothesis

| Hypothesis | Source | Used by |
| --- | --- | --- |
| `ChargedPositiveMass`, the positive mass theorem with charge | R. A. Bartnik and P. T. Chruściel, *Boundary value problems for Dirac-type equations*, J. reine angew. Math. 579 (2005), 13–73, Theorem 11.9 | Theorem 11 (`theorem_gr`) |

It is stated for one end, with the field `E = F` and without a magnetic field. Its condition on the densities is stronger than the printed one, so the hypothesis says no more than the source. No other compared theorem has such a hypothesis.

Results from the literature that the paper uses and that are proved here:

| Result | Lean |
| --- | --- |
| The theorem of Pólya and Szegő for Lipschitz functions with compact support | `polyaSzego` |
| Rearranged gas has a gravitational energy of at least the same size, `W(σ) ≤ W(ρ) ≤ 0` (in the paper from Riesz's inequality) | `gravEnergy_le_of_rearrangement` |
| The bound of the gravitational energy with the constant 1.148, from the sharp Sobolev inequality (in the paper from the inequality of Hardy, Littlewood and Sobolev) | `gravEnergy_le_hls`, `sharp_sobolev` |
| The formula of Schrödinger and Lichnerowicz in three dimensions | `schrodingerLichnerowiczFormula` |
| The field in the plane of the thin disk | `maclaurin_disk_field` |

## What is not formalized

1. That flows with shocks are Lipschitz in both directions (Section 4), and that `U` is continuous in such flows (after Proposition 3).
2. The energy balance of real gas: that viscosity, cooling, shocks and the slip between gas and field do not raise the energy (Sections 4 and 10). In Lean it is a hypothesis on `K`, `U` and the energies.
3. The bound inside every equipotential surface, the example of a zero of the field with a finite integral in (5), and the total mass as a flux through large spheres (Section 3).
4. The remarks of Section 4 on the size of a star and on fragmentation. The bounds of Theorem 3 for a disk of zero thickness (after Proposition 2), and the energies of the disk.
5. The growth of the internal energy of the contracted states for other pressure laws (after Theorems 5 and 6).
6. The critical mass (13) for equal load, the 12 computed equilibria, Table 1 and Figure 1.
7. The value 4.555 of the Chandrasekhar mass, the condition for equal mass per flux and the numbers after Theorem 8, and the cases `γ ≤ 6/5` and `γ > 4/3`.
8. That a layer has a loading function, and the bound for a layer with an uneven load (Section 9).
9. The numbers for a star in Section 10 and Table 2. Lean proves the inequality (15) and, for a bounded Lipschitz field, that the gas from other lines is at least the excess mass if the gas on its first lines loads almost no line above `λ₁ μ_c` (`excessMass_le_moved`). The value "about one half" of the abstract is computed from (15) without its last term, for a polytrope of index 3/2, not in Lean.
10. In general relativity: that the lines of the field give a function `h` as in Theorem 11, the paragraph on black holes, and the motion of the data in time.
11. All estimates in physical units and the simulations (Section 12).

## How the statements express the paper

- **Space and energies.** `E3` is Euclidean space and `E2` the plane. `gravField G ρ` is the gravitational field, given by its integral, `gravEnergy G ρ` is `W = -(8πG)⁻¹ ∫ |g|²`, and `magEnergy B` is `(8π)⁻¹ ∫ |B|²`. `IsDensity ρ` says `0 ≤ ρ ∈ L¹ ∩ L^(6/5)`. For such densities `gravField_facts` proves that the field is square integrable, that it is minus the weak gradient of the potential and has the weak divergence `-4πGρ`, and that `W` is half the integral of the density against the potential.
- **Lines and loads.** `IsRegularField B` is a bounded Lipschitz field without divergence. Its flow exists, is unique and preserves volume (`exists_flow`). `massPerFlux ρ Ψ x` is `μ(x)`, with values in `[0, ∞]`, and `loadRatio G ρ Ψ` is `λ`. The identity (6) and Theorems 2 to 4 start from a loading function `h`. There `λ` is given by `esssup |h| = √G λ`, as in the paper. For a regular field and an integrable density, the infimum `bestLoad` of these `λ` equals `loadRatio`, also if both are `∞` (`bestLoad_eq_loadRatio`).
- **Divergence** is meant in the weak sense, against smooth functions with compact support (`HasWeakDiv`).
- **Times.** `I` is any set of times in Theorems 3, 4, 8 and 10, for example `[0, T)`. In Proposition 3 it is an interval that contains 0. `K` and `U` are functions of time, and the theorems use only the inequalities in the statement and, in Proposition 3, that `U` is continuous.
- **No gathering.** `NoGathering I ρ`: for every `m > 0` there is a radius `r` such that at no time of `I` a ball of radius `r` holds the mass `m`, and for every curve of finite length there is an `r` such that at no time the points within the distance `r` of the curve hold the mass `m`.
- **The capacity** `newtonCapacity` is the variational one, `(4π)⁻¹` times the infimum of `∫ |∇φ|²` over test functions `φ ≥ 0` with `φ ≥ 1` on the set. For a ball with a radius `R > 0` it is `R`.
- **The class of Theorem 6.** `InLoadClass B₀ m ρ B` uses smooth maps with smooth inverse that are the identity outside a bounded set. The load `m ξ` is prescribed for almost every line.
- **Filaments.** `IsFilament` lists what the paper asks of a state: the field is the image of the uniform field under a map that is Lipschitz in both directions, `b` is square integrable, and the area, the thermal energy and the gravitational energy are finite. A line is labelled by its value of the flux function. `ρs` and `ls` are the units under the logarithms. Theorem 7 (a) is stated for all states with the given load, so it needs no motion that connects them. `filament_motion` shows that a motion that carries mass and flux along keeps the load.
- **Excess mass.** `keptShare` is `ϑ`, and `chandraMass` is `M_Ch`, the supremum of a set of masses. `chandrasekhar_inequality` shows that this set has a largest element and that it is positive, so the quotient `M₂ / M_Ch` in Theorem 8 has its usual meaning.
- **Layers.** The gas of a layer lies between two planes (`IsLayer`). `IsLayerPotential` describes the periodic potential of `ρ - ρ̄` with mean zero on almost every plane. `layer_potential_exists` proves that it exists and is unique up to null sets.
- **Slip.** `bestLoad` is `λ(t)`, an infimum over loading functions, and `∞` if there is none. `excessMass` is the least mass that has to be taken away. The first is attained if there is a loading function (`bestLoad_attained`), the second for every density of the paper in a locally integrable field if `λ₁ > 0` (`excessMass_attained`), and for a regular field `excessMass` is `∫ (1 - ϑ) ρ_A` (`excessMass_eq`). `IsRearrangement ρ σ` leaves the value of `σ` at the centre free, because the density may be unbounded there. `exists_innermost` proves that the rearrangement `σ` and the set `S` of Theorem 10 (b) exist. `S` is a closed ball or, if it has to hold the whole mass, the whole space.
- **General relativity.** The metric and `K` have weak derivatives in every chart, as the paper asks. `SatisfiesConstraints` is the constraint equations almost everywhere in every chart, with the Ricci tensor written out in the derivatives of the metric. `IsFlatEnd` is the one asymptotically flat end with (16). The total energy, momentum and charge are fluxes through large spheres, in the mean over the radii between `r` and `2r`. The theorem says that the energy and the momentum exist. The conditions `div B = 0` and `ρ₀ ≥ 0` of the paper are not needed and not asked for.
- **Lemma 2** is stated on an open set of a chart, for an orthonormal frame with the coefficients of its Levi-Civita connection. `frameScalar` is the scalar curvature in these coefficients, and `spinConn` is the spin connection. Clifford matrices as in the paper exist (`exists_clifford`).
- **Values that Lean fills in.** Lean gives the value 0 to the integral of a function that is not integrable, to the supremum of an unbounded set of real numbers, to the infimum of an empty one and to a quotient of real numbers by 0. The hypotheses exclude this where it matters: densities and fields are integrable in the sense that the energies need, the density `ρ^(4/3)` or `ρ^γ` is assumed to be integrable where the internal energy is compared with it, the integrals in the identity (6) of Theorem 1 and in Theorem 9 converge, and the masses per flux and the integral in (5) have values in `[0, ∞]`, so they always exist and can be infinite.

## The structure of the proofs

1. **The potential** (`GravWeak`, `DirichletBasic`, `GravDirichlet`, `Energy`). The gravitational potential is a limit of test functions in `L⁶` whose gradients converge in `L²`. This class (`HasDirichletGrad`) carries the proofs of Theorems 1 to 4, 8 and 10.
2. **Lines** (`Flow`, `Loading`, `ExcessFormula`, `Frozen`). The flow and its volume, the loading function and its transport.
3. **Theorems 1 to 4** (`Static`, `Outer`, `LevelSet`, `Motion`, `CapacityBall`, `NoGather`).
4. **Rearrangement** (`Polar`, `PolarLip`, `PolarVol`, `PolarEnergy`, `ClassLimit`, `ClassMin`, `PolyaSzego`, `HardyLittlewood`, `RearrangedEnergy`, `SharpSobolev`).
5. **Theorems 5 and 6 and the disk** (`DiscField`, `DiscLoad`, `Sharp`, the files `Squeeze...`, `Iff`, `DiskStatic`, `DiskPot`, `DiskFlux`, `Maclaurin`, `DiskMotion`).
6. **Theorem 7** (the files `Fil...`).
7. **Theorems 8 to 10 and Proposition 3** (`Chandra`, `Pressure`, the files `Layer...`, `Slip`, `SlipA`, `SlipB`).
8. **Theorem 11 and Lemma 2** (`RelAlgebra`, `RelCharge`, `WittenIdentity`, `WittenEigenvalue`, `Lichnerowicz`, `WittenFrame`).

## Where a proof takes another route

In these places other steps replace those of the paper. The theorems are the same.

- **Theorems 5 and 6.** The field of a smoothed thin disk is written in closed form, with `t = a + √(z² + ε²)` in place of the distance from the plane. The potential `1 / √(x² + y² + t²)` serves as a trial potential for a lower bound of `|W|`.
- **Theorem 7 (b).** The same in the plane, with the flux function `arctan (x₁ / t)`.
- **The flow preserves volume.** The integral `∫ φ ∘ Ψ_s` has the derivative 0. This is tested with Lipschitz functions, and the field is not smoothed.
- **Weak limits.** Where the paper takes a weak limit of loading functions, the parallelogram identity in a weighted `L²` space gives a limit almost everywhere.
- **The theorem of Pólya and Szegő.** Reflections at planes (polarization) do not raise the Dirichlet integral. Among all functions with the same level volumes, the same Lipschitz constant and no larger Dirichlet integral, the one with the smallest `∫ f |x|²` is the rearrangement.
- **Theorem 10 (b).** Riesz's inequality is not used. The bound for rearranged gas follows from the theorem of Pólya and Szegő, the inequality of Hardy and Littlewood and a trial potential. That a density that decreases outwards has a potential that decreases outwards comes from a reflection, and not from Newton's theorem on shells.
- **The constant 1.148** (Proposition 3). It is the sharp constant 1.1470... rounded up. It comes from the sharp Sobolev inequality, by the theorem of Pólya and Szegő and an inequality for functions on the half-line.
- **The field in the plane of the disk** (Proposition 2). The potential there is a polynomial of degree 2 in the distance from the centre, and the field is continuous up to the plane. No limit of spheroids is used.

## Files from other sources

- `Proofs/LayerMollify.lean`: the namespace `Mollify` (sections 1 to 4), on the convergence of mollifications in `L²`, is adapted from the file `Mollify.lean` of [steklov-paper1-palomar](https://github.com/ikozyrev3/steklov-paper1-palomar) by Igor Kozyrev, commit `e864f6c`, Apache License 2.0.
- `MaxwellCapacity/`: five files with estimates for the Newtonian potential from the Lean library of another paper of the author, [paper_inversive-distance-maxwell-capacity](https://github.com/david44hello/paper_inversive-distance-maxwell-capacity). They are unchanged, so the theorem numbers in their comments are those of that paper.

The compared theorems use none of these files in their statements: `RegistryChallenge.lean` imports Mathlib only.

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the theorems from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the axioms of the compared theorems.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Main.lean` and `Defs/Main.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
