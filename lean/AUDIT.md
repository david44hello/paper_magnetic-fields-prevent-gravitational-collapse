# Kernel axiom audit

Lean reported dependencies for 53 distinct declarations in 48 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 10.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `MagneticThreshold.bestLoad_attained` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.bestLoad_eq_loadRatio` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.bundle_condition_iff` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.chandrasekhar_inequality` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.disk_reflection` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.electric_field_formulas` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.excessMass_attained` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.excessMass_eq` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.excessMass_le_moved` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.exists_clifford` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.exists_flow` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.exists_innermost` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.filament_admissible` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.filament_motion` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.gravEnergy_le_hls` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.gravEnergy_le_of_rearrangement` | 49 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.gravField_facts` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.ideal_gas_condition` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.isothermal_free_energy` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.kept_part_energy` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.layer_potential_exists` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.lemma_loading` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.lemma_witten` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.lemma_witten_eigenvalue` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.lemma_witten_frame` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.maclaurin_disk_field` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.mass_bound_weak_limit` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.newtonCapacity_closedBall` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.outerConst_eq` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.polyaSzego` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.proposition_disk` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.proposition_disk_motion` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.proposition_frozen` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.proposition_soft` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.proposition_soft_barrier` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.schrodingerLichnerowiczFormula` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.sharp_ratio` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.sharp_sobolev` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_excess` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_filament_a` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_filament_b` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_gr` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_iff` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_layer` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_outer` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_outertime` | 14, 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_sharp` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_slip_a` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_slip_a_limsup` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_slip_b` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_static_identity` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_static_weighted` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `MagneticThreshold.theorem_time` | 12, 14 | `Classical.choice`, `Quot.sound`, `propext` |
