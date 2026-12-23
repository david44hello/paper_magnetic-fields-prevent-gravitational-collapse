# Below a sharp mass-to-flux threshold, magnetic fields prevent gravitational collapse to a point

Lean 4 proofs of all numbered theorems of the paper with this title by Dave Goel ([doi:10.5281/zenodo.25576641](https://doi.org/10.5281/zenodo.25576641)). Only Theorem 11, on general relativity, uses a result of others as a hypothesis: the positive mass theorem with charge.

A cloud of gas in space is pulled together by its gravity and held apart by its magnetic field. The *mass per flux* of a field line is the mass of the gas in a thin tube around it, divided by the magnetic flux of the tube. Let $`\lambda`$ be the largest mass per flux over all field lines (essential supremum), in units of $`1/(2\pi\sqrt G)`$, let $`W \le 0`$ be the gravitational energy and $`E_{\mathrm{mag}}`$ the magnetic energy. A *loading function* is a bounded function $`h`$ with $`\operatorname{div}(hB) = 4\pi G\rho`$. For fields that are not Lipschitz, $`\lambda`$ stands for $`\operatorname{ess\,sup}|h|/\sqrt G`$.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and the theorems. It imports Mathlib only. The library in `lean/MagneticThreshold/` proves the theorems, and `lean/RegistrySolution.lean` makes them visible.

In all theorems the density $`\rho \ge 0`$ is in $`L^1 \cap L^{6/5}`$ and the field has no divergence, unless something else is said. An *outer field* means $`B = B_{\mathrm{ext}} + b`$ with $`|B_{\mathrm{ext}}| \le B_0`$ and $`b`$ square integrable, and $`E_b`$ is the energy of $`b`$.

1. **The energy inequality.**
   - **Lemma 1.** For a bounded Lipschitz field and an integrable density, loading functions exist exactly if $`\lambda`$ is finite, and then the least possible $`\operatorname{ess\,sup}|h|`$ is $`\sqrt G\lambda`$.
   - **Theorem 1.** $`|W| \le \lambda^2 E_{\mathrm{mag}}`$ for a square integrable field with a loading function, with an exact formula for the difference, and for a bounded, Lipschitz and square integrable field if the mass per flux is finite almost everywhere in the gas.
   - **Theorem 2.** $`|W| \le \lambda^2 E_b + C_\Phi`$ in an outer field, with $`C_\Phi = \sqrt{2\lambda}\,G^{3/4}B_0^{1/2}M^{3/2}`$ for a cloud of the mass $`M`$.
2. **All times.** A motion is a family of maps with positive determinant that are Lipschitz in both directions and carry mass and flux along. The kinetic and internal energies are numbers $`K, U \ge 0`$, and no energy is supplied: $`K + U + E_{\mathrm{mag}} + W \le E_0`$ at all times.
   - **Proposition 1.** Such a map keeps the infimum of $`\operatorname{ess\,sup}|h|`$ over the loading functions.
   - **Theorems 3 and 4.** If $`\lambda < 1`$, the energies are bounded, and no mass gathers in a point or on a curve of finite length as long as the motion exists. Theorem 3 is for square integrable fields, Theorem 4 for an outer field with the same bound $`B_0`$ at all times.
3. **The constant is sharp.**
   - **Theorem 5.** For every $`\lambda > 1`$ there is a smooth cloud with $`E_{\mathrm{mag}} + W < 0`$, and this energy tends to $`-\infty`$ when the cloud contracts with its field.
   - **Proposition 2.** An ideal disk of zero thickness that starts at rest collapses to a point in finite time for $`\lambda > 1`$. For $`\lambda < 1`$ its radius has a positive lower bound.
   - **Theorem 6.** A uniform field is deformed smoothly in a bounded region, and an integrable load of its lines is prescribed. The energy $`E_b + W`$ of these states is bounded below exactly if almost no line is above the threshold.
4. **Filaments (Theorem 7).** An isothermal filament lies across a magnetic field, and the load of the lines allows a finite energy, condition (10). If the outer pressure is positive and every bundle of lines that carries mass is strictly below the critical mass per length, the energy is bounded below, and no mass gathers on a line as long as this energy and the kinetic energy together stay below a constant. If one bundle is strictly above it, the energy has no lower bound.
5. **Pressure, layers and slip.**
   - **Theorem 8.** In a motion as in Theorem 4, from a bounded Lipschitz field, with $`U \ge 3\kappa\int\rho^{4/3}`$ and no condition on $`\lambda`$: the energies are bounded and no mass gathers in a point or on a curve, if $`\lambda_1^2 + q < 1`$ for some $`\lambda_1`$ in $`(0,1)`$. Here $`q = (\operatorname{ess\,sup}(1-\vartheta))^{4/3}(M_2/M_{\mathrm{Ch}})^{2/3}`$, where $`\vartheta`$ is the share of its gas that each line may keep to have at most $`\lambda_1`$ times the threshold, $`M_2`$ is the rest of the mass (the excess mass) and $`M_{\mathrm{Ch}}`$ is the largest mass that the pressure holds without a field.
   - **Proposition 3.** The same for $`U \ge \frac{\kappa}{\gamma-1}\int\rho^\gamma`$ with $`6/5 < \gamma < 4/3`$ and $`U`$ continuous in time, and a positive excess mass, if the cloud starts with $`U < U_*`$ and $`E_0 + C_1/\lambda_1 < (1 - 1/k)\,U_*`$. The barrier $`U_*`$, $`C_1`$ and $`k`$ are those of the paper.
   - **Theorem 9.** An exact energy identity for periodic layers of finite thickness with a periodic loading function $`|h| \le \sqrt G\lambda`$, where $`\lambda`$ belongs to the mean mass per flux.
   - **Theorem 10.** For gas of constant mass that slips through an outer field in any way: the bounds of Theorem 4 hold if the infimum of $`\operatorname{ess\,sup}|h|/\sqrt G`$ over the loading functions stays below a number less than 1 and the supplied energy is bounded, and at one time an inequality relates the excess mass of a star to its gravitational energy.
6. **General relativity.**
   - **Theorem 11.** Let $`M`$ be a smooth, connected, orientable three-manifold with a complete metric and one asymptotically flat end, with data that satisfy Einstein's constraint equations with an ideal magnetized fluid that is slower than light. If the densities of energy, momentum and rest mass are integrable, $`e \ge 0`$, $`e^2 \ge \rho_0^2 + p^2`$, and $`\operatorname{div}(hB) = 4\pi D`$ with $`|h| \le 1 - v_\perp`$ and $`hB`$ in $`W^{1,2}_{\mathrm{loc}}`$, then the total mass is at least the rest mass. This is proved from the positive mass theorem with charge, which is a hypothesis.
   - **Lemma 2.** The divergence identity for spinors with the field in the connection, and the lowest eigenvalue of its potential.

No equation of motion is solved, and no theorem says that a motion exists, except for the radius of the thin disk. The guide in the [`lean` folder](lean/README.md) explains the definitions, lists what is not formalized, and says where a proof takes another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`. One file contains material of another author under the same license; see `NOTICE`.
