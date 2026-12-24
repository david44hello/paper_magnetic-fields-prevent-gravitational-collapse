-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagneticThreshold.Paper.Main

/-! # Further statements of the paper -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

open scoped Manifold Matrix

/-- For `G > 0`, a regular field with its flow and an integrable density `ρ ≥ 0`, `bestLoad`, the infimum of `esssup |h| / √G` over the loading functions (`∞` if
there is none), is the largest mass per flux of the lines (essential supremum) in units of `μ_c`. -/
theorem bestLoad_eq_loadRatio {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x)
    (hρ : Integrable ρ) : bestLoad G ρ B = loadRatio G ρ Ψ :=
  prove_bestLoad_eq_loadRatio hG hB hΨ hρ₀ hρ

/-- The flow of a regular field exists for all times. It is unique, and it preserves volume. -/
theorem exists_flow {B : E3 → E3} (hB : IsRegularField B) :
    ∃ Ψ : ℝ → E3 → E3, IsFlow B Ψ ∧ (∀ Ψ' : ℝ → E3 → E3, IsFlow B Ψ' → Ψ' = Ψ) ∧ ∀ s, MeasurePreserving (Ψ s) volume volume := by
  obtain ⟨Ψ, h₁, h₂, h₃, -⟩ := flow_facts hB
  exact ⟨Ψ, h₁, h₂, h₃⟩

/-- For `G > 0` and a density of the paper the gravitational field is square integrable, it is minus the weak gradient of the potential, its weak divergence is
`-4 π G ρ`, and the energy is also half the integral of the density against the potential. -/
theorem gravField_facts {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    MemLp (gravField G ρ) 2 volume ∧ LocallyIntegrable (gravPotential G ρ) ∧
    (∀ φ : E3 → ℝ, IsTest φ → ∀ v : E3,
      ∫ x, gravPotential G ρ x * fderiv ℝ φ x v = ∫ x, ⟪gravField G ρ x, v⟫ * φ x) ∧
    HasWeakDiv (gravField G ρ) (fun x => -(4 * Real.pi * G) * ρ x) ∧
    Integrable (fun x => ρ x * gravPotential G ρ x) ∧ gravEnergy G ρ = 1 / 2 * ∫ x, ρ x * gravPotential G ρ x := by
  obtain ⟨h₁, h₂⟩ := grav_energy_pairing G hρ.integrable hρ.memLp
  refine ⟨gravField_memLp G hρ.integrable hρ.memLp, (grav_integrable G hρ.integrable).2.2.1, fun φ hφ v => gravPotential_weakGrad G hρ.integrable hφ v,
    gravField_weakDiv G hρ.integrable, h₁, ?_⟩
  have h₃ : ∫ x, ρ x * -gravPotential G ρ x = -∫ x, ρ x * gravPotential G ρ x := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp)
  rw [gravEnergy, h₂, h₃]
  have := Real.pi_pos
  field_simp
  ring

/-- For `G, λ, B₀, M > 0` the constant of Theorem 2 is `2 G M² / R_Φ`, where a uniform field `B₀` carries the mass `M` at the ratio `λ μ_c` through a disk of radius
`R_Φ`. -/
theorem outerConst_eq {G lam B₀ M : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hB₀ : 0 < B₀) (hM : 0 < M) :
    outerConst G lam B₀ M = 2 * G * M ^ 2 / √(2 * √G * M / (lam * B₀)) ∧
      Real.pi * √(2 * √G * M / (lam * B₀)) ^ 2 * B₀ = M / (lam * muCrit G) :=
  prove_outerConst_eq hG hlam hB₀ hM

/-- Section 4, irregular motions. If densities of the paper have a mass of at most `C √R` in every closed ball of radius `R > 0`, with one number `C`, and converge
weakly, against continuous functions with compact support, to a locally finite measure, then the measure has the same bound. -/
theorem mass_bound_weak_limit {C : ℝ} {ρ : ℕ → E3 → ℝ} (hρ : ∀ n, IsDensity (ρ n))
    (hC : ∀ n, ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ n y ≤ C * √R) {ν : Measure E3} [IsLocallyFiniteMeasure ν]
    (hlim : ∀ φ : E3 → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ x, ρ n x * φ x) atTop (𝓝 (∫ x, φ x ∂ν))) :
    ∀ (x : E3) (R : ℝ), 0 < R → ν.real (Metric.closedBall x R) ≤ C * √R :=
  prove_mass_bound_weak_limit hρ hC hlim

/-- Isothermal gas with the speed of sound `c > 0` under an outer pressure `P_e > 0`. Let `ρ ≥ 0` be integrable, let the volume where `ρ > 0` be finite, and let
`ρ ln (ρ / ρ_e)` be integrable, where `ρ_e = P_e / c²`. Then the free energy, measured from gas with the density `ρ_e` at the surface, is at least `c² M`, so it may
take the place of the internal energy in Theorems 3 and 4. -/
theorem isothermal_free_energy {c Pe : ℝ} (hc : 0 < c) (hPe : 0 < Pe) {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    (hlog : Integrable fun x => ρ x * Real.log (ρ x / (Pe / c ^ 2))) (hV : volume {x | 0 < ρ x} < ⊤) :
    c ^ 2 * (∫ x, ρ x) * Real.log ((∫ x, ρ x) / (Pe / c ^ 2 * volume.real {x | 0 < ρ x})) + Pe * volume.real {x | 0 < ρ x} ≤
        c ^ 2 * (∫ x, ρ x * Real.log (ρ x / (Pe / c ^ 2))) + Pe * volume.real {x | 0 < ρ x} ∧
      c ^ 2 * (∫ x, ρ x) ≤
        c ^ 2 * (∫ x, ρ x) * Real.log ((∫ x, ρ x) / (Pe / c ^ 2 * volume.real {x | 0 < ρ x})) + Pe * volume.real {x | 0 < ρ x} :=
  prove_isothermal hc hPe hρ₀ hρ hlog hV

/-- The factor `λ²` of Theorems 1 and 2 cannot be improved for any `λ > 0`: there are smooth clouds with compact support in smooth, bounded, Lipschitz, square
integrable fields without divergence, with the largest mass per flux (essential supremum) `λ μ_c`, for which `|W| / E_mag` is as close to `λ²` as we like. -/
theorem sharp_ratio {G lam ε : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hε : 0 < ε) :
    ∃ (ρ : E3 → ℝ) (B : E3 → E3) (Ψ : ℝ → E3 → E3), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ContDiff ℝ ∞ B ∧ IsRegularField B ∧ MemLp B 2 volume ∧ IsFlow B Ψ ∧ loadRatio G ρ Ψ = ENNReal.ofReal lam ∧
      0 < magEnergy B ∧ (lam ^ 2 - ε) * magEnergy B ≤ |gravEnergy G ρ| :=
  prove_sharp_ratio hG hlam hε

/-- A number that Proposition 3 allows: for `G, λ₁ > 0` and a cloud in an outer field that has moved as there, `|W (ϑ ρ)| ≤ λ₁² E_b + C₁` with
`C₁ = √(2 λ₁) G^(3/4) B₀^(1/2) M^(3/2)`. -/
theorem kept_part_energy {G lam₁ B₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 < lam₁) (hB₀ : 0 ≤ B₀)
    {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : E3 → E3} {ρ θ : E3 → ℝ} {Bext b : E3 → E3} (hX : IsDeformation X Y)
    (hd : CarriesDensity X ρ₀ ρ) (hf : CarriesField X F₀ fun x => Bext x + b x) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hθ : ∀ᵐ a, θ (X a) = keptShare G lam₁ ρ₀ Ψ a) (hρ : IsDensity ρ)
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) :
    |gravEnergy G fun x => θ x * ρ x| ≤ lam₁ ^ 2 * magEnergy b + outerConst G lam₁ B₀ (∫ x, ρ₀ x) :=
  prove_kept_part_energy hG hlam₀ hB₀ hX hd hf hρ₀ hF₀ hΨ hθ hρ hmeas hext hb hdiv

/-- For `G, λ₁ > 0`, a regular field with its flow and a density of the paper, the excess mass is attained by leaving on each line at most `λ₁ μ_c`. -/
theorem excessMass_eq {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3}
    (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    excessMass G lam₁ ρ B = ∫ x, (1 - keptShare G lam₁ ρ Ψ x) * ρ x :=
  prove_excessMass_eq hG hlam hB hΨ hρ

/-- For `G, λ₁ > 0`, a locally integrable field and a density of the paper, the excess mass is attained: a part of the gas with a loading function within the bound
has exactly the mass that is left. -/
theorem excessMass_attained {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : LocallyIntegrable B) {ρ : E3 → ℝ}
    (hρ : IsDensity ρ) : ∃ ρ₁, IsLightPart G lam₁ ρ B ρ₁ ∧ excessMass G lam₁ ρ B = ∫ x, (ρ x - ρ₁ x) :=
  prove_excessMass_attained hG hlam hB hρ

/-- For `G > 0` and locally integrable `ρ` and `B`: if there is a loading function, one of them has the least possible supremum. -/
theorem bestLoad_attained {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : LocallyIntegrable ρ) {B : E3 → E3} (hB : LocallyIntegrable B)
    (h : ∃ h, IsLoading G ρ B h) : ∃ h, IsLoading G ρ B h ∧ eLpNorm h ∞ volume = ENNReal.ofReal (√G) * bestLoad G ρ B :=
  prove_bestLoad_attained hG hρ hB h

/-- The gas that has moved. For `G, λ₁ > 0` and a regular field with its flow: if the gas `ρA` of a star consists of a part `ρs` that loads no line above `λ₁ μ_c`
(the gas that is still on its first line) and the rest `ρm`, both densities of the paper, the mass of the rest is at least the excess mass. -/
theorem excessMass_le_moved {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρs ρm : E3 → ℝ} (hs : IsDensity ρs) (hm : IsDensity ρm) (hload : ∀ᵐ x, massPerFlux ρs Ψ x ≤ ENNReal.ofReal (lam₁ * muCrit G)) :
    excessMass G lam₁ (fun x => ρs x + ρm x) B ≤ ∫ x, ρm x :=
  prove_excessMass_le_moved hG hlam hB hΨ hs hm hload

/-- Every density has a rearrangement around a centre, and for every mass `m` up to the whole there is a ball around the centre, or the whole space, that holds
the innermost mass `m` of it. -/
theorem exists_innermost {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    ∃ σ, IsRearrangement ρ σ ∧ ∀ m : ℝ, 0 ≤ m → m ≤ ∫ x, ρ x →
      ∃ S : Set E3, (S = univ ∨ ∃ R₂ : ℝ, 0 ≤ R₂ ∧ S = Metric.closedBall 0 R₂) ∧ ∫ x in S, σ x = m :=
  prove_exists_innermost hρ

/-- For a disk with `M, a > 0` the horizontal part of the gravitational field, as the limit from both sides, is proportional to the distance from the centre at every
point strictly inside the disk. -/
theorem maclaurin_disk_field : MaclaurinDiskField :=
  prove_maclaurin_disk_field

/-- The reflection at the plane: the horizontal components of the gravitational field are even, the vertical one is odd. So the forces across the plane cancel, and in the plane
outside the disk the magnetic pressure is the same on both sides. -/
theorem disk_reflection (G M a : ℝ) (ξ : E2) (z : ℝ) :
    (∀ i : Fin 2, diskGrav G M a (overPoint ξ (-z)) (Fin.castSucc i) = diskGrav G M a (overPoint ξ z) (Fin.castSucc i)) ∧
      diskGrav G M a (overPoint ξ (-z)) 2 = -diskGrav G M a (overPoint ξ z) 2 ∧ (z ≠ 0 → ∀ lam : ℝ,
      ‖diskMag G lam M a (overPoint ξ (-z))‖ = ‖diskMag G lam M a (overPoint ξ z)‖) :=
  prove_disk_reflection G M a ξ z

/-- For `B₀ > 0`: a motion that carries mass and flux along stays in the class of states with the same load of the lines, as long as the energies and the area of the
gas are finite. -/
theorem filament_motion {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} {ρ ρ' : E2 → ℝ} {B B' X Y Z Z' : E2 → E2}
    (h : IsFilament B₀ μ ρ B X Y) (hZ : IsDeformation Z Z') (hρ : CarriesDensity Z ρ ρ') (hB : CarriesField Z B B')
    (hsq : MemLp (fun x => B' x - B₀ • ey) 2 volume) (h₀ : ∀ x, 0 ≤ ρ' x) (harea : volume {x | 0 < ρ' x} < ⊤)
    (hth : Integrable fun x => ρ' x * Real.log (ρ' x))
    (hgr : Integrable (fun p : E2 × E2 => ρ' p.1 * ρ' p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume)) :
    IsFilament B₀ μ ρ' B' (Z ∘ X) (Y ∘ Z') :=
  prove_filament_motion hB₀ h hZ hρ hB hsq h₀ harea hth hgr

/-- The condition of Theorem 7 on a bundle with the mass per length `m > 0`, solved for `m`. -/
theorem bundle_condition_iff {G cs l m : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hm : 0 < m) :
    G * m ^ 2 < l ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * m ↔
      m < cs ^ 2 / G * (1 + √(1 + G * l ^ 2 / (4 * Real.pi ^ 2 * cs ^ 4))) :=
  prove_bundle_condition_iff hG hcs hm

/-- The formulas for the electric field and its product with `B` in Euclidean space, with the cross product. -/
theorem electric_field_formulas (v B : Fin 3 → ℝ) :
    (-(crossProduct v B)) ⬝ᵥ (-(crossProduct v B)) = (v ⬝ᵥ v) * (B ⬝ᵥ B) - (v ⬝ᵥ B) ^ 2 ∧
      crossProduct (-(crossProduct v B)) B = (B ⬝ᵥ B) • v - (v ⬝ᵥ B) • B :=
  prove_electric_field_formulas v B

/-- Condition (i) of Theorem 11 holds for dust and for ideal gases with the adiabatic index `1 < Γ ≤ 2`. -/
theorem ideal_gas_condition {Γ ρ₀ p : ℝ} (hΓ₁ : 1 < Γ) (hΓ₂ : Γ ≤ 2) (hρ : 0 ≤ ρ₀) (hp : 0 ≤ p) :
    0 ≤ ρ₀ + p / (Γ - 1) ∧ ρ₀ ^ 2 + p ^ 2 ≤ (ρ₀ + p / (Γ - 1)) ^ 2 :=
  prove_ideal_gas_condition hΓ₁ hΓ₂ hρ hp

/-- Lemma 2 for any spin connection that respects the frame, with a function `R` that enters only through the formula of Schrödinger and Lichnerowicz. For symmetric
`K` and a vector field `F`, both continuously differentiable, and every spinor field `ψ` of class `C²`, the vector field `Uᵢ = Re ⟨ψ, ∇̂ᵢ ψ + cᵢ 𝒟̂ ψ⟩` has the
divergence `|∇̂ψ|² - |𝒟̂ψ|² + ⟨ψ, V ψ⟩`. -/
theorem lemma_witten {Ω : Set E3} {c : Fin 3 → SpinMat} {c₀ : SpinMat} {e : Fin 3 → E3 → E3} {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} {σ : Fin 3 → E3 → SpinMat}
    {R : E3 → ℝ} (hframe : IsSpinFrame Ω c c₀ e Γ σ) (hSL : SchrodingerLichnerowicz Ω c e Γ σ R) (he : ∀ i, ContDiffOn ℝ 1 (e i) Ω)
    (hσ : ∀ i a b, ContDiffOn ℝ 1 (fun y => σ i y a b) Ω) {K : Fin 3 → Fin 3 → E3 → ℝ} (hK : ∀ i j, ContDiffOn ℝ 1 (K i j) Ω) (hsymm : ∀ i j, ∀ x ∈ Ω, K i j x = K j i x)
    {F : Fin 3 → E3 → ℝ} (hF : ∀ i, ContDiffOn ℝ 1 (F i) Ω) {ψ : E3 → Spinor} (hψ : ContDiffOn ℝ 2 ψ Ω) {x : E3} (hx : x ∈ Ω) :
    frameDiv e Γ (fun i y => reInner (ψ y) (hatDeriv c c₀ e σ K F i ψ y + c i *ᵥ hatDirac c c₀ e σ K F ψ y)) x =
      ∑ i, reInner (hatDeriv c c₀ e σ K F i ψ x) (hatDeriv c c₀ e σ K F i ψ x) - reInner (hatDirac c c₀ e σ K F ψ x) (hatDirac c c₀ e σ K F ψ x) +
        reInner (ψ x) (wittenV c c₀ e Γ K F R x *ᵥ ψ x) :=
  prove_lemma_witten hframe hSL he hσ hK hsymm hF hψ hx

/-- Clifford matrices of this kind exist. -/
theorem exists_clifford : ∃ c c₀, IsClifford c c₀ :=
  prove_exists_clifford

end MagneticThreshold
