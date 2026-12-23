-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagneticThreshold.Proofs.BallWorst
public import MagneticThreshold.Proofs.CapacityBall
public import MagneticThreshold.Proofs.CapacityCurve
public import MagneticThreshold.Proofs.CapacityMass
public import MagneticThreshold.Proofs.Chandra
public import MagneticThreshold.Proofs.ClassLimit
public import MagneticThreshold.Proofs.ClassMin
public import MagneticThreshold.Proofs.DirichletBasic
public import MagneticThreshold.Proofs.DirichletCut
public import MagneticThreshold.Proofs.DiscField
public import MagneticThreshold.Proofs.DiscLoad
public import MagneticThreshold.Proofs.DiskExtra
public import MagneticThreshold.Proofs.DiskFlux
public import MagneticThreshold.Proofs.DiskMotion
public import MagneticThreshold.Proofs.DiskPot
public import MagneticThreshold.Proofs.DiskStatic
public import MagneticThreshold.Proofs.Energy
public import MagneticThreshold.Proofs.ExcessFormula
public import MagneticThreshold.Proofs.FilA1
public import MagneticThreshold.Proofs.FilACircle
public import MagneticThreshold.Proofs.FilACore
public import MagneticThreshold.Proofs.FilADefs
public import MagneticThreshold.Proofs.FilAField
public import MagneticThreshold.Proofs.FilAGamma
public import MagneticThreshold.Proofs.FilAIso
public import MagneticThreshold.Proofs.FilAMargin
public import MagneticThreshold.Proofs.FilAMass
public import MagneticThreshold.Proofs.FilANonIso
public import MagneticThreshold.Proofs.FilAOmega
public import MagneticThreshold.Proofs.FilAPolar
public import MagneticThreshold.Proofs.FilAQ
public import MagneticThreshold.Proofs.FilAScale
public import MagneticThreshold.Proofs.FilASmall
public import MagneticThreshold.Proofs.FilASplit
public import MagneticThreshold.Proofs.FilAThermal
public import MagneticThreshold.Proofs.FilAdmissible
public import MagneticThreshold.Proofs.FilB
public import MagneticThreshold.Proofs.FilGas
public import MagneticThreshold.Proofs.FilSqueeze
public import MagneticThreshold.Proofs.Flow
public import MagneticThreshold.Proofs.Frozen
public import MagneticThreshold.Proofs.GravDirichlet
public import MagneticThreshold.Proofs.GravWeak
public import MagneticThreshold.Proofs.HardyLittlewood
public import MagneticThreshold.Proofs.Iff
public import MagneticThreshold.Proofs.Isothermal
public import MagneticThreshold.Proofs.Layer1
public import MagneticThreshold.Proofs.Layer2
public import MagneticThreshold.Proofs.LayerCell
public import MagneticThreshold.Proofs.LayerCut
public import MagneticThreshold.Proofs.LayerDiv
public import MagneticThreshold.Proofs.LayerExt
public import MagneticThreshold.Proofs.LayerFub
public import MagneticThreshold.Proofs.LayerMeans
public import MagneticThreshold.Proofs.LayerMollify
public import MagneticThreshold.Proofs.LayerPer
public import MagneticThreshold.Proofs.LayerPoincare
public import MagneticThreshold.Proofs.LayerRiesz
public import MagneticThreshold.Proofs.LayerSign
public import MagneticThreshold.Proofs.LayerSobolev
public import MagneticThreshold.Proofs.LayerSolve
public import MagneticThreshold.Proofs.LayerTest
public import MagneticThreshold.Proofs.LevelSet
public import MagneticThreshold.Proofs.Lichnerowicz
public import MagneticThreshold.Proofs.Limits
public import MagneticThreshold.Proofs.LineLoad
public import MagneticThreshold.Proofs.LipTest
public import MagneticThreshold.Proofs.LoadLink
public import MagneticThreshold.Proofs.Loading
public import MagneticThreshold.Proofs.Maclaurin
public import MagneticThreshold.Proofs.Motion
public import MagneticThreshold.Proofs.NoGather
public import MagneticThreshold.Proofs.Outer
public import MagneticThreshold.Proofs.OverPoint
public import MagneticThreshold.Proofs.Polar
public import MagneticThreshold.Proofs.PolarEnergy
public import MagneticThreshold.Proofs.PolarLip
public import MagneticThreshold.Proofs.PolarVol
public import MagneticThreshold.Proofs.PolyaSzego
public import MagneticThreshold.Proofs.Pressure
public import MagneticThreshold.Proofs.Rearrange
public import MagneticThreshold.Proofs.RearrangedEnergy
public import MagneticThreshold.Proofs.RelAlgebra
public import MagneticThreshold.Proofs.RelCharge
public import MagneticThreshold.Proofs.Sharp
public import MagneticThreshold.Proofs.SharpSobolev
public import MagneticThreshold.Proofs.Slip
public import MagneticThreshold.Proofs.SlipA
public import MagneticThreshold.Proofs.SlipB
public import MagneticThreshold.Proofs.SmoothInverse
public import MagneticThreshold.Proofs.SmoothPot
public import MagneticThreshold.Proofs.SqueezeEnergy
public import MagneticThreshold.Proofs.SqueezeMap
public import MagneticThreshold.Proofs.SqueezeState
public import MagneticThreshold.Proofs.Static
public import MagneticThreshold.Proofs.WeakLimit
public import MagneticThreshold.Proofs.WittenEigenvalue
public import MagneticThreshold.Proofs.WittenFrame
public import MagneticThreshold.Proofs.WittenIdentity

/-! # The numbered theorems of the paper -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- Lemma 1. Let `G > 0`, let `B` be bounded, Lipschitz and free of divergence, with the flow `Ψ`, and let `ρ ≥ 0` be integrable. A loading function exists if and
only if the largest mass per flux `esssup μ` of the lines is finite. Every loading function has `esssup |h| ≥ 2 π G esssup μ`. If `esssup μ` is finite, some loading
function has equality here and satisfies `|h x| ≤ 2 π G μ x` for almost every `x`, and for every `x` if `ρ` is Borel measurable. -/
theorem lemma_loading {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) :
    ((∃ h, IsLoading G ρ B h) ↔ essSup (massPerFlux ρ Ψ) volume < ⊤) ∧
    (∀ h, IsLoading G ρ B h → ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ≤ eLpNorm h ∞ volume) ∧
    (essSup (massPerFlux ρ Ψ) volume < ⊤ → ∃ h, IsLoading G ρ B h ∧
      eLpNorm h ∞ volume = ENNReal.ofReal (2 * Real.pi * G) * essSup (massPerFlux ρ Ψ) volume ∧
      (∀ᵐ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x) ∧
      (Measurable ρ → ∀ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x)) :=
  prove_lemma_loading hG hB hΨ hρ₀ hρ

/-- Theorem 1, first part. Let `G > 0`, let `B` be bounded, Lipschitz, free of divergence and square integrable, with the flow `Ψ`, let `ρ ≥ 0` be in `L¹` and
`L^(6/5)`, and let the mass per flux `μ` be finite at almost every point with `ρ > 0`. Then `|W| ≤ (8 π)⁻¹ ∫ (μ / μ_c)² |B|² ≤ λ² E_mag`, where `λ` is the largest
mass per flux of the lines (essential supremum) in units of `μ_c = 1 / (2 π √G)`. All values are in `[0, ∞]`. If `λ = ∞`, only the first inequality has a content. -/
theorem theorem_static_weighted {G : ℝ} (hG : 0 < G) {B : E3 → E3} (hB : IsRegularField B) (hB₂ : MemLp B 2 volume)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ) {ρ : E3 → ℝ} (hρ : IsDensity ρ)
    (hμ : ∀ᵐ x, 0 < ρ x → massPerFlux ρ Ψ x < ⊤) :
    ENNReal.ofReal |gravEnergy G ρ| ≤
        ENNReal.ofReal (1 / (8 * Real.pi)) *
          ∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 * ENNReal.ofReal (‖B x‖ ^ 2) ∧
      ENNReal.ofReal (1 / (8 * Real.pi)) *
          ∫⁻ x, (massPerFlux ρ Ψ x / ENNReal.ofReal (muCrit G)) ^ 2 * ENNReal.ofReal (‖B x‖ ^ 2) ≤
        loadRatio G ρ Ψ ^ 2 * ENNReal.ofReal (magEnergy B) :=
  prove_static_weighted hG hB hB₂ hΨ hρ hμ

/-- Theorem 1, second part. Let `G > 0` and `λ ≥ 0`, let `B` be square integrable and free of divergence, Lipschitz or not, let `ρ ≥ 0` be in `L¹` and `L^(6/5)`, and
let `h` be a loading function with `esssup |h| = √G λ`. Then the gravitational field `g` is square integrable, and
`8 π G (λ² E_mag - |W|) = ∫ |g + h B|² + ∫ (G λ² - h²) |B|² ≥ 0`. -/
theorem theorem_static_identity {G lam : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) {B : E3 → E3} (hB₂ : MemLp B 2 volume)
    (hdiv : HasWeakDiv B 0) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ} (hh : IsLoading G ρ B h)
    (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    MemLp (gravField G ρ) 2 volume ∧
    8 * Real.pi * G * (lam ^ 2 * magEnergy B - |gravEnergy G ρ|) =
        (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 ∧
      0 ≤ (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 :=
  prove_static_identity hG hlam hB₂ hρ hh hsup

/-- Theorem 2. Let `G > 0`, `λ ≥ 0`, `B₀ ≥ 0`. Let the field be `B_ext + b` without divergence, with a measurable `B_ext`, `|B_ext| ≤ B₀` almost everywhere, and `b`
square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)` with the mass `M`, and let `h` be a loading function of `ρ` in this field with `esssup |h| = √G λ`. Then
`|W| ≤ λ² E_b + C_Φ` with `E_b = (8 π)⁻¹ ∫ |b|²` and `C_Φ = √(2 λ) G^(3/4) B₀^(1/2) M^(3/2)`. -/
theorem theorem_outer {G lam B₀ : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀) {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h) (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    |gravEnergy G ρ| ≤ lam ^ 2 * magEnergy b + outerConst G lam B₀ (∫ x, ρ x) := by
  refine prove_theorem_outer hG hlam hB₀ hmeas hext hb hρ hh ?_
  rw [eLpNorm_exponent_top hh.bounded.aestronglyMeasurable] at hsup
  filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with x hx
  rw [hsup, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hx
  exact hx

/-- Proposition 1. Let the map `X` of space be Lipschitz with a Lipschitz inverse and `det DX > 0` almost everywhere, and let it carry the locally integrable density
`ρ₀` and field `B₀` to `ρ` and `B`, with mass and flux. If `h (X a) = h₀ a` for almost every `a`, then `h₀` is a loading function of `ρ₀` in `B₀` if and only if `h`
is one of `ρ` in `B`, and both have the same essential supremum. So `bestLoad`, the infimum of `esssup |h| / √G` over the loading functions (`∞` if there is none),
is the same for both. -/
theorem proposition_frozen {G : ℝ} {X Y : E3 → E3} (hX : IsDeformation X Y) {ρ₀ ρ : E3 → ℝ} {B₀ B : E3 → E3}
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) (hρ : CarriesDensity X ρ₀ ρ) (hB : CarriesField X B₀ B) :
    (∀ h₀ h : E3 → ℝ, (∀ᵐ a, h (X a) = h₀ a) → (IsLoading G ρ₀ B₀ h₀ ↔ IsLoading G ρ B h) ∧
      eLpNorm h ∞ volume = eLpNorm h₀ ∞ volume) ∧ bestLoad G ρ B = bestLoad G ρ₀ B₀ :=
  prove_proposition_frozen hX hρ₀ hB₀ hρ hB

/-- The Newtonian capacity of a closed ball of radius `R > 0` is `R`, as Theorem 3 says. -/
theorem newtonCapacity_closedBall (x : E3) {R : ℝ} (hR : 0 < R) : newtonCapacity (Metric.closedBall x R) = R :=
  prove_newtonCapacity_closedBall x hR

/-- Theorem 3. Let `G > 0` and `0 ≤ λ < 1`. Let a cloud move during the set `I` of times as in Proposition 1, from a locally integrable density `ρ₀` and field `B₀`
with a loading function `h₀`, `esssup |h₀| = √G λ`. At every time let `ρ ≥ 0` be in `L¹` and `L^(6/5)`, let `B` be square integrable and free of divergence, and let
`K ≥ 0`, `U ≥ 0` be numbers with `K + U + E_mag + W ≤ E₀`. Then at every time `K + U ≤ E₀`, `E_mag ≤ E₀ / (1 - λ²)` and `|W| ≤ λ² E₀ / (1 - λ²)`, the mass in every
compact set `A` is at most `√(2 Cap(A) |W| / G)`, and the mass in every closed ball of radius `R > 0` is at most `√(2 R |W| / G) ≤ λ √(2 E₀ R / ((1 - λ²) G))`. So no
mass gathers in a point or on a curve of finite length during `I`. -/
theorem theorem_time {G lam E₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 ≤ lam) (hlam : lam < 1) {I : Set ℝ} {ρ₀ : E3 → ℝ} {B₀ : E3 → E3}
    {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {B : ℝ → E3 → E3} (hmove : IsFrozenMotion I ρ₀ B₀ X Y ρ B)
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ B₀ h₀)
    (hsup : eLpNorm h₀ ∞ volume = ENNReal.ofReal (√G * lam)) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hB₂ : ∀ t ∈ I, MemLp (B t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (B t) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (B t) + gravEnergy G (ρ t) ≤ E₀) :
    (∀ t ∈ I, K t + U t ≤ E₀ ∧ magEnergy (B t) ≤ E₀ / (1 - lam ^ 2) ∧
       |gravEnergy G (ρ t)| ≤ lam ^ 2 * E₀ / (1 - lam ^ 2) ∧
       (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
       ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G) ∧
         √(2 * R * |gravEnergy G (ρ t)| / G) ≤ lam * √(2 * E₀ * R / ((1 - lam ^ 2) * G))) ∧ NoGathering I ρ :=
  ⟨prove_theorem_time hG hlam₀ hlam hmove hρ₀ hB₀ hh hsup hρ hB₂ hdiv hK hU hE,
    prove_theorem_time_no_collapse hG hlam₀ hlam hmove hρ₀ hB₀ hh hsup hρ hB₂ hdiv hK hU hE⟩

/-- Theorem 4. Let `G > 0` and `λ ≥ 0`. Let a cloud in an outer field move during the set `I` of times as in Proposition 1, from an integrable density `ρ₀` of the
mass `M` and a locally integrable field `F₀` with a loading function `h₀`, `esssup |h₀| = √G λ`. At every time let the field be `B_ext + b` without divergence, with
a measurable `B_ext`, `|B_ext| ≤ B₀` almost everywhere for a fixed `B₀ ≥ 0`, and `b` square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)`, and let `K ≥ 0`,
`U ≥ 0` be numbers with `K + U + E_b + W ≤ E₀`. If `λ ≤ 1`, then `K + U + (1 - λ²) E_b ≤ E₀ + C_Φ` at every time. If `λ < 1`, then also
`|W| ≤ λ² / (1 - λ²) (E₀ + C_Φ) + C_Φ`, the mass in every compact set `A` is at most `√(2 Cap(A) |W| / G)`, that in every closed ball of radius `R > 0` at most
`√(2 R |W| / G)`, and no mass gathers in a point or on a curve of finite length during `I`. `E_b` and `C_Φ` are those of Theorem 2. -/
theorem theorem_outertime {G lam E₀ B₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 ≤ lam) (hB₀ : 0 ≤ B₀) {I : Set ℝ} {ρ₀ : E3 → ℝ}
    {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3}
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x))
    (hρ₀ : Integrable ρ₀) (hF₀ : LocallyIntegrable F₀) {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ F₀ h₀)
    (hsup : eLpNorm h₀ ∞ volume = ENNReal.ofReal (√G * lam)) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀) :
    (lam ≤ 1 → ∀ t ∈ I, K t + U t + (1 - lam ^ 2) * magEnergy (b t) ≤ E₀ + outerConst G lam B₀ (∫ x, ρ₀ x)) ∧
    (lam < 1 → (∀ t ∈ I, |gravEnergy G (ρ t)| ≤
          lam ^ 2 / (1 - lam ^ 2) * (E₀ + outerConst G lam B₀ (∫ x, ρ₀ x)) + outerConst G lam B₀ (∫ x, ρ₀ x) ∧
        (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
        ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G)) ∧
      NoGathering I ρ) :=
  prove_theorem_outertime hG hlam₀ hB₀ hmove hρ₀ hF₀ hh hsup hρ hmeas hext hb hdiv hK hU hE

/-- Theorem 5. Let `G > 0`. For every `λ > 1` there are a smooth density `ρ ≥ 0` with compact support and a smooth, bounded, Lipschitz and square integrable field
`B` without divergence, whose largest mass per flux (essential supremum) is `λ μ_c` and for which `E_mag + W < 0`. For every `a > 0` the contracted state
`a⁻³ ρ (x / a)`, `a⁻² B (x / a)` has the same mass per flux on corresponding lines, and `E_mag + W` tends to `-∞` for `a → 0`. -/
theorem theorem_sharp {G lam : ℝ} (hG : 0 < G) (hlam : 1 < lam) :
    ∃ (ρ : E3 → ℝ) (B : E3 → E3) (Ψ : ℝ → E3 → E3), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ x, 0 ≤ ρ x) ∧
      ContDiff ℝ ∞ B ∧ IsRegularField B ∧ MemLp B 2 volume ∧ IsFlow B Ψ ∧ loadRatio G ρ Ψ = ENNReal.ofReal lam ∧
      magEnergy B + gravEnergy G ρ < 0 ∧
      (∀ a : ℝ, 0 < a → ∃ Ψ' : ℝ → E3 → E3, IsFlow (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) Ψ' ∧
        ∀ x, massPerFlux (fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y)) Ψ' (a • x) = massPerFlux ρ Ψ x) ∧
      Tendsto (fun a : ℝ => magEnergy (fun x => (a ^ 2)⁻¹ • B (a⁻¹ • x)) + gravEnergy G fun y => (a ^ 3)⁻¹ * ρ (a⁻¹ • y))
        (𝓝[>] 0) atBot :=
  prove_theorem_sharp hG hlam

/-- Proposition 2, the disk and its field. Let `G, λ, M, a > 0`, let the disk of zero thickness have the surface density `ς = 3 M / (2 π a²) √(1 - r² / a²)`, and let
`g` be its gravitational field and `B = -sgn(z) g / (√G λ)`. (1) The disk has the mass `M`. (2) On both sides of the plane `B_z` tends to `2 π √G ς / λ`, so the mass
per flux `ς / B_z` is `λ μ_c` at every point of the open disk. (3) A change of scale carries the disk and its field, with mass and flux, to the disk of any other
radius `a' > 0`. (4) `B` has no divergence, also across the plane, and near every point off the plane it is a gradient, so there it has no curl and exerts no force
on the medium. (5) At every point of the open disk the force per area in the plane, gravity and the tension `B_z [B] / (4 π)` of the field with its jump `[B]`, tends
at the plane to `-ς k ξ / a³` with `k = (3 π / 4) (1 - 1 / λ²) G M`. -/
theorem proposition_disk {G lam M a : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha : 0 < a) :
    ∫ ξ, diskSurface M a ξ = M ∧
    ((∀ ξ : E2, Tendsto (fun z : ℝ => diskMag G lam M a (overPoint ξ z) 2) (𝓝[≠] 0) (𝓝 (2 * Real.pi * √G * diskSurface M a ξ / lam))) ∧
      ∀ ξ : E2, ‖ξ‖ < a → diskSurface M a ξ / (2 * Real.pi * √G * diskSurface M a ξ / lam) = lam * muCrit G) ∧
    (∀ a' : ℝ, 0 < a' → IsDeformation (fun x : E3 => (a' / a) • x) (fun x => (a / a') • x) ∧
      CarriesField (fun x : E3 => (a' / a) • x) (diskMag G lam M a) (diskMag G lam M a') ∧
      ∀ ξ : E2, diskSurface M a' ((a' / a) • ξ) = (a / a') ^ 2 * diskSurface M a ξ) ∧
    (HasWeakDiv (diskMag G lam M a) 0 ∧ ∀ x : E3, x 2 ≠ 0 → ∃ f : E3 → ℝ, ∀ᶠ y in 𝓝 x, HasGradientAt f (diskMag G lam M a y) y) ∧
    ∀ ξ : E2, ‖ξ‖ < a → ∀ i : Fin 2,
      Tendsto (fun z : ℝ => diskSurface M a ξ * diskGrav G M a (overPoint ξ z) (Fin.castSucc i) +
          diskMag G lam M a (overPoint ξ z) 2 / (4 * Real.pi) *
            (diskMag G lam M a (overPoint ξ z) (Fin.castSucc i) - diskMag G lam M a (overPoint ξ (-z)) (Fin.castSucc i)))
        (𝓝[>] 0) (𝓝 (diskSurface M a ξ * (-(diskRate G lam M) * ξ i / a ^ 3))) :=
  ⟨(prove_disk_load hG hlam hM ha).1, (prove_disk_load hG hlam hM ha).2, fun _ ha' => prove_disk_scaling hG hlam hM ha ha', prove_disk_field hG hlam hM ha,
    fun _ hξ i => prove_disk_force prove_maclaurin_disk_field hG hlam hM ha hξ i⟩

/-- Proposition 2, the motion. Let `G, λ, M, a₀ > 0` and `k = (3 π / 4) (1 - 1 / λ²) G M`. (1) All parts of the open disk of radius `a₀`, moved by the change of
scale `ξ ↦ ξ a / a₀`, `a > 0`, have the acceleration that the force `-k x / a³` per mass gives at their place `x`, exactly if `a'' = -k / a²`. (2) For `λ > 1` a disk
that starts at rest collapses to a point in the time `(π / 2) √(a₀³ / (2 k))`: a motion exists up to this time, its radius tends to 0 there, and no motion lasts
longer. (3) For `λ = 1` the disk can rest at every radius, and pushed inward it shrinks to a point with constant speed. (4) For `λ < 1` the radius has a positive
lower bound for every first velocity. -/
theorem proposition_disk_motion {G lam M a₀ : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hM : 0 < M) (ha₀ : 0 < a₀) :
    (∀ a a₂ : ℝ, 0 < a → ((∀ ξ : E2, ‖ξ‖ < a₀ → ∀ i : Fin 2, ξ i * (a₂ / a₀) = -diskRate G lam M * (ξ i * (a / a₀)) / a ^ 3) ↔ a₂ = -diskRate G lam M / a ^ 2)) ∧
    (1 < lam → (∃ a a', IsDiskMotion (diskRate G lam M) (Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M))) a a' a₀ 0) ∧
      ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ 0 → T ≤ Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M)) ∧
        (T = Real.pi / 2 * √(a₀ ^ 3 / (2 * diskRate G lam M)) → Tendsto a (𝓝[<] T) (𝓝 0))) ∧
    (lam = 1 → (∀ T, IsDiskMotion (diskRate G lam M) T (fun _ => a₀) (fun _ => 0) a₀ 0) ∧
      (∀ v : ℝ, v < 0 → IsDiskMotion (diskRate G lam M) (a₀ / -v) (fun t => a₀ + v * t) (fun _ => v) a₀ v) ∧
      ∀ v : ℝ, v < 0 → ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ v → T ≤ a₀ / -v ∧ ∀ t ∈ Ico 0 T, a t = a₀ + v * t) ∧
    (lam < 1 → ∀ v : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ v → ∀ t ∈ Ico 0 T, c ≤ a t) :=
  ⟨fun _ _ ha => prove_disk_equation_of_motion ha₀ ha, prove_disk_motion hG hlam hM ha₀⟩

/-- Theorem 6. Let `G > 0`, `B₀ > 0`, and let the load `m ≥ 0` be integrable over the plane. The class `𝒞(m)` (`InLoadClass`) contains the images of the uniform
field `B₀ e_z` under smooth deformations of space that are the identity outside a bounded set, with any gas `ρ ≥ 0` in `L¹` and `L^(6/5)` that has the mass per flux
`m ξ` on the line that comes from the vertical line over `ξ`, for almost every `ξ`. On this class the energy `E_b + W` is bounded below if and only if `m ≤ μ_c`
almost everywhere. If it is bounded below, then `E_b + W ≥ -√2 G^(3/4) B₀^(1/2) M^(3/2)`, where `M = B₀ ∫ m` is the mass of every state of the class. -/
theorem theorem_iff {G B₀ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m) :
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} ↔ ∀ᵐ ξ, m ξ ≤ muCrit G) ∧
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} → ∀ ρ B, InLoadClass B₀ m ρ B →
      -(√2 * G ^ (3 / 4 : ℝ) * √B₀ * (B₀ * ∫ ξ, m ξ) ^ (3 / 2 : ℝ)) ≤ stateEnergy G B₀ ρ B) ∧
    ∀ ρ B, InLoadClass B₀ m ρ B → ∫ x, ρ x = B₀ * ∫ ξ, m ξ :=
  prove_theorem_iff hG hB₀ hm₀ hm

/-- Section 7. Let `B₀ > 0`, and let the load `μ ≥ 0` be integrable. There are states of finite energy with this load of the lines (`IsFilament`) if and only if
`∫ μ (ln₊ μ + ln₊ |q|) dq < ∞`. -/
theorem filament_admissible {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) :
    (∃ ρ B X Y, IsFilament B₀ μ ρ B X Y) ↔ IsAdmissibleLoad μ := by
  constructor
  · rintro ⟨ρ, B, X, Y, h⟩
    exact filament_load_admissible hB₀ hμ₀ hμ h
  · intro h
    obtain ⟨ρ, hρ⟩ := filament_uniform_state hB₀ hμ₀ hμ h
    exact ⟨ρ, _, _, _, hρ⟩

/-- Theorem 7 (a). Let `G, c_s, P_e, B₀ > 0` and the units `ρ_s, l_s > 0`, let the load `μ ≥ 0` be integrable with `∫ μ (ln₊ μ + ln₊ |q|) dq < ∞`, and let
`G m² < (q - p)² / (4 π²) + 2 c_s² m` for every bundle of lines with labels between `p < q` that carries a mass per length `m > 0`. Then the energy `F` is bounded
below on all states with this load. If the states at the times of a set `I` have this load and `K + F ≤ E` with kinetic energies `K ≥ 0`, then for every `η > 0`
there is a radius `r > 0` such that at no time of `I` a disk of radius `r` holds the mass `η c_s² / G` per length. -/
theorem theorem_filament_a {G cs Pe ρs ls B₀ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 < Pe) (hρs : 0 < ρs) (hls : 0 < ls)
    (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) (hadm : IsAdmissibleLoad μ)
    (hbundle : ∀ p q : ℝ, p < q → 0 < bundleMass μ p q →
      G * bundleMass μ p q ^ 2 < (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) :
    (∃ C : ℝ, ∀ ρ B X Y, IsFilament B₀ μ ρ B X Y → C ≤ filamentEnergy G cs Pe ρs ls B₀ ρ B) ∧
    ∀ (I : Set ℝ) (ρ : ℝ → E2 → ℝ) (B X Y : ℝ → E2 → E2) (K : ℝ → ℝ) (E : ℝ), (∀ t ∈ I, 0 ≤ K t) →
      (∀ t ∈ I, IsFilament B₀ μ (ρ t) (B t) (X t) (Y t)) → (∀ t ∈ I, K t + filamentEnergy G cs Pe ρs ls B₀ (ρ t) (B t) ≤ E) →
      ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ t ∈ I, ∀ x : E2, ∫ y in Metric.closedBall x r, ρ t y < η * cs ^ 2 / G :=
  prove_filament_a hG hcs hPe hρs hls hB₀ hμ₀ hμ hadm hbundle

/-- Theorem 7 (b). Let `G, c_s, B₀ > 0`, `P_e ≥ 0` and the units `ρ_s, l_s > 0`, let the load `μ ≥ 0` be integrable with `∫ μ (ln₊ μ + ln₊ |q|) dq < ∞`, and let one
bundle of lines with labels between `p < q` and the mass per length `m` have `G m² > (q - p)² / (4 π²) + 2 c_s² m`. Then the energy `F` has no lower bound: for every
`ε > 0` there are states with this load, one for each small `r > 0`, in which some disk of radius `r` holds the mass of this bundle up to `ε`, and whose energy tends
to `-∞` for `r → 0`. -/
theorem theorem_filament_b {G cs Pe ρs ls B₀ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 ≤ Pe) (hρs : 0 < ρs) (hls : 0 < ls)
    (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) (hadm : IsAdmissibleLoad μ) {p q : ℝ} (hpq : p < q)
    (hbundle : (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q < G * bundleMass μ p q ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → E2 → ℝ) (B X Y : ℝ → E2 → E2) (r₀ : ℝ), 0 < r₀ ∧ (∀ r ∈ Ioo 0 r₀, IsFilament B₀ μ (ρ r) (B r) (X r) (Y r)) ∧
      (∀ r ∈ Ioo 0 r₀, ∃ x : E2, bundleMass μ p q - ε ≤
        ∫ y in Metric.closedBall x r ∩ {y | lineLabel B₀ (Y r) y ∈ Icc p q}, ρ r y) ∧
      Tendsto (fun r => filamentEnergy G cs Pe ρs ls B₀ (ρ r) (B r)) (𝓝[>] 0) atBot :=
  prove_theorem_filament_b hG hcs hPe hρs hls hB₀ hμ₀ hμ hadm hpq hbundle hε

/-- Section 8. Let `G, κ > 0`. The largest mass `M_Ch` that the internal energy `3 κ ∫ ρ^(4/3)` can hold without a field is positive, and it is itself such a mass.
Every density `ρ ≥ 0` in `L¹` and `L^(6/5)` with the mass `M` and `∫ ρ^(4/3) < ∞` has `|W| ≤ (M / M_Ch)^(2/3) 3 κ ∫ ρ^(4/3)`. -/
theorem chandrasekhar_inequality {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) :
    0 < chandraMass G κ ∧ IsGreatest (heldMasses G κ) (chandraMass G κ) ∧
      ∀ ρ : E3 → ℝ, IsDensity ρ → Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) →
        |gravEnergy G ρ| ≤ ((∫ x, ρ x) / chandraMass G κ) ^ (2 / 3 : ℝ) * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) :=
  prove_chandrasekhar hG hκ

/-- Theorem 8. Let `G, κ > 0` and `0 < λ₁ < 1`. Let a cloud in an outer field move during the set `I` of times as in Proposition 1, from a density `ρ₀ ≥ 0` in `L¹`
and `L^(6/5)` and a bounded Lipschitz field `F₀` without divergence, with no condition on the mass per flux `μ` of its lines. At every time let the field be
`B_ext + b` without divergence, with a measurable `B_ext`, `|B_ext| ≤ B₀` almost everywhere for a fixed `B₀ ≥ 0`, and `b` square integrable, let `ρ ≥ 0` be in `L¹`
and `L^(6/5)` with `∫ ρ^(4/3) < ∞`, and let `K ≥ 0` and `U ≥ 3 κ ∫ ρ^(4/3)` be numbers with `K + U + E_b + W ≤ E₀`. Let `ϑ = min (1, λ₁ μ_c / μ)`, let
`M₂ = ∫ (1 - ϑ) ρ₀` be the excess mass, and `q = (esssup (1 - ϑ))^(4/3) (M₂ / M_Ch)^(2/3)`. If `λ₁² + q < 1`, then `K`, `U`, `E_b` and `|W|` are bounded during `I`,
and no mass gathers in a point or on a curve of finite length. -/
theorem theorem_excess {G κ lam₁ E₀ B₀ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hlam₀ : 0 < lam₁) (hlam₁ : lam₁ < 1) (hB₀ : 0 ≤ B₀)
    {I : Set ℝ} {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3}
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x)) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hint : ∀ t ∈ I, Integrable fun x => ρ t x ^ (4 / 3 : ℝ))
    (hU : ∀ t ∈ I, 3 * κ * ∫ x, ρ t x ^ (4 / 3 : ℝ) ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀)
    (hα : lam₁ ^ 2 + (essSup (fun x => 1 - keptShare G lam₁ ρ₀ Ψ x) volume) ^ (4 / 3 : ℝ) *
      ((∫ x, (1 - keptShare G lam₁ ρ₀ Ψ x) * ρ₀ x) / chandraMass G κ) ^ (2 / 3 : ℝ) < 1) :
    (∃ C : ℝ, ∀ t ∈ I, K t ≤ C ∧ U t ≤ C ∧ magEnergy (b t) ≤ C ∧ |gravEnergy G (ρ t)| ≤ C) ∧ NoGathering I ρ :=
  prove_theorem_excess hG hκ hlam₀ hlam₁ hB₀ hmove hρ₀ hF₀ hΨ hρ hmeas hext hb hdiv hK hint hU hE hα

/-- Proposition 3. Let `G, κ > 0`, `6/5 < γ < 4/3` and `0 < λ₁ < 1`. Let a cloud in an outer field move during an interval `I` of times that contains 0 as in
Proposition 1, from a density `ρ₀ ≥ 0` in `L¹` and `L^(6/5)` and a bounded Lipschitz field `F₀` without divergence. At every time let the field be `B_ext + b`
without divergence, with a measurable `B_ext`, `|B_ext| ≤ B₀` almost everywhere for a fixed `B₀ ≥ 0`, and `b` square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)`
with `∫ ρ^γ < ∞`, and let `K ≥ 0` and `U ≥ κ / (γ - 1) ∫ ρ^γ` be numbers with `K + U + E_b + W ≤ E₀`, where `U` is continuous in time. Let `ϑ = min (1, λ₁ μ_c / μ)`,
carried along with the gas, let the excess mass `M₂ = ∫ (1 - ϑ) ρ₀` be positive, and let `C₁ ≥ 0` satisfy `|W (ϑ ρ)| ≤ λ₁² E_b + C₁` at all times. With
`k = 1 / (3 (γ - 1))`, `j = (5 γ - 6) / (3 (γ - 1))`, `A = 1.148 G / (1 - λ₁) ((γ - 1) / κ)^k M₂^j` and `U_* = (k A)^(-1 / (k - 1))`: if `U < U_*` at the time 0 and
`E₀ + C₁ / λ₁ < (1 - 1 / k) U_*`, then `U < U_*` during `I`, the numbers `K`, `E_b` and `|W|` are bounded, and no mass gathers in a point or on a curve of finite
length. -/
theorem proposition_soft {G κ γ lam₁ E₀ C₁ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hγ₀ : 6 / 5 < γ) (hγ₁ : γ < 4 / 3)
    (hlam₀ : 0 < lam₁) (hlam₁ : lam₁ < 1) (hC₁ : 0 ≤ C₁) {I : Set ℝ} (h₀I : (0 : ℝ) ∈ I) (hI : IsPreconnected I)
    {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ θ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x)) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hθ : ∀ t ∈ I, ∀ᵐ a, θ t (X t a) = keptShare G lam₁ ρ₀ Ψ a)
    (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hint : ∀ t ∈ I, Integrable fun x => ρ t x ^ γ)
    (hU : ∀ t ∈ I, κ / (γ - 1) * ∫ x, ρ t x ^ γ ≤ U t) (hUc : ContinuousOn U I)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀)
    (hC : ∀ t ∈ I, |gravEnergy G fun x => θ t x * ρ t x| ≤ lam₁ ^ 2 * magEnergy (b t) + C₁)
    {M₂ k j A Us : ℝ} (hM₂ : M₂ = ∫ x, (1 - keptShare G lam₁ ρ₀ Ψ x) * ρ₀ x) (hM₂₀ : 0 < M₂)
    (hk : k = 1 / (3 * (γ - 1))) (hj : j = (5 * γ - 6) / (3 * (γ - 1)))
    (hA : A = 1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ k * M₂ ^ j) (hUs : Us = (k * A) ^ (-(1 / (k - 1))))
    (hstart : U 0 < Us) (hE₀ : E₀ + C₁ / lam₁ < (1 - 1 / k) * Us) :
    (∀ t ∈ I, U t < Us) ∧ (∃ C : ℝ, ∀ t ∈ I, K t ≤ C ∧ magEnergy (b t) ≤ C ∧ |gravEnergy G (ρ t)| ≤ C) ∧
      NoGathering I ρ :=
  prove_proposition_soft hG hκ hγ₀ hγ₁ hlam₀ hlam₁ hC₁ h₀I hI hB₀ hmove hρ₀ hF₀ hΨ hθ hρ hmeas hext hb hdiv hK hint hU hUc hE hC hM₂ hM₂₀ hk hj hA hUs hstart hE₀

/-- Proposition 3, last claim. Let `G, κ > 0`, `6/5 < γ < 4/3` and `λ₁ < 1`. The number `U_*` of Proposition 3 tends to `∞` as the excess mass `M₂ > 0` tends to 0.
-/
theorem proposition_soft_barrier {G κ γ lam₁ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hγ₀ : 6 / 5 < γ) (hγ₁ : γ < 4 / 3)
    (hlam₁ : lam₁ < 1) :
    Tendsto (fun M₂ : ℝ => (1 / (3 * (γ - 1)) * (1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ (1 / (3 * (γ - 1))) *
      M₂ ^ ((5 * γ - 6) / (3 * (γ - 1))))) ^ (-(1 / (1 / (3 * (γ - 1)) - 1)))) (𝓝[>] 0) atTop :=
  prove_proposition_soft_barrier hG hκ hγ₀ hγ₁ hlam₁

/-- Section 9. Let `G, L > 0`. Every layer (`IsLayer`) has a potential `u` with a gradient `V` as in `IsLayerPotential`, and both are unique up to null sets. -/
theorem layer_potential_exists {G L B₀ S Z₀ : ℝ} (hG : 0 < G) (hL : 0 < L) {ρ : E3 → ℝ} {B : E3 → E3} (h : IsLayer L B₀ S Z₀ ρ B) :
    ∃ u V, IsLayerPotential G L ρ u V ∧ ∀ u' V', IsLayerPotential G L ρ u' V' → u' =ᵐ[volume] u ∧ V' =ᵐ[volume] V :=
  prove_layer_potential_exists hG hL h

/-- Theorem 9. Let `G, L, B₀ > 0`. Let everything be periodic in `x` and `y` with the period `L`: a gas with a density `ρ ≥ 0` that is in `L¹` and `L^(6/5)` of the
cell and zero for `|z| ≥ Z₀`, with the mean surface density `S`, and a bounded field `B` without divergence for which `B - B₀ e_z` is square integrable on the cell
times the axis. Let `λ μ_c = S / B₀` be the mean mass per flux, and let `h` be a loading function with the same periods and `|h| ≤ √G λ` almost everywhere. Then
`8 π G (λ² E_b + W) = ∫ |g + h B|² + ∫ (G λ² - h²) |B|² ≥ 0`. The integrals are over the cell times the axis, and they converge. `g` and `W` are the gravitational
field and energy of the layer, formed with a potential `u` and its gradient `V` as in `layer_potential_exists`. -/
theorem theorem_layer {G L B₀ S Z₀ lam : ℝ} (hG : 0 < G) (hL : 0 < L) (hB₀ : 0 < B₀) {ρ : E3 → ℝ} {B : E3 → E3} (hlayer : IsLayer L B₀ S Z₀ ρ B)
    (hlam : lam * muCrit G = S / B₀) {h : E3 → ℝ} (hh : IsLoading G ρ B h) (hper : IsLayerPeriodic L h) (hbound : ∀ᵐ x, |h x| ≤ √G * lam)
    {u : E3 → ℝ} {V : E3 → E3} (hu : IsLayerPotential G L ρ u V) :
    IntegrableOn (fun x => ‖layerField G L ρ V x + h x • B x‖ ^ 2) (layerCell L) ∧
    IntegrableOn (fun x => (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2) (layerCell L) ∧
    8 * Real.pi * G * (lam ^ 2 * layerMagEnergy L B₀ B + layerEnergy G L ρ V) =
      (∫ x in layerCell L, ‖layerField G L ρ V x + h x • B x‖ ^ 2) + ∫ x in layerCell L, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 ∧
    0 ≤ (∫ x in layerCell L, ‖layerField G L ρ V x + h x • B x‖ ^ 2) + ∫ x in layerCell L, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 :=
  prove_layer hG hL hB₀ hlayer hlam hh hper hbound hu

/-- Theorem 10 (a). Let `G > 0` and `0 ≤ λ_* < 1`. At every time of a set `I` let the field be `B_ext + b` without divergence, with a measurable `B_ext`,
`|B_ext| ≤ B₀` almost everywhere for a fixed `B₀ ≥ 0`, and `b` square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)` with a fixed mass `M`, let `K ≥ 0`, `U ≥ 0`
and `Q ≤ Q_*` be numbers with `K + U + E_b + W ≤ E₀ + Q`, and let the least possible value of `esssup |h| / √G` for a loading function `h` be at most `λ_*`. Nothing
is assumed about how gas and field move. Then at every time `K + U + (1 - λ_*²) E_b ≤ E₀ + Q_* + C_Φ`, `|W| ≤ λ_*² / (1 - λ_*²) (E₀ + Q_* + C_Φ) + C_Φ`, the mass in
every compact set `A` is at most `√(2 Cap(A) |W| / G)`, that in every closed ball of radius `R > 0` at most `√(2 R |W| / G)`, and no mass gathers in a point or on a
curve of finite length during `I`. `C_Φ` is that of Theorem 2 for `λ_*`. -/
theorem theorem_slip_a {G E₀ B₀ M Qs lams : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hlam₀ : 0 ≤ lams) (hlam : lams < 1) {I : Set ℝ}
    {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} (hρ : ∀ t ∈ I, IsDensity (ρ t)) (hM : ∀ t ∈ I, ∫ x, ρ t x = M)
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U Q : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t) (hQ : ∀ t ∈ I, Q t ≤ Qs)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀ + Q t)
    (hload : ∀ t ∈ I, bestLoad G (ρ t) (fun x => Bext t x + b t x) ≤ ENNReal.ofReal lams) :
    (∀ t ∈ I, K t + U t + (1 - lams ^ 2) * magEnergy (b t) ≤ E₀ + Qs + outerConst G lams B₀ M ∧
      |gravEnergy G (ρ t)| ≤ lams ^ 2 / (1 - lams ^ 2) * (E₀ + Qs + outerConst G lams B₀ M) + outerConst G lams B₀ M ∧
      (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
      ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G)) ∧
    NoGathering I ρ :=
  prove_theorem_slip_a hG hB₀ hlam₀ hlam hρ hM hmeas hext hb hdiv hK hU hQ hE hload

/-- Theorem 10 (a), last sentence. Let `G > 0` and `T > 0`. At every time of `[0, T)` let the field be `B_ext + b` without divergence, with a measurable `B_ext`,
`|B_ext| ≤ B₀` almost everywhere for a fixed `B₀ ≥ 0`, and `b` square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)` with a fixed mass `M`, let `K ≥ 0`, `U ≥ 0`
and `Q ≤ Q_*` be numbers with `K + U + E_b + W ≤ E₀ + Q`, and let `λ(t)` be the least possible value of `esssup |h| / √G`, or `∞` if there is no loading function. If
the upper limit of `λ(t)` for `t → T` is less than 1, there is a time `T₀ < T` such that no mass gathers in a point or on a curve of finite length during `[T₀, T)`.
-/
theorem theorem_slip_a_limsup {G E₀ B₀ M Qs T : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀)
    {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} (hρ : ∀ t ∈ Ico 0 T, IsDensity (ρ t)) (hM : ∀ t ∈ Ico 0 T, ∫ x, ρ t x = M)
    (hmeas : ∀ t ∈ Ico 0 T, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ Ico 0 T, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ Ico 0 T, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ Ico 0 T, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U Q : ℝ → ℝ}
    (hK : ∀ t ∈ Ico 0 T, 0 ≤ K t) (hU : ∀ t ∈ Ico 0 T, 0 ≤ U t) (hQ : ∀ t ∈ Ico 0 T, Q t ≤ Qs) (hT : 0 < T)
    (hE : ∀ t ∈ Ico 0 T, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀ + Q t)
    (hlim : limsup (fun t => bestLoad G (ρ t) (fun x => Bext t x + b t x)) (𝓝[<] T) < 1) :
    ∃ T₀ ∈ Ico 0 T, NoGathering (Ico T₀ T) ρ :=
  prove_theorem_slip_a_limsup hG hB₀ hρ hM hmeas hext hb hdiv hK hU hQ hT hE hlim

/-- Theorem 10 (b), at one time. Let `G > 0`, `λ₁ > 0` and `0 ≤ ω ≤ 1`. Let the field be `B_ext + b` without divergence, with a measurable `B_ext`, `|B_ext| ≤ B₀`
almost everywhere, `B₀ ≥ 0`, and `b` square integrable. Let the cloud have the density `ρ` and a star in it the density `ρ_A ≤ ρ` of the mass `m`, both `≥ 0` and in
`L¹` and `L^(6/5)`, with the gravitational energies `W` and `W_A`. Let `K, U ≥ 0`, `K + U + E_b + W ≤ E₀ + Q` and `K + U - Q ≥ ω |W_A|`. Let `σ` be the gas of the
star rearranged around a centre so that the density decreases outwards, and let `S` be a closed ball around the centre, or the whole space, that holds the mass `M₂`
of `σ`, where `M₂` is the excess mass of the star above `λ₁ μ_c`. With the energy `W₂` of this innermost mass alone,
`(1 - λ₁ √(1 - ω)) √|W_A| ≤ √|W₂| + √(λ₁² max (E₀ + |W| - |W_A|, 0) + C₁)`, where `C₁ = √(2 λ₁) G^(3/4) B₀^(1/2) m^(3/2)`. -/
theorem theorem_slip_b {G E₀ B₀ lam₁ w K U Q : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hlam₁ : 0 < lam₁) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    {ρ ρA σ : E3 → ℝ} {Bext b : E3 → E3} (hρ : IsDensity ρ) (hρA : IsDensity ρA) (hle : ∀ x, ρA x ≤ ρ x)
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hE : K + U + magEnergy b + gravEnergy G ρ ≤ E₀ + Q) (hw : w * |gravEnergy G ρA| ≤ K + U - Q)
    (hσ : IsRearrangement ρA σ) {S : Set E3}
    (hS : S = univ ∨ ∃ R₂ : ℝ, 0 ≤ R₂ ∧ S = Metric.closedBall 0 R₂) (hM₂ : ∫ x in S, σ x = excessMass G lam₁ ρA fun x => Bext x + b x) :
    (1 - lam₁ * √(1 - w)) * √|gravEnergy G ρA| ≤
      √|gravEnergy G (S.indicator σ)| +
        √(lam₁ ^ 2 * max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 + outerConst G lam₁ B₀ (∫ x, ρA x)) :=
  prove_theorem_slip_b hG hB₀ hlam₁ hw₀ hw₁ hρ hρA hle hmeas hext hb hdiv hK hU hE hw hσ hS hM₂

open scoped Manifold Matrix

/-- Theorem 11, in units with `G = c = 1`. The positive mass theorem with charge, a result of others (Bartnik and Chruściel, Theorem 11.9), is assumed, it is the
hypothesis `hBC : ChargedPositiveMass`. Let `M` be a smooth, connected, orientable three-manifold without boundary, with a complete metric `g` in `W^{2,2}_loc`, `K`
in `W^{1,2}_loc` and one end that is asymptotically flat as in (16) of the paper, and let the data satisfy Einstein's constraint equations with an ideal magnetized
fluid of the energy density `e`, the pressure `p`, the rest-mass density `ρ₀` and the velocity `v`, `|v| < 1`. Let the densities of the total energy, the total
momentum and the rest mass `D = γ ρ₀` be integrable, and `h B` in `W^{1,2}_loc`. If `e ≥ 0`, `e² ≥ ρ₀² + p²` and `div (h B) = 4 π D` for a function `h` with
`|h| ≤ 1 - v_⊥`, then the total energy `E` and momentum `P` exist and satisfy `E ≥ √(|P|² + M₀²)`, where `M₀ = ∫ D` is the rest mass, and the total mass
`√(E² - |P|²)` is at least `M₀`. The paper's conditions `div B = 0` and `ρ₀ ≥ 0` are not needed. -/
theorem theorem_gr {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] (hBC : ChargedPositiveMass) [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [MeasurableSpace M]
    [BorelSpace M] (hor : IsOrientable M) {g K : BilinField M} {vol : Measure M} (hg : IsMetric g) (hvol : IsVolume g vol) (hcomp : IsCompleteMetric g)
    {v B : ∀ x : M, TangentSpace (𝓡 3) x} {en p ρ₀ : M → ℝ} (hv : ∀ x, g x (v x) (v x) < 1)
    (hcon : SatisfiesConstraints g K (fluidEnergy g v B en p) (fluidMomentum g v B en p))
    (hi₁ : ∀ x, 0 ≤ en x) (hi₂ : ∀ x, ρ₀ x ^ 2 + p x ^ 2 ≤ en x ^ 2) {h : M → ℝ}
    (hh : ∀ x, |h x| ≤ 1 - perpSpeed g v B x) (hdiv : HasWeakDivOn vol (fun x => h x • B x) fun x => 4 * Real.pi * restDensity g v ρ₀ x)
    (hW : IsW12Field fun x => h x • B x) {e : OpenPartialHomeomorph M E3} {dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} {R₀ : ℝ}
    (hend : IsFlatEnd g K (fun x => h x • B x) e dg R₀) (hen : Integrable (fluidEnergy g v B en p) vol)
    (hmom : Integrable (fun x => coNorm g x (fluidMomentum g v B en p x)) vol) (hD : Integrable (restDensity g v ρ₀) vol) :
    ∃ (E : ℝ) (P : E3), IsTotalEnergy dg E ∧ IsTotalMomentum e K P ∧ √(‖P‖ ^ 2 + (∫ x, restDensity g v ρ₀ x ∂vol) ^ 2) ≤ E ∧
      ∫ x, restDensity g v ρ₀ x ∂vol ≤ √(E ^ 2 - ‖P‖ ^ 2) :=
  prove_theorem_gr hBC hor hg hvol hcomp hv hcon hi₁ hi₂ hh hdiv hW hend hen hmom hD

/-- Lemma 2, the identity, on an open set `Ω` of a chart. Let `e₁, e₂, e₃` be an orthonormal frame of class `C²` with the coefficients `Γ` (class `C¹`) of its
Levi-Civita connection, `c, c₀` the Clifford matrices of the paper, `K` a symmetric tensor and `F` a vector field, both of class `C¹`, and `ψ` a spinor field of
class `C²`. With the connection `∇̂ᵢ = ∇ᵢ + (Kᵢⱼ cⱼ - c(F) cᵢ) c₀ / 2` and its Dirac operator `𝒟̂` the vector field `Uᵢ = Re ⟨ψ, ∇̂ᵢ ψ + cᵢ 𝒟̂ ψ⟩` has the divergence
`|∇̂ψ|² - |𝒟̂ψ|² + ⟨ψ, V ψ⟩`, where `V = (R + τ² - |K|² - 2 |F|²) / 4 + Jⱼ cⱼ c₀ / 2 + (div F) c₀` and `R` is the scalar curvature. -/
theorem lemma_witten_frame {Ω : Set E3} {c : Fin 3 → SpinMat} {c₀ : SpinMat} {e : Fin 3 → E3 → E3}
    {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} (hΩ : IsOpen Ω) (hc : IsClifford c c₀) (hΓ : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x)
    (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) Ω) (hΓ₁ : ∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) {K : Fin 3 → Fin 3 → E3 → ℝ} (hK : ∀ i j, ContDiffOn ℝ 1 (K i j) Ω)
    (hsymm : ∀ i j, ∀ x ∈ Ω, K i j x = K j i x) {F : Fin 3 → E3 → ℝ} (hF : ∀ i, ContDiffOn ℝ 1 (F i) Ω) {ψ : E3 → Spinor} (hψ : ContDiffOn ℝ 2 ψ Ω) {x : E3} (hx : x ∈ Ω) :
    frameDiv e Γ (fun i y => reInner (ψ y) (hatDeriv c c₀ e (spinConn c Γ) K F i ψ y + c i *ᵥ hatDirac c c₀ e (spinConn c Γ) K F ψ y)) x =
      ∑ i, reInner (hatDeriv c c₀ e (spinConn c Γ) K F i ψ x) (hatDeriv c c₀ e (spinConn c Γ) K F i ψ x) -
          reInner (hatDirac c c₀ e (spinConn c Γ) K F ψ x) (hatDirac c c₀ e (spinConn c Γ) K F ψ x) +
        reInner (ψ x) (wittenV c c₀ e Γ K F (frameScalar e Γ) x *ᵥ ψ x) :=
  prove_lemma_witten_frame hΩ hc hΓ hfr htor he hΓ₁ hK hsymm hF hψ hx

/-- Lemma 2, the lowest eigenvalue. For Clifford matrices `c, c₀` as in the paper, every frame `e` with coefficients `Γ`, all `K`, `F`, `R` and every point `x`, the
number `m = (R + τ² - |K|² - 2 |F|²) / 4 - √(|J|² + 4 (div F)²) / 2` is the lowest eigenvalue of the matrix `V` of Lemma 2: `⟨ψ, V ψ⟩ ≥ m |ψ|²` for every spinor `ψ`,
and `V ψ = m ψ` for some `ψ ≠ 0`. -/
theorem lemma_witten_eigenvalue {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (R : E3 → ℝ) (x : E3) :
    let m := wittenScalar K F R x - √(∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2) / 2
    (∀ ψ : Spinor, m * reInner ψ ψ ≤ reInner ψ (wittenV c c₀ e Γ K F R x *ᵥ ψ)) ∧ ∃ ψ : Spinor, ψ ≠ 0 ∧ wittenV c c₀ e Γ K F R x *ᵥ ψ = (m : ℂ) • ψ :=
  prove_lemma_witten_eigenvalue hc e Γ K F R x

end MagneticThreshold
