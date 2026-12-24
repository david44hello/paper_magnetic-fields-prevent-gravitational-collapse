-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# Below a sharp mass-to-flux threshold, magnetic fields prevent gravitational collapse to a point

The definitions and the compared theorems. This file imports Mathlib only and has open proofs. The library in `MagneticThreshold/` proves the theorems, in
`MagneticThreshold/Paper/Main.lean`. The names `λ` and `Λ` of the paper are written `lam`. `E3` is space, integrals are Lebesgue integrals, and `∫⁻` has values in `[0, ∞]`.
An integral of a function that is not integrable has the value 0 in Lean, so the structures and the theorems below ask for integrability where it matters. The definitions have their usual meaning for `G > 0`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ### Clouds, fields, loads and energies (Sections 2 to 4) -/

/-- Euclidean space of three dimensions. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The Euclidean plane. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- A test function: smooth with compact support. -/
def IsTest {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
/-- `div F = f` in the weak sense: both are locally integrable and `∫ F · ∇φ = -∫ f φ` for every test function `φ`. -/
def HasWeakDiv {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable F ∧ LocallyIntegrable f ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTest φ → ∫ x, fderiv ℝ φ x (F x) = -∫ x, f x * φ x
/-- A loading function of the density `ρ` in the field `B`: an essentially bounded function `h`, measurable up to a null set, with `div (h B) = 4 π G ρ`
in the weak sense. -/
structure IsLoading (G : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) (h : E3 → ℝ) : Prop where
  bounded : MemLp h ∞ volume
  div_eq : HasWeakDiv (fun x => h x • B x) (fun x => 4 * Real.pi * G * ρ x)
/-- `Ψ` is the flow of the field `B`: `Ψ 0 x = x` and `∂ₛ Ψ s x = B (Ψ s x)` for all real `s`. -/
structure IsFlow (B : E3 → E3) (Ψ : ℝ → E3 → E3) : Prop where
  zero : ∀ x, Ψ 0 x = x
  deriv : ∀ s x, HasDerivAt (fun t => Ψ t x) (B (Ψ s x)) s
/-- The mass per flux of the line through `x`: the integral of `ρ ≥ 0` along the flow, a number in `[0, ∞]`. -/
def massPerFlux (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : ℝ≥0∞ :=
  ∫⁻ s, ENNReal.ofReal (ρ (Ψ s x))
/-- The critical mass per flux `1 / (2 π √G)`. -/
def muCrit (G : ℝ) : ℝ := 1 / (2 * Real.pi * √G)
/-- The largest mass per flux over all lines (essential supremum) in units of the critical one, a number in `[0, ∞]`. -/
def loadRatio (G : ℝ) (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) : ℝ≥0∞ :=
  essSup (massPerFlux ρ Ψ) volume / ENNReal.ofReal (muCrit G)
/-- A field of the kind of Section 2: bounded, Lipschitz and free of divergence. -/
structure IsRegularField (B : E3 → E3) : Prop where
  bounded : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K B
  div_eq : HasWeakDiv B 0
/-- The densities of the paper: nonnegative, integrable, and in `L^(6/5)`. -/
structure IsDensity (ρ : E3 → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  memLp : MemLp ρ (6 / 5) volume
/-- The gravitational field `g x = -G ∫ ρ y (x - y) / |x - y|³ dy`. For a density of the paper it is minus the weak gradient of the potential. -/
def gravField (G : ℝ) (ρ : E3 → ℝ) (x : E3) : E3 :=
  -G • ∫ y, (ρ y / ‖x - y‖ ^ 3) • (x - y)
/-- The gravitational energy `W = -(8 π G)⁻¹ ∫ |g|²` of a density of the paper. -/
def gravEnergy (G : ℝ) (ρ : E3 → ℝ) : ℝ :=
  -(1 / (8 * Real.pi * G)) * ∫ x, ‖gravField G ρ x‖ ^ 2
/-- The energy `(8 π)⁻¹ ∫ |B|²` of a square integrable magnetic field. -/
def magEnergy {n : ℕ} (B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  1 / (8 * Real.pi) * ∫ x, ‖B x‖ ^ 2
/-- The constant `C_Φ = √(2 λ) G^(3/4) B₀^(1/2) M^(3/2)` of the outer field. -/
def outerConst (G lam B₀ M : ℝ) : ℝ :=
  √(2 * lam) * G ^ (3 / 4 : ℝ) * √B₀ * M ^ (3 / 2 : ℝ)
/-- The Newtonian capacity of a compact set: `(4 π)⁻¹` times the infimum of `∫ |∇φ|²` over all test functions `φ ≥ 0` with `φ ≥ 1` on it.
It is used for compact sets only. (For a set on which no test function is at least 1 the infimum is over the empty set.) -/
def newtonCapacity (A : Set E3) : ℝ :=
  1 / (4 * Real.pi) *
    sInf {c : ℝ | ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ A, 1 ≤ φ x) ∧ c = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}
/-- `X` is a deformation of space with the inverse `Y`: both are Lipschitz, and the determinant of `DX` is positive almost everywhere. -/
structure IsDeformation {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  lipschitz : ∃ K : ℝ≥0, LipschitzWith K X
  lipschitz_inv : ∃ K : ℝ≥0, LipschitzWith K Y
  left_inv : Function.LeftInverse Y X
  right_inv : Function.RightInverse Y X
  det_pos : ∀ᵐ a, 0 < (fderiv ℝ X a).det
/-- The density `ρ` is the density `ρ₀` carried along by `X`: `ρ (X a) = ρ₀ a / det DX a` for almost every `a`. -/
def CarriesDensity {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ρ₀ ρ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ᵐ a, ρ (X a) = ρ₀ a / (fderiv ℝ X a).det
/-- The field `B` is the field `B₀` carried along by `X` with its flux: `B (X a) = DX a (B₀ a) / det DX a` for almost every `a`. -/
def CarriesField {n : ℕ} (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (B₀ B : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ᵐ a, B (X a) = ((fderiv ℝ X a).det)⁻¹ • fderiv ℝ X a (B₀ a)
/-- A cloud moves as in Proposition 1 during the set `I` of times: at each time the map from the first positions to the present
ones is a deformation, and it carries mass and flux along. -/
structure IsFrozenMotion (I : Set ℝ) (ρ₀ : E3 → ℝ) (B₀ : E3 → E3) (X Y : ℝ → E3 → E3) (ρ : ℝ → E3 → ℝ) (B : ℝ → E3 → E3) : Prop where
  deformation : ∀ t ∈ I, IsDeformation (X t) (Y t)
  density : ∀ t ∈ I, CarriesDensity (X t) ρ₀ (ρ t)
  field : ∀ t ∈ I, CarriesField (X t) B₀ (B t)
/-- No mass of the integrable densities `ρ t` gathers in a point or on a curve of finite length during the set `I` of times: for every `m > 0` there is a radius
`r` such that at no time of `I` a ball of radius `r` holds the mass `m`, and for every curve of finite length (the image of `[0, 1]` under a Lipschitz map)
there is an `r` such that at no time of `I` the points within the distance `r` of the curve hold the mass `m`. -/
def NoGathering (I : Set ℝ) (ρ : ℝ → E3 → ℝ) : Prop :=
  (∀ m : ℝ, 0 < m → ∃ r : ℝ, 0 < r ∧ ∀ t ∈ I, ∀ x : E3, ∫ y in Metric.closedBall x r, ρ t y < m) ∧
  (∀ γ : ℝ → E3, (∃ K : ℝ≥0, LipschitzWith K γ) → ∀ m : ℝ, 0 < m →
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ I, ∫ y in Metric.cthickening r (γ '' Icc 0 1), ρ t y < m)

/-! ### Prescribed loads, excess mass and rearrangement (Sections 6, 8 and 10) -/

/-- The unit vector along the third axis. -/
def ez : E3 := EuclideanSpace.single 2 1
/-- The point over `ξ` at the height `z`. -/
def overPoint (ξ : E2) (z : ℝ) : E3 := !₂[ξ 0, ξ 1, z]
/-- The class `𝒞(m)` of Section 6. The field `B` is the image of the uniform field `B₀ e_z` under a smooth deformation `X` of space
(with the smooth inverse `Y`) that is the identity outside a bounded set, with the flux frozen in. The gas is any density whose mass per
flux, on the line that comes from the vertical line over `ξ`, is `m ξ` for almost every `ξ`. -/
def InLoadClass (B₀ : ℝ) (m : E2 → ℝ) (ρ : E3 → ℝ) (B : E3 → E3) : Prop :=
  IsDensity ρ ∧ ∃ X Y : E3 → E3, ContDiff ℝ ∞ X ∧ ContDiff ℝ ∞ Y ∧ Function.LeftInverse Y X ∧ Function.RightInverse Y X ∧
    (∃ R : ℝ, ∀ a, R ≤ ‖a‖ → X a = a) ∧
    (∀ a, B (X a) = ((fderiv ℝ X a).det)⁻¹ • fderiv ℝ X a (B₀ • ez)) ∧
    ∃ Ψ : ℝ → E3 → E3, IsFlow B Ψ ∧ ∀ᵐ ξ : E2, massPerFlux ρ Ψ (X (overPoint ξ 0)) = ENNReal.ofReal (m ξ)
/-- The energy `E_b + W` of a state in the uniform outer field `B₀ e_z`. -/
def stateEnergy (G B₀ : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) : ℝ :=
  magEnergy (fun x => B x - B₀ • ez) + gravEnergy G ρ
/-- For `G, λ₁ > 0` the share `ϑ = min (1, λ₁ μ_c / μ)` that each line may keep, with the value `1` where `μ = 0` and `0` where `μ = ∞`. -/
def keptShare (G lam₁ : ℝ) (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : ℝ :=
  (min 1 (ENNReal.ofReal (lam₁ * muCrit G) / massPerFlux ρ Ψ x)).toReal
/-- The set of all masses `M ≥ 0` that the internal energy `3 κ ∫ ρ^(4/3)` can hold without a field: `|W ρ| ≤ 3 κ ∫ ρ^(4/3)` for
every density `ρ` of the mass `M` for which the right-hand side is finite. -/
def heldMasses (G κ : ℝ) : Set ℝ :=
  {M : ℝ | 0 ≤ M ∧ ∀ ρ : E3 → ℝ, IsDensity ρ → Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) → ∫ x, ρ x = M →
    |gravEnergy G ρ| ≤ 3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)}
/-- `M_Ch`, for `G, κ > 0` the largest mass that the internal energy `3 κ ∫ ρ^(4/3)` can hold without a field
(`chandrasekhar_inequality` proves that there is a largest one). -/
def chandraMass (G κ : ℝ) : ℝ := sSup (heldMasses G κ)
/-- The parts `ρ₁` of the density `ρ` that have a loading function `h` with `|h| ≤ √G λ₁` in the field `B`. -/
def IsLightPart (G lam₁ : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) (ρ₁ : E3 → ℝ) : Prop :=
  AEStronglyMeasurable ρ₁ volume ∧ (∀ x, 0 ≤ ρ₁ x ∧ ρ₁ x ≤ ρ x) ∧
    ∃ h : E3 → ℝ, IsLoading G ρ₁ B h ∧ ∀ᵐ x, |h x| ≤ √G * lam₁
/-- The excess mass above `λ₁ μ_c`: the infimum of the masses that have to be taken away from `ρ` so that the rest has a loading function
with `|h| ≤ √G λ₁`. For `G, λ₁ > 0`, a locally integrable field and a density of the paper it is attained (`excessMass_attained`). -/
def excessMass (G lam₁ : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) : ℝ :=
  sInf {m : ℝ | ∃ ρ₁ : E3 → ℝ, IsLightPart G lam₁ ρ B ρ₁ ∧ m = ∫ x, (ρ x - ρ₁ x)}
/-- `σ` is the gas of `ρ` rearranged around the origin so that the density decreases outwards, with the same volume for each density.
The value at the origin itself is free, because the density may be unbounded there. -/
structure IsRearrangement (ρ σ : E3 → ℝ) : Prop where
  measurable : Measurable σ
  nonneg : ∀ x, 0 ≤ σ x
  decreasing : ∀ x y, 0 < ‖x‖ → ‖x‖ ≤ ‖y‖ → σ y ≤ σ x
  volume_eq : ∀ c : ℝ, 0 < c → volume {x | c < σ x} = volume {x | c < ρ x}
/-- The infimum of `esssup |h| / √G` over all loading functions `h`, and `∞` if there is none. If `G > 0`, `ρ` and `B` are locally
integrable and there is a loading function, it is attained (`bestLoad_attained`). -/
def bestLoad (G : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) : ℝ≥0∞ :=
  (⨅ h : {h : E3 → ℝ // IsLoading G ρ B h}, eLpNorm h.1 ∞ volume) / ENNReal.ofReal (√G)

/-! ### The thin disk (Proposition 2) -/

/-- The surface density `3 M / (2 π a²) √(1 - r² / a²)` of the disk of mass `M` and radius `a`, zero outside the disk. -/
def diskSurface (M a : ℝ) (ξ : E2) : ℝ := 3 * M / (2 * Real.pi * a ^ 2) * √(1 - ‖ξ‖ ^ 2 / a ^ 2)
/-- The gravitational field of the disk off its plane. -/
def diskGrav (G M a : ℝ) (x : E3) : E3 :=
  -G • ∫ ξ : E2, (diskSurface M a ξ / ‖x - overPoint ξ 0‖ ^ 3) • (x - overPoint ξ 0)
/-- The magnetic field `-sgn(z) g / (√G λ)`. -/
def diskMag (G lam M a : ℝ) (x : E3) : E3 := -(Real.sign (x 2) / (√G * lam)) • diskGrav G M a x
/-- The constant `k = (3 π / 4) (1 - 1 / λ²) G M` of the equation of motion. -/
def diskRate (G lam M : ℝ) : ℝ := 3 * Real.pi / 4 * (1 - 1 / lam ^ 2) * G * M
/-- `a` is a radius of the disk that obeys the equation of motion `a'' = -k / a²` on the interval `[0, T)`, with the first velocity `v`. -/
structure IsDiskMotion (k T : ℝ) (a a' : ℝ → ℝ) (a₀ v : ℝ) : Prop where
  start : a 0 = a₀ ∧ a' 0 = v
  pos : ∀ t ∈ Ico 0 T, 0 < a t
  deriv : ∀ t ∈ Ico 0 T, HasDerivWithinAt a (a' t) (Ici 0) t
  second : ∀ t ∈ Ico 0 T, HasDerivWithinAt a' (-k / a t ^ 2) (Ici 0) t

/-! ### Filaments (Section 7) -/

/-- The unit vector along the second axis of the plane. -/
def ey : E2 := EuclideanSpace.single 1 1
/-- The label of the field line through `x`, the value of the flux function: `B₀` times the first coordinate of the point of the
uniform field that has been carried to `x`. -/
def lineLabel (B₀ : ℝ) (Y : E2 → E2) (x : E2) : ℝ := B₀ * (Y x) 0
/-- A state of the filament. The field `B` is the image of the uniform field `B₀ e₂` under the deformation `X` of the plane (with the
inverse `Y`), and it differs from it by a square integrable field. The gas has the density `ρ ≥ 0`, and the bundle of lines with the
labels in `[p, q]` carries the mass `∫_p^q μ`. The area, the thermal energy and the gravitational energy are finite, that is, the integrals
converge absolutely. -/
structure IsFilament (B₀ : ℝ) (μ : ℝ → ℝ) (ρ : E2 → ℝ) (B X Y : E2 → E2) : Prop where
  deformation : IsDeformation X Y
  field : CarriesField X (fun _ => B₀ • ey) B
  field_sq : MemLp (fun x => B x - B₀ • ey) 2 volume
  nonneg : ∀ x, 0 ≤ ρ x
  integrable : Integrable ρ
  load : ∀ p q : ℝ, p ≤ q → ∫ x in {x | lineLabel B₀ Y x ∈ Icc p q}, ρ x = ∫ s in p..q, μ s
  area : volume {x | 0 < ρ x} < ⊤
  thermal : Integrable fun x => ρ x * Real.log (ρ x)
  gravity : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖) (volume.prod volume)
/-- The energy `F` of a state: thermal energy, work against the outer pressure, energy of the change of the field, and gravity.
Densities and lengths under a logarithm are measured in the units `ρs` and `ls`. -/
def filamentEnergy (G cs Pe ρs ls B₀ : ℝ) (ρ : E2 → ℝ) (B : E2 → E2) : ℝ :=
  cs ^ 2 * (∫ x, ρ x * Real.log (ρ x / ρs)) + Pe * volume.real {x | 0 < ρ x} + magEnergy (fun x => B x - B₀ • ey) +
    G * ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log (‖p.1 - p.2‖ / ls) ∂(volume.prod volume)
/-- The mass per length of the bundle of lines with the labels between `p ≤ q`, for an integrable load `μ`. -/
def bundleMass (μ : ℝ → ℝ) (p q : ℝ) : ℝ := ∫ s in p..q, μ s
/-- The condition on the load that allows a finite energy: `∫ μ (ln₊ μ + ln₊ |q|) dq < ∞`. -/
def IsAdmissibleLoad (μ : ℝ → ℝ) : Prop :=
  Integrable fun q => μ q * (Real.posLog (μ q) + Real.posLog q)

/-! ### Layers (Section 9) -/

/-- The square cell of side `L` in the plane. -/
def planeCell (L : ℝ) : Set E2 := {ξ | ξ 0 ∈ Ico 0 L ∧ ξ 1 ∈ Ico 0 L}
/-- The cell times the vertical axis. -/
def layerCell (L : ℝ) : Set E3 := {x | x 0 ∈ Ico 0 L ∧ x 1 ∈ Ico 0 L}
/-- Periodic in `x` and `y` with the period `L`. -/
def IsLayerPeriodic {F : Type*} (L : ℝ) (f : E3 → F) : Prop :=
  ∀ x, f (x + EuclideanSpace.single 0 L) = f x ∧ f (x + EuclideanSpace.single 1 L) = f x
/-- The mean of a function over the cell at the height `z`, if it is integrable there. -/
def planeMean (L : ℝ) (f : E3 → ℝ) (z : ℝ) : ℝ := (L ^ 2)⁻¹ * ∫ ξ in planeCell L, f (overPoint ξ z)
/-- The gas and the field of a layer: everything is periodic, the gas has the mean surface density `S`, lies in `|z| < Z₀` and has a density
`ρ ≥ 0` in `L^(6/5)` of the cell; the field is bounded, has no divergence and differs from `B₀ e_z` by a field that is square integrable on the
cell times the axis. -/
structure IsLayer (L B₀ S Z₀ : ℝ) (ρ : E3 → ℝ) (B : E3 → E3) : Prop where
  periodic : IsLayerPeriodic L ρ
  nonneg : ∀ x, 0 ≤ ρ x
  memLp : MemLp ρ (6 / 5) (volume.restrict (layerCell L))
  integrable : IntegrableOn ρ (layerCell L)
  support : ∀ x, Z₀ ≤ |x 2| → ρ x = 0
  mass : ∫ x in layerCell L, ρ x = S * L ^ 2
  field_periodic : IsLayerPeriodic L B
  field_bounded : ∃ C : ℝ, ∀ x, ‖B x‖ ≤ C
  field_div : HasWeakDiv B 0
  field_sq : MemLp (fun x => B x - B₀ • ez) 2 (volume.restrict (layerCell L))
/-- `u` is minus the potential of the part `ρ - ρ̄` of the density that is left when its mean over the planes is taken away, and `V` is its gradient:
both are periodic and square integrable on the cell times the axis, `V` is the weak gradient of `u`, `div V = -4 π G (ρ - ρ̄)`, and `u` has the mean zero
on almost every plane. -/
structure IsLayerPotential (G L : ℝ) (ρ : E3 → ℝ) (u : E3 → ℝ) (V : E3 → E3) : Prop where
  periodic : IsLayerPeriodic L u
  grad_periodic : IsLayerPeriodic L V
  memLp : MemLp u 2 (volume.restrict (layerCell L))
  grad_memLp : MemLp V 2 (volume.restrict (layerCell L))
  weak_grad : LocallyIntegrable u ∧ ∀ φ : E3 → ℝ, IsTest φ → ∀ v : E3, ∫ x, u x * fderiv ℝ φ x v = -∫ x, ⟪V x, v⟫ * φ x
  div_eq : HasWeakDiv V fun x => -(4 * Real.pi * G) * (ρ x - planeMean L ρ (x 2))
  mean_zero : ∀ᵐ z, planeMean L u z = 0
/-- The gravitational field of the layer: `∇u - 2 π G ∫ ρ̄ z' sgn (z - z') dz' e_z`. -/
def layerField (G L : ℝ) (ρ : E3 → ℝ) (V : E3 → E3) (x : E3) : E3 :=
  V x - (2 * Real.pi * G * ∫ z', planeMean L ρ z' * Real.sign (x 2 - z')) • ez
/-- The gravitational energy per cell. For a flat sheet of constant surface density it tends to zero with the thickness (this is not proved here). -/
def layerEnergy (G L : ℝ) (ρ : E3 → ℝ) (V : E3 → E3) : ℝ :=
  Real.pi * G * L ^ 2 * (∫ z, ∫ z', planeMean L ρ z * planeMean L ρ z' * |z - z'|) -
    1 / (8 * Real.pi * G) * ∫ x in layerCell L, ‖V x‖ ^ 2
/-- The energy of the change of the field per cell. -/
def layerMagEnergy (L B₀ : ℝ) (B : E3 → E3) : ℝ := 1 / (8 * Real.pi) * ∫ x in layerCell L, ‖B x - B₀ • ez‖ ^ 2

/-! ### General relativity (Section 11) -/

section Relativity

open Manifold

/-- `f'` is the weak derivative of `f` in the direction `v` on the open set `U`. -/
def HasWeakDerivOn (U : Set E3) (v : E3) (f f' : E3 → ℝ) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn f' U ∧
    ∀ φ : E3 → ℝ, IsTest φ → tsupport φ ⊆ U → ∫ y, f y * fderiv ℝ φ y v = -∫ y, f' y * φ y
/-- `f` is square integrable near every point of `U`. -/
def IsSqLocOn (U : Set E3) (f : E3 → ℝ) : Prop := LocallyIntegrableOn (fun y => f y ^ 2) U ∧ AEStronglyMeasurable f (volume.restrict U)
/-- The `i`-th unit vector. -/
def ei (i : Fin 3) : E3 := EuclideanSpace.single i 1
variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]
/-- The tangent vector at `e.symm y` that belongs to the coordinate direction `v` of the chart `e`, for `y` in its image. -/
def coordVec (e : OpenPartialHomeomorph M E3) (y v : E3) : TangentSpace (𝓡 3) (e.symm y) := mfderiv (𝓡 3) (𝓡 3) e.symm y v
/-- A field of bilinear forms on the tangent spaces. -/
abbrev BilinField (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] := ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x →L[ℝ] ℝ
/-- The components of a field of bilinear forms in a chart. -/
def comp₂ (e : OpenPartialHomeomorph M E3) (T : BilinField M) (i j : Fin 3) (y : E3) : ℝ :=
  T (e.symm y) (coordVec e y (ei i)) (coordVec e y (ei j))
/-- The components of a vector field in a chart. -/
def comp₁ (e : OpenPartialHomeomorph M E3) (F : ∀ x : M, TangentSpace (𝓡 3) x) (i : Fin 3) (y : E3) : ℝ :=
  let w : E3 := mfderiv (𝓡 3) (𝓡 3) e (e.symm y) (F (e.symm y))
  w i
/-- `g` is a Riemannian metric: symmetric and positive definite at every point. -/
def IsMetric (g : BilinField M) : Prop := ∀ x, (∀ v w, g x v w = g x w v) ∧ ∀ v, v ≠ 0 → 0 < g x v v
/-- The matrix of a metric in a chart. -/
def gMat (e : OpenPartialHomeomorph M E3) (g : BilinField M) (y : E3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => comp₂ e g i j y
/-- `vol` is the volume measure of `g`: in every chart it has the density `√(det g)` with respect to Lebesgue measure. -/
def IsVolume [MeasurableSpace M] (g : BilinField M) (vol : Measure M) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∀ A ⊆ e.source, MeasurableSet A →
    vol A = ∫⁻ y in e '' A, ENNReal.ofReal √(gMat e g y).det
/-- The first and second weak derivatives of the components of `g` in a chart: `dg k i j = ∂ₖ gᵢⱼ`, `ddg l k i j = ∂ₗ ∂ₖ gᵢⱼ`. All are square integrable
near every point, and `g` is continuous. This is `g ∈ W^{2,2}_loc`. -/
structure IsMetricJet (e : OpenPartialHomeomorph M E3) (g : BilinField M) (dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (ddg : Fin 3 → Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) : Prop where
  cont : ∀ i j, ContinuousOn (comp₂ e g i j) e.target
  first : ∀ k i j, HasWeakDerivOn e.target (ei k) (comp₂ e g i j) (dg k i j) ∧ IsSqLocOn e.target (dg k i j)
  second : ∀ l k i j, HasWeakDerivOn e.target (ei l) (dg k i j) (ddg l k i j) ∧ IsSqLocOn e.target (ddg l k i j)
section Curvature
variable (e : OpenPartialHomeomorph M E3) (g : BilinField M) (dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
  (ddg : Fin 3 → Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
/-- The inverse metric. -/
def gInv (i j : Fin 3) (y : E3) : ℝ := (gMat e g y)⁻¹ i j
/-- The Christoffel symbols with all indices down: `Γ_{l,ij} = (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ) / 2`. -/
def chrLow (l i j : Fin 3) (y : E3) : ℝ := (dg i j l y + dg j i l y - dg l i j y) / 2
/-- The Christoffel symbols `Γᵏᵢⱼ`. -/
def chr (k i j : Fin 3) (y : E3) : ℝ := ∑ l, gInv e g k l y * chrLow dg l i j y
/-- The derivative `∂ₘ Γᵏᵢⱼ`, with `∂ₘ gᵏˡ = -gᵏᵃ gˡᵇ ∂ₘ g_{ab}`. -/
def dChr (m k i j : Fin 3) (y : E3) : ℝ :=
  ∑ l, (gInv e g k l y * ((ddg m i j l y + ddg m j i l y - ddg m l i j y) / 2) -
    (∑ a, ∑ b, gInv e g k a y * gInv e g l b y * dg m a b y) * chrLow dg l i j y)
/-- The Ricci tensor `Rᵢⱼ = ∂ₖ Γᵏᵢⱼ - ∂ⱼ Γᵏᵢₖ + Γᵏₖₗ Γˡᵢⱼ - Γᵏⱼₗ Γˡᵢₖ`. -/
def ricci (i j : Fin 3) (y : E3) : ℝ :=
  ∑ k, (dChr e g dg ddg k k i j y - dChr e g dg ddg j k i k y +
    ∑ l, (chr e g dg k k l y * chr e g dg l i j y - chr e g dg k j l y * chr e g dg l i k y))
/-- The scalar curvature. -/
def scalarCurv (y : E3) : ℝ := ∑ i, ∑ j, gInv e g i j y * ricci e g dg ddg i j y
/-- The trace of a field of bilinear forms. -/
def trForm (T : BilinField M) (y : E3) : ℝ := ∑ i, ∑ j, gInv e g i j y * comp₂ e T i j y
/-- The square of the norm of a field of bilinear forms. -/
def sqForm (T : BilinField M) (y : E3) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, gInv e g i k y * gInv e g j l y * comp₂ e T i j y * comp₂ e T k l y
/-- The divergence `∇ᵃ (K_{ia} - τ g_{ia})` of the momentum constraint, where `dK m i j = ∂ₘ Kᵢⱼ` and `τ` is the trace of `K`. -/
def momentumDiv (K : BilinField M) (dK : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (i : Fin 3) (y : E3) : ℝ :=
  (∑ a, ∑ b, gInv e g a b y * (dK b i a y - ∑ c, (chr e g dg c b i y * comp₂ e K c a y + chr e g dg c b a y * comp₂ e K i c y))) -
    ∑ a, ∑ b, (gInv e g a b y * dK i a b y - (∑ c, ∑ d, gInv e g a c y * gInv e g b d y * dg i c d y) * comp₂ e K a b y)
end Curvature
/-- The initial data `(M, g, K)` satisfy the constraint equations of Einstein with the energy density `ε` and the momentum density `j` (a covector field):
`g ∈ W^{2,2}_loc`, `K ∈ W^{1,2}_loc` symmetric, and in every chart `16 π ε = R + τ² - |K|²` and `8 π jᵢ = ∇ᵃ (K_{ia} - τ g_{ia})` almost everywhere. -/
def SatisfiesConstraints (g K : BilinField M) (ε : M → ℝ) (j : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] ℝ) : Prop :=
  (∀ x v w, K x v w = K x w v) ∧
  ∀ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ dg ddg dK, IsMetricJet e g dg ddg ∧
    (∀ i j, IsSqLocOn e.target (comp₂ e K i j)) ∧
    (∀ m i j, HasWeakDerivOn e.target (ei m) (comp₂ e K i j) (dK m i j) ∧ IsSqLocOn e.target (dK m i j)) ∧
    (∀ᵐ y, y ∈ e.target → 16 * Real.pi * ε (e.symm y) = scalarCurv e g dg ddg y + trForm e g K y ^ 2 - sqForm e g K y) ∧
    ∀ i, ∀ᵐ y, y ∈ e.target → 8 * Real.pi * j (e.symm y) (coordVec e y (ei i)) = momentumDiv e g dg K dK i y
/-- `div F = f` weakly with respect to the volume `vol`, for locally integrable `F` and `f`. -/
def HasWeakDivOn [MeasurableSpace M] (vol : Measure M) (F : ∀ x : M, TangentSpace (𝓡 3) x) (f : M → ℝ) : Prop :=
  ∀ φ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ → HasCompactSupport φ → ∫ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ x (F x) ∂vol = -∫ x, f x * φ x ∂vol
/-- The components of the vector field `F` have weak derivatives that are square integrable near every point: `F ∈ W^{1,2}_loc`. -/
def IsW12Field (F : ∀ x : M, TangentSpace (𝓡 3) x) : Prop :=
  ∀ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∀ i, IsSqLocOn e.target (comp₁ e F i) ∧
    ∀ k, ∃ dF, HasWeakDerivOn e.target (ei k) (comp₁ e F i) dF ∧ IsSqLocOn e.target dF
/-- The flux of the locally integrable field `J` through large spheres tends to `c`, in the mean over radii: for every smooth weight `-θ'` with `θ = 1` up to
`1` and `θ = 0` from `2` on, the mean of the fluxes through the spheres of the radii between `r` and `2 r` tends to `c` as `r → ∞`. -/
def HasFluxAtInfinity (J : E3 → E3) (c : ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → (∀ s, s ≤ 1 → θ s = 1) → (∀ s, 2 ≤ s → θ s = 0) →
    Tendsto (fun r : ℝ => ∫ y, -(deriv θ (‖y‖ / r) / r) * ⟪J y, ‖y‖⁻¹ • y⟫) atTop (𝓝 c)
/-- The chart `e` describes an end of `M`, the only one: its image is the outside of a ball, what is left of `M` inside every large
coordinate sphere is compact, every compact set of `M` reaches only a bounded part of the end, and in this chart the metric, its derivatives, `K` and the field `F` fall off as in the theorem of Bartnik and Chruściel. -/
structure IsFlatEnd (g K : BilinField M) (F : ∀ x : M, TangentSpace (𝓡 3) x) (e : OpenPartialHomeomorph M E3)
    (dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (R₀ : ℝ) : Prop where
  pos : 0 < R₀
  chart : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M
  target : e.target = {y | R₀ < ‖y‖}
  compact_core : ∀ r : ℝ, R₀ < r → IsCompact (e.source ∩ {x | r < ‖e x‖})ᶜ
  leaves : ∀ A : Set M, IsCompact A → ∃ r : ℝ, ∀ x ∈ A ∩ e.source, ‖e x‖ ≤ r
  deriv : ∀ k i j, HasWeakDerivOn e.target (ei k) (comp₂ e g i j) (dg k i j)
  metric_sq : ∀ i j, IntegrableOn (fun y => (‖y‖⁻¹ * (comp₂ e g i j y - if i = j then 1 else 0)) ^ 2) {y | 2 * R₀ < ‖y‖}
  deriv_sq : ∀ k i j, IntegrableOn (fun y => dg k i j y ^ 2) {y | 2 * R₀ < ‖y‖}
  second_sq : ∀ i j, IntegrableOn (fun y => comp₂ e K i j y ^ 2) {y | 2 * R₀ < ‖y‖}
  field_sq : ∀ i, IntegrableOn (fun y => comp₁ e F i y ^ 2) {y | 2 * R₀ < ‖y‖}
  deriv_decay : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ᵐ y, R ≤ ‖y‖ → ∀ k i j, |dg k i j y| ≤ ε * ‖y‖ ^ (-(3 / 2) : ℝ)
  second_decay : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ᵐ y, R ≤ ‖y‖ → ∀ i j, |comp₂ e K i j y| ≤ ε * ‖y‖ ^ (-(3 / 2) : ℝ)
  field_decay : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ᵐ y, R ≤ ‖y‖ → ∀ i, |comp₁ e F i y| ≤ ε * ‖y‖⁻¹
/-- `E` is the total energy: the flux of `(16 π)⁻¹ (∂ⱼ gᵢⱼ - ∂ᵢ gⱼⱼ)` at infinity. -/
def IsTotalEnergy (dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (E : ℝ) : Prop :=
  HasFluxAtInfinity (fun y => WithLp.toLp 2 fun i => (16 * Real.pi)⁻¹ * ∑ j, (dg j i j y - dg i j j y)) E
/-- `P` is the total momentum: `Pₖ` is the flux of `(8 π)⁻¹ (Kᵢₖ - δᵢₖ Kⱼⱼ)` at infinity. -/
def IsTotalMomentum (e : OpenPartialHomeomorph M E3) (K : BilinField M) (P : E3) : Prop :=
  ∀ k, HasFluxAtInfinity (fun y => WithLp.toLp 2 fun i =>
    (8 * Real.pi)⁻¹ * (comp₂ e K i k y - if i = k then ∑ j, comp₂ e K j j y else 0)) (P k)
/-- `Q` is the charge of the field `F`: the flux of `(4 π)⁻¹ √(det g) F` at infinity. -/
def IsTotalCharge (e : OpenPartialHomeomorph M E3) (g : BilinField M) (F : ∀ x : M, TangentSpace (𝓡 3) x) (Q : ℝ) : Prop :=
  HasFluxAtInfinity (fun y => WithLp.toLp 2 fun i => (4 * Real.pi)⁻¹ * √(gMat e g y).det * comp₁ e F i y) Q
/-- `M` is orientable: some family of charts that covers `M` has coordinate changes with positive determinant. -/
def IsOrientable (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] : Prop :=
  ∃ A ⊆ IsManifold.maximalAtlas (𝓡 3) ∞ M, (∀ x : M, ∃ e ∈ A, x ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ y ∈ (e.symm.trans e').source, 0 < (fderiv ℝ (e.symm.trans e') y).det
/-- The length of a curve is measured with `g`; `M` is complete if every continuously differentiable curve on `[0, ∞)` that leaves all compact sets has infinite
length. -/
def IsCompleteMetric (g : BilinField M) : Prop :=
  ∀ c : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) 1 c (Ici 0) → (∀ A : Set M, IsCompact A → ∃ t₀, ∀ t ≥ t₀, c t ∉ A) →
    ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal √(g (c t) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) c (Ici 0) t (1 : ℝ)) (mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3) c (Ici 0) t (1 : ℝ))) = ⊤
/-- The norm of a covector with respect to a metric `g`: the largest value on vectors of length at most 1. -/
def coNorm (g : BilinField M) (x : M) (α : TangentSpace (𝓡 3) x →L[ℝ] ℝ) : ℝ := sSup {r | ∃ v, g x v v ≤ 1 ∧ r = α v}
/-- The positive mass theorem with charge, a result of others (Gibbons and Hull; in this form Bartnik and Chruściel, Theorem 11.9, for one end, with
their field `E = F` and without a magnetic field). `ε` and `j` are the densities of the total energy and momentum, `ρ` is the charge density. The
condition `ε - |F|² / 8 π ≥ √(|j|² + ρ²)` is stronger than the printed condition (11.22), so the theorem is used only where both readings of its constant agree. -/
def ChargedPositiveMass : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M], IsOrientable M →
  ∀ (g K : BilinField M) (vol : Measure M) (ε : M → ℝ) (j : ∀ x : M, TangentSpace (𝓡 3) x →L[ℝ] ℝ) (F : ∀ x : M, TangentSpace (𝓡 3) x) (ρ : M → ℝ)
    (e : OpenPartialHomeomorph M E3) (dg : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (R₀ : ℝ),
    IsMetric g → IsVolume g vol → IsCompleteMetric g → SatisfiesConstraints g K ε j → IsW12Field F → IsFlatEnd g K F e dg R₀ →
    HasWeakDivOn vol F (fun x => 4 * Real.pi * ρ x) → Integrable ε vol → Integrable (fun x => coNorm g x (j x)) vol → Integrable ρ vol →
    (∀ᵐ x ∂vol, √(coNorm g x (j x) ^ 2 + ρ x ^ 2) ≤ ε x - g x (F x) (F x) / (8 * Real.pi)) →
    ∃ (E : ℝ) (P : E3) (Q : ℝ), IsTotalEnergy dg E ∧ IsTotalMomentum e K P ∧ IsTotalCharge e g F Q ∧ √(‖P‖ ^ 2 + Q ^ 2) ≤ E
section Fluid
variable (g : BilinField M) (v B : ∀ x : M, TangentSpace (𝓡 3) x) (en p ρ₀ : M → ℝ)
/-- The Lorentz factor of the fluid, for `|v| < 1`. -/
def lorentz (x : M) : ℝ := (√(1 - g x (v x) (v x)))⁻¹
/-- The square of the electric field `E = -v × B`: `|v|² |B|² - (v · B)²`. -/
def electricSq (x : M) : ℝ := g x (v x) (v x) * g x (B x) (B x) - g x (v x) (B x) ^ 2
/-- The size of the part of the velocity perpendicular to the field, `|v × B| / |B|`, and `0` where `B = 0`. -/
def perpSpeed (x : M) : ℝ := √(electricSq g v B x) / √(g x (B x) (B x))
/-- The density of the total energy of an ideal magnetized fluid: `(e + p) γ² - p + (|E|² + |B|²) / 8 π`. -/
def fluidEnergy (x : M) : ℝ :=
  (en x + p x) * lorentz g v x ^ 2 - p x + (electricSq g v B x + g x (B x) (B x)) / (8 * Real.pi)
/-- The density of the total momentum, as a covector: `(e + p) γ² v + (E × B) / 4 π`, where `E × B = |B|² v - (v · B) B`. -/
def fluidMomentum (x : M) : TangentSpace (𝓡 3) x →L[ℝ] ℝ :=
  ((en x + p x) * lorentz g v x ^ 2) • g x (v x) + (4 * Real.pi)⁻¹ • (g x (B x) (B x) • g x (v x) - g x (v x) (B x) • g x (B x))
/-- The rest-mass density on the slice, `D = γ ρ₀`. -/
def restDensity (x : M) : ℝ := lorentz g v x * ρ₀ x
end Fluid

end Relativity

/-! ### Spinors (Appendix A) -/

section Witten

open Matrix
open scoped ComplexConjugate

/-- Spinors, and the matrices that act on them. -/
abbrev Spinor := Fin 4 → ℂ
/-- See `Spinor`. -/
abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ
/-- The real part of the Hermitian product of two spinors. -/
def reInner (φ ψ : Spinor) : ℝ := (star φ ⬝ᵥ ψ).re
/-- The Clifford matrices of the paper: `cᵢ` skew-Hermitian, `c₀` Hermitian, `cᵢ cⱼ + cⱼ cᵢ = -2 δᵢⱼ`, `c₀ cᵢ = -cᵢ c₀`, `c₀² = 1`. -/
structure IsClifford (c : Fin 3 → SpinMat) (c₀ : SpinMat) : Prop where
  skew : ∀ i, (c i)ᴴ = -c i
  herm : c₀ᴴ = c₀
  anti : ∀ i j, c i * c j + c j * c i = if i = j then -2 else 0
  anti₀ : ∀ i, c₀ * c i = -(c i * c₀)
  sq₀ : c₀ * c₀ = 1
section Operators
variable (c : Fin 3 → SpinMat) (c₀ : SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (σ : Fin 3 → E3 → SpinMat)
  (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ)
/-- The covariant derivative of a spinor field, `∇ᵢ ψ = eᵢ ψ + σᵢ ψ`. -/
def spinDeriv (i : Fin 3) (ψ : E3 → Spinor) (x : E3) : Spinor := fderiv ℝ ψ x (e i x) + σ i x *ᵥ ψ x
/-- The Clifford multiplication `c(F) = Fᵢ cᵢ` with a vector field given by its components in the frame. -/
def cliffVec (x : E3) : SpinMat := ∑ i, (F i x : ℂ) • c i
/-- The matrix `Aᵢ = (Kᵢⱼ cⱼ - c(F) cᵢ) c₀ / 2`. -/
def wittenA (i : Fin 3) (x : E3) : SpinMat := (1 / 2 : ℂ) • ((∑ j, (K i j x : ℂ) • c j - cliffVec c F x * c i) * c₀)
/-- The connection `∇̂ᵢ = ∇ᵢ + Aᵢ` of the paper. -/
def hatDeriv (i : Fin 3) (ψ : E3 → Spinor) (x : E3) : Spinor := spinDeriv e σ i ψ x + wittenA c c₀ K F i x *ᵥ ψ x
/-- Its Dirac operator `𝒟̂ = cᵢ ∇̂ᵢ`. -/
def hatDirac (ψ : E3 → Spinor) (x : E3) : Spinor := ∑ i, c i *ᵥ hatDeriv c c₀ e σ K F i ψ x
/-- The divergence of the vector field with the components `U i` in the frame: `eᵢ Uᵢ + Uᵢ div eᵢ`, where `div eᵢ = ∑ⱼ Γ j i j`. -/
def frameDiv (U : Fin 3 → E3 → ℝ) (x : E3) : ℝ := ∑ i, (fderiv ℝ (U i) x (e i x) + U i x * ∑ j, Γ j i j x)
/-- The covariant derivative `∇ᵢ Kⱼₖ`. -/
def covDeriv₂ (i j k : Fin 3) (x : E3) : ℝ := fderiv ℝ (K j k) x (e i x) - ∑ l, (Γ i j l x * K l k x + Γ i k l x * K j l x)
/-- The trace `τ` of `K`. -/
def traceK (x : E3) : ℝ := ∑ i, K i i x
/-- The vector `Jⱼ = ∇ᵢ (Kᵢⱼ - τ δᵢⱼ)`. -/
def currentJ (j : Fin 3) (x : E3) : ℝ := ∑ i, covDeriv₂ e Γ K i i j x - fderiv ℝ (traceK K) x (e j x)
/-- The scalar `(R + τ² - |K|² - 2 |F|²) / 4`, where `R` is the scalar curvature. -/
def wittenScalar (R : E3 → ℝ) (x : E3) : ℝ := (R x + traceK K x ^ 2 - ∑ i, ∑ j, K i j x ^ 2 - 2 * ∑ i, F i x ^ 2) / 4
/-- The matrix `V = (R + τ² - |K|² - 2 |F|²) / 4 + Jⱼ cⱼ c₀ / 2 + (div F) c₀`. -/
def wittenV (R : E3 → ℝ) (x : E3) : SpinMat :=
  (wittenScalar K F R x : ℂ) • (1 : SpinMat) + (1 / 2 : ℂ) • ∑ j, (currentJ e Γ K j x : ℂ) • (c j * c₀) + (frameDiv e Γ F x : ℂ) • c₀
end Operators
/-- The matrices of the spin connection that belong to the coefficients `Γ`: `σᵢ = (1/4) ∑ Γ i a b c_a c_b`. -/
def spinConn (c : Fin 3 → SpinMat) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (i : Fin 3) (x : E3) : SpinMat :=
  (1 / 4 : ℂ) • ∑ a, ∑ b, (Γ i a b x : ℂ) • (c a * c b)
/-- The scalar curvature of the metric for which the frame is orthonormal, from the coefficients of its connection. -/
def frameScalar (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (x : E3) : ℝ :=
  ∑ i, ∑ j, (fderiv ℝ (Γ j j i) x (e i x) - fderiv ℝ (Γ i j i) x (e j x) +
    ∑ k, (Γ j j k x * Γ i k i x - Γ i j k x * Γ j k i x - (Γ i j k x - Γ j i k x) * Γ k j i x))

end Witten

/-! ### The theorems -/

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
      (Measurable ρ → ∀ x, ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G) * massPerFlux ρ Ψ x)) := by
  sorry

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
        loadRatio G ρ Ψ ^ 2 * ENNReal.ofReal (magEnergy B) := by
  sorry

/-- Theorem 1, second part. Let `G > 0` and `λ ≥ 0`, let `B` be square integrable and free of divergence, Lipschitz or not, let `ρ ≥ 0` be in `L¹` and `L^(6/5)`, and
let `h` be a loading function with `esssup |h| = √G λ`. Then the gravitational field `g` is square integrable, and
`8 π G (λ² E_mag - |W|) = ∫ |g + h B|² + ∫ (G λ² - h²) |B|² ≥ 0`. -/
theorem theorem_static_identity {G lam : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) {B : E3 → E3} (hB₂ : MemLp B 2 volume)
    (hdiv : HasWeakDiv B 0) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ} (hh : IsLoading G ρ B h)
    (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    MemLp (gravField G ρ) 2 volume ∧
    8 * Real.pi * G * (lam ^ 2 * magEnergy B - |gravEnergy G ρ|) =
        (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 ∧
      0 ≤ (∫ x, ‖gravField G ρ x + h x • B x‖ ^ 2) + ∫ x, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 := by
  sorry

/-- Theorem 2. Let `G > 0`, `λ ≥ 0`, `B₀ ≥ 0`. Let the field be `B_ext + b` without divergence, with a measurable `B_ext`, `|B_ext| ≤ B₀` almost everywhere, and `b`
square integrable, let `ρ ≥ 0` be in `L¹` and `L^(6/5)` with the mass `M`, and let `h` be a loading function of `ρ` in this field with `esssup |h| = √G λ`. Then
`|W| ≤ λ² E_b + C_Φ` with `E_b = (8 π)⁻¹ ∫ |b|²` and `C_Φ = √(2 λ) G^(3/4) B₀^(1/2) M^(3/2)`. -/
theorem theorem_outer {G lam B₀ : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) (hB₀ : 0 ≤ B₀) {Bext b : E3 → E3}
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ}
    (hh : IsLoading G ρ (fun x => Bext x + b x) h) (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    |gravEnergy G ρ| ≤ lam ^ 2 * magEnergy b + outerConst G lam B₀ (∫ x, ρ x) := by
  sorry

/-- Proposition 1. Let the map `X` of space be Lipschitz with a Lipschitz inverse and `det DX > 0` almost everywhere, and let it carry the locally integrable density
`ρ₀` and field `B₀` to `ρ` and `B`, with mass and flux. If `h (X a) = h₀ a` for almost every `a`, then `h₀` is a loading function of `ρ₀` in `B₀` if and only if `h`
is one of `ρ` in `B`, and both have the same essential supremum. So `bestLoad`, the infimum of `esssup |h| / √G` over the loading functions (`∞` if there is none),
is the same for both. -/
theorem proposition_frozen {G : ℝ} {X Y : E3 → E3} (hX : IsDeformation X Y) {ρ₀ ρ : E3 → ℝ} {B₀ B : E3 → E3}
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) (hρ : CarriesDensity X ρ₀ ρ) (hB : CarriesField X B₀ B) :
    (∀ h₀ h : E3 → ℝ, (∀ᵐ a, h (X a) = h₀ a) → (IsLoading G ρ₀ B₀ h₀ ↔ IsLoading G ρ B h) ∧
      eLpNorm h ∞ volume = eLpNorm h₀ ∞ volume) ∧ bestLoad G ρ B = bestLoad G ρ₀ B₀ := by
  sorry

/-- The Newtonian capacity of a closed ball of radius `R > 0` is `R`, as Theorem 3 says. -/
theorem newtonCapacity_closedBall (x : E3) {R : ℝ} (hR : 0 < R) : newtonCapacity (Metric.closedBall x R) = R := by
  sorry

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
         √(2 * R * |gravEnergy G (ρ t)| / G) ≤ lam * √(2 * E₀ * R / ((1 - lam ^ 2) * G))) ∧ NoGathering I ρ := by
  sorry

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
      NoGathering I ρ) := by
  sorry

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
        (𝓝[>] 0) atBot := by
  sorry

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
        (𝓝[>] 0) (𝓝 (diskSurface M a ξ * (-(diskRate G lam M) * ξ i / a ^ 3))) := by
  sorry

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
    (lam < 1 → ∀ v : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ T a a', IsDiskMotion (diskRate G lam M) T a a' a₀ v → ∀ t ∈ Ico 0 T, c ≤ a t) := by
  sorry

/-- Theorem 6. Let `G > 0`, `B₀ > 0`, and let the load `m ≥ 0` be integrable over the plane. The class `𝒞(m)` (`InLoadClass`) contains the images of the uniform
field `B₀ e_z` under smooth deformations of space that are the identity outside a bounded set, with any gas `ρ ≥ 0` in `L¹` and `L^(6/5)` that has the mass per flux
`m ξ` on the line that comes from the vertical line over `ξ`, for almost every `ξ`. On this class the energy `E_b + W` is bounded below if and only if `m ≤ μ_c`
almost everywhere. If it is bounded below, then `E_b + W ≥ -√2 G^(3/4) B₀^(1/2) M^(3/2)`, where `M = B₀ ∫ m` is the mass of every state of the class. -/
theorem theorem_iff {G B₀ : ℝ} (hG : 0 < G) (hB₀ : 0 < B₀) {m : E2 → ℝ} (hm₀ : ∀ ξ, 0 ≤ m ξ) (hm : Integrable m) :
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} ↔ ∀ᵐ ξ, m ξ ≤ muCrit G) ∧
    (BddBelow {e : ℝ | ∃ ρ B, InLoadClass B₀ m ρ B ∧ e = stateEnergy G B₀ ρ B} → ∀ ρ B, InLoadClass B₀ m ρ B →
      -(√2 * G ^ (3 / 4 : ℝ) * √B₀ * (B₀ * ∫ ξ, m ξ) ^ (3 / 2 : ℝ)) ≤ stateEnergy G B₀ ρ B) ∧
    ∀ ρ B, InLoadClass B₀ m ρ B → ∫ x, ρ x = B₀ * ∫ ξ, m ξ := by
  sorry

/-- Section 7. Let `B₀ > 0`, and let the load `μ ≥ 0` be integrable. There are states of finite energy with this load of the lines (`IsFilament`) if and only if
`∫ μ (ln₊ μ + ln₊ |q|) dq < ∞`. -/
theorem filament_admissible {B₀ : ℝ} (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) :
    (∃ ρ B X Y, IsFilament B₀ μ ρ B X Y) ↔ IsAdmissibleLoad μ := by
  sorry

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
      ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ t ∈ I, ∀ x : E2, ∫ y in Metric.closedBall x r, ρ t y < η * cs ^ 2 / G := by
  sorry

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
      Tendsto (fun r => filamentEnergy G cs Pe ρs ls B₀ (ρ r) (B r)) (𝓝[>] 0) atBot := by
  sorry

/-- Section 8. Let `G, κ > 0`. The largest mass `M_Ch` that the internal energy `3 κ ∫ ρ^(4/3)` can hold without a field is positive, and it is itself such a mass.
Every density `ρ ≥ 0` in `L¹` and `L^(6/5)` with the mass `M` and `∫ ρ^(4/3) < ∞` has `|W| ≤ (M / M_Ch)^(2/3) 3 κ ∫ ρ^(4/3)`. -/
theorem chandrasekhar_inequality {G κ : ℝ} (hG : 0 < G) (hκ : 0 < κ) :
    0 < chandraMass G κ ∧ IsGreatest (heldMasses G κ) (chandraMass G κ) ∧
      ∀ ρ : E3 → ℝ, IsDensity ρ → Integrable (fun x => ρ x ^ (4 / 3 : ℝ)) →
        |gravEnergy G ρ| ≤ ((∫ x, ρ x) / chandraMass G κ) ^ (2 / 3 : ℝ) * (3 * κ * ∫ x, ρ x ^ (4 / 3 : ℝ)) := by
  sorry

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
    (∃ C : ℝ, ∀ t ∈ I, K t ≤ C ∧ U t ≤ C ∧ magEnergy (b t) ≤ C ∧ |gravEnergy G (ρ t)| ≤ C) ∧ NoGathering I ρ := by
  sorry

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
      NoGathering I ρ := by
  sorry

/-- Proposition 3, last claim. Let `G, κ > 0`, `6/5 < γ < 4/3` and `λ₁ < 1`. The number `U_*` of Proposition 3 tends to `∞` as the excess mass `M₂ > 0` tends to 0.
-/
theorem proposition_soft_barrier {G κ γ lam₁ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hγ₀ : 6 / 5 < γ) (hγ₁ : γ < 4 / 3)
    (hlam₁ : lam₁ < 1) :
    Tendsto (fun M₂ : ℝ => (1 / (3 * (γ - 1)) * (1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ (1 / (3 * (γ - 1))) *
      M₂ ^ ((5 * γ - 6) / (3 * (γ - 1))))) ^ (-(1 / (1 / (3 * (γ - 1)) - 1)))) (𝓝[>] 0) atTop := by
  sorry

/-- Section 9. Let `G, L > 0`. Every layer (`IsLayer`) has a potential `u` with a gradient `V` as in `IsLayerPotential`, and both are unique up to null sets. -/
theorem layer_potential_exists {G L B₀ S Z₀ : ℝ} (hG : 0 < G) (hL : 0 < L) {ρ : E3 → ℝ} {B : E3 → E3} (h : IsLayer L B₀ S Z₀ ρ B) :
    ∃ u V, IsLayerPotential G L ρ u V ∧ ∀ u' V', IsLayerPotential G L ρ u' V' → u' =ᵐ[volume] u ∧ V' =ᵐ[volume] V := by
  sorry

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
    0 ≤ (∫ x in layerCell L, ‖layerField G L ρ V x + h x • B x‖ ^ 2) + ∫ x in layerCell L, (G * lam ^ 2 - h x ^ 2) * ‖B x‖ ^ 2 := by
  sorry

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
    NoGathering I ρ := by
  sorry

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
    ∃ T₀ ∈ Ico 0 T, NoGathering (Ico T₀ T) ρ := by
  sorry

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
        √(lam₁ ^ 2 * max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 + outerConst G lam₁ B₀ (∫ x, ρA x)) := by
  sorry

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
      ∫ x, restDensity g v ρ₀ x ∂vol ≤ √(E ^ 2 - ‖P‖ ^ 2) := by
  sorry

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
        reInner (ψ x) (wittenV c c₀ e Γ K F (frameScalar e Γ) x *ᵥ ψ x) := by
  sorry

/-- Lemma 2, the lowest eigenvalue. For Clifford matrices `c, c₀` as in the paper, every frame `e` with coefficients `Γ`, all `K`, `F`, `R` and every point `x`, the
number `m = (R + τ² - |K|² - 2 |F|²) / 4 - √(|J|² + 4 (div F)²) / 2` is the lowest eigenvalue of the matrix `V` of Lemma 2: `⟨ψ, V ψ⟩ ≥ m |ψ|²` for every spinor `ψ`,
and `V ψ = m ψ` for some `ψ ≠ 0`. -/
theorem lemma_witten_eigenvalue {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (R : E3 → ℝ) (x : E3) :
    let m := wittenScalar K F R x - √(∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2) / 2
    (∀ ψ : Spinor, m * reInner ψ ψ ≤ reInner ψ (wittenV c c₀ e Γ K F R x *ᵥ ψ)) ∧ ∃ ψ : Spinor, ψ ≠ 0 ∧ wittenV c c₀ e Γ K F R x *ᵥ ψ = (m : ℂ) • ψ := by
  sorry

end MagneticThreshold
