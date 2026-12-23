-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-! # The definitions of the numbered theorems -/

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

end MagneticThreshold
