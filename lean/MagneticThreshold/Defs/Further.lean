-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import MagneticThreshold.Defs.Main

/-! # Further definitions, which only the proofs use -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The gravitational potential `Φ x = -G ∫ ρ y / |x - y| dy`. -/
def gravPotential (G : ℝ) (ρ : E3 → ℝ) (x : E3) : ℝ :=
  -G * ∫ y, ρ y / ‖x - y‖

/-- `v` is a limit of test functions in `L⁶` whose gradients converge to `V` in `L²`. -/
def HasDirichletGrad (v : E3 → ℝ) (V : E3 → E3) : Prop :=
  ∃ φ : ℕ → E3 → ℝ, (∀ n, IsTest (φ n)) ∧
    Tendsto (fun n => eLpNorm (fun x => φ n x - v x) 6 volume) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm (fun x => gradient (φ n) x - V x) 2 volume) atTop (𝓝 0)

/-- The potential `∫ f y / |x - y| dy` without the constant of gravity. -/
def newtonPot (f : E3 → ℝ) (x : E3) : ℝ := ∫ y, f y / ‖x - y‖

/-- The theorem of Pólya and Szegő for Lipschitz functions `f ≥ 0` with compact support: the symmetric rearrangement of `f` is again
Lipschitz, and it does not raise `∫ |∇f|²`. A classical theorem (Burchard, A short course on rearrangement inequalities, Theorem 4.7), proved here as
`polyaSzego`. -/
def PolyaSzego : Prop :=
  ∀ f : E3 → ℝ, (∃ K : ℝ≥0, LipschitzWith K f) → HasCompactSupport f → (∀ x, 0 ≤ f x) →
    ∃ σ : E3 → ℝ, IsRearrangement f σ ∧ (∃ K : ℝ≥0, LipschitzWith K σ) ∧ ∫ x, ‖fderiv ℝ σ x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2

/-- For `M, a > 0`, the gravitational field in the plane of the disk at the points strictly inside it, as the limit from both sides: `g_r = -(3 π / 4) G M r / a³` (for `G = 1`). -/
def MaclaurinDiskField : Prop :=
  ∀ (M a : ℝ), 0 < M → 0 < a → ∀ ξ : E2, ‖ξ‖ < a → ∀ i : Fin 2,
    Tendsto (fun z : ℝ => diskGrav 1 M a (overPoint ξ z) (Fin.castSucc i)) (𝓝[≠] 0) (𝓝 (-(3 * Real.pi / 4) * M * ξ i / a ^ 3))

section Witten

open Matrix
open scoped ComplexConjugate

/-- An orthonormal frame `e₁, e₂, e₃` on the open set `Ω` of a chart, with the coefficients `Γ i j k = ⟨∇_{eᵢ} eⱼ, e_k⟩` of the Levi-Civita connection and the matrices `σ i` of the spin
connection, `∇ᵢ ψ = eᵢ ψ + σᵢ ψ`. The connection has no torsion, and it respects the metric, the Hermitian product and the Clifford
multiplication. -/
structure IsSpinFrame (Ω : Set E3) (c : Fin 3 → SpinMat) (c₀ : SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (σ : Fin 3 → E3 → SpinMat) : Prop where
  isOpen : IsOpen Ω
  clifford : IsClifford c c₀
  metric : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x
  skew : ∀ i, ∀ x ∈ Ω, (σ i x)ᴴ = -σ i x
  commutes : ∀ i j, ∀ x ∈ Ω, σ i x * c j - c j * σ i x = ∑ k, (Γ i j k x : ℂ) • c k
  commutes₀ : ∀ i, ∀ x ∈ Ω, σ i x * c₀ = c₀ * σ i x
  frame : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x
  torsion_free : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x

section Operators

variable (c : Fin 3 → SpinMat) (c₀ : SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (σ : Fin 3 → E3 → SpinMat)
  (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ)

/-- The Dirac operator `𝒟 = cᵢ ∇ᵢ`. -/
def dirac (ψ : E3 → Spinor) (x : E3) : Spinor := ∑ i, c i *ᵥ spinDeriv e σ i ψ x

end Operators

/-- The formula of Schrödinger and Lichnerowicz in divergence form, which Lemma 2 uses: for the scalar curvature `R` and every spinor field `ψ` of class `C²` the vector field
`Re ⟨ψ, ∇ᵢ ψ + cᵢ 𝒟 ψ⟩` has the divergence `|∇ψ|² - |𝒟ψ|² + R |ψ|² / 4`. -/
def SchrodingerLichnerowicz (Ω : Set E3) (c : Fin 3 → SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (σ : Fin 3 → E3 → SpinMat)
    (R : E3 → ℝ) : Prop :=
  ∀ ψ : E3 → Spinor, ContDiffOn ℝ 2 ψ Ω → ∀ x ∈ Ω,
    frameDiv e Γ (fun i y => reInner (ψ y) (spinDeriv e σ i ψ y + c i *ᵥ dirac c e σ ψ y)) x =
      ∑ i, reInner (spinDeriv e σ i ψ x) (spinDeriv e σ i ψ x) - reInner (dirac c e σ ψ x) (dirac c e σ ψ x) + R x / 4 * reInner (ψ x) (ψ x)

/-- The formula of Schrödinger and Lichnerowicz for all orthonormal frames in three dimensions, proved here as `schrodingerLichnerowiczFormula`: with the spin connection that belongs to the Levi-Civita connection and
the scalar curvature of the metric, `SchrodingerLichnerowicz` holds. -/
def SchrodingerLichnerowiczFormula : Prop :=
  ∀ (Ω : Set E3) (c : Fin 3 → SpinMat) (c₀ : SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ),
    IsSpinFrame Ω c c₀ e Γ (spinConn c Γ) → (∀ i, ContDiffOn ℝ 2 (e i) Ω) → (∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) →
      SchrodingerLichnerowicz Ω c e Γ (spinConn c Γ) (frameScalar e Γ)

end Witten

/-- The smoothed distance `a + √(z² + ε²)` from the lower focus. -/
def discHeight (a ε : ℝ) (x : E3) : ℝ := a + √(x 2 ^ 2 + ε ^ 2)

/-- The square `x² + y² + t²` with `t = discHeight a ε`. -/
def discSq (a ε : ℝ) (x : E3) : ℝ := x 0 ^ 2 + x 1 ^ 2 + discHeight a ε x ^ 2

/-- The potential `1 / √(x² + y² + t²)`. -/
def discPot (a ε : ℝ) (x : E3) : ℝ := (√(discSq a ε x))⁻¹

/-- The field `(s x, s y, t) / (x² + y² + t²)^(3/2)` with `s = z / √(z² + ε²)`. -/
def discField (a ε : ℝ) (x : E3) : E3 :=
  ((√(discSq a ε x)) ^ 3)⁻¹ • !₂[x 2 / √(x 2 ^ 2 + ε ^ 2) * x 0, x 2 / √(x 2 ^ 2 + ε ^ 2) * x 1, discHeight a ε x]

/-- The label `(x, y) / t` of the line of `discField` through a point. It is constant on the lines. -/
def discLabel (a ε : ℝ) (x : E3) : E2 := !₂[x 0 / discHeight a ε x, x 1 / discHeight a ε x]

/-- The flux of a field through round disks around the axis, divided by that of the uniform field: near the origin that of `discField a ε`,
far away the constant 1. `χ` is a smooth function of `|x|²`. -/
def squeezeRatio (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) : ℝ :=
  (1 - χ (‖x‖ ^ 2)) * (δ ^ 2 / (√(discSq a ε x) * (√(discSq a ε x) + discHeight a ε x))) + χ (‖x‖ ^ 2)

/-- The map that takes each point to the starting line and the height: `(x √Q, y √Q, z)` with `Q = squeezeRatio`. -/
def squeezeMap (δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) : E3 :=
  !₂[x 0 * √(squeezeRatio δ a ε χ x), x 1 * √(squeezeRatio δ a ε χ x), x 2]

/-- The squeezed field, for a uniform field of strength `B₀`. -/
def squeezeField (B₀ δ a ε : ℝ) (χ : ℝ → ℝ) (x : E3) : E3 :=
  let Q := squeezeRatio δ a ε χ
  B₀ • !₂[-(x 0 / 2) * fderiv ℝ Q x (EuclideanSpace.single 2 1), -(x 1 / 2) * fderiv ℝ Q x (EuclideanSpace.single 2 1),
    Q x + (x 0 * fderiv ℝ Q x (EuclideanSpace.single 0 1) + x 1 * fderiv ℝ Q x (EuclideanSpace.single 1 1)) / 2]

/-- A switch between the squares of the radii `2 δ` and `3 δ`: smooth, nondecreasing, 0 before and 1 behind. -/
structure IsSwitch (δ : ℝ) (χ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  mono : Monotone χ
  zero : ∀ s, s ≤ (2 * δ) ^ 2 → χ s = 0
  one : ∀ s, (3 * δ) ^ 2 ≤ s → χ s = 1

/-- The smoothed distance `r + √(x₂² + r²)`. -/
def filHeight (r : ℝ) (x : E2) : ℝ := r + √(x 1 ^ 2 + r ^ 2)

/-- The squeezed flux function: `(L / π) arctan (x₁ / t)` near the origin and `B₀ x₁` far away. -/
def filPsi (B₀ L r : ℝ) (χ : ℝ → ℝ) (x : E2) : ℝ :=
  (1 - χ (‖x‖ ^ 2)) * (L / Real.pi * Real.arctan (x 0 / filHeight r x)) + χ (‖x‖ ^ 2) * (B₀ * x 0)

/-- The map from a point to its label (divided by `B₀`) and its height. The label of the central line is `m`. -/
def filMap (B₀ L m r : ℝ) (χ : ℝ → ℝ) (x : E2) : E2 := !₂[(m + filPsi B₀ L r χ x) / B₀, x 1]

/-- The field with this flux function: `(-∂₂ ψ, ∂₁ ψ)`. -/
def filField (B₀ L r : ℝ) (χ : ℝ → ℝ) (x : E2) : E2 :=
  !₂[-fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 1 1), fderiv ℝ (filPsi B₀ L r χ) x (EuclideanSpace.single 0 1)]

end MagneticThreshold
