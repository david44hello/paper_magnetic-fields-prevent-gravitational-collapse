/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Theorem 7 (a): the scale of a point and isolated scales -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- The measure with the density `ρ`. -/
def massMeasure (ρ : E2 → ℝ) : Measure E2 := volume.withDensity fun x => ENNReal.ofReal (ρ x)

/-- The mass in the open disk of radius `s` around `x`. -/
def dm (ν : Measure E2) (x : E2) (s : ℝ) : ℝ := ν.real (Metric.ball x s)

/-- The point with the polar coordinates `r` and `θ`. -/
def pol (r θ : ℝ) : E2 := !₂[r * Real.cos θ, r * Real.sin θ]

/-- `s₀ x` is the largest radius `s ≤ 1` for which the disk around `x` holds at most the mass `m₀`. The number `sm` is a positive lower
bound of all these radii and at least half of their infimum. -/
structure IsScale (ν : Measure E2) (m₀ sm : ℝ) (s₀ : E2 → ℝ) : Prop where
  sm_pos : 0 < sm
  sm_le : ∀ x, sm ≤ s₀ x
  le_one : ∀ x, s₀ x ≤ 1
  lip : LipschitzWith 1 s₀
  mass_le : ∀ x, dm ν x (s₀ x) ≤ m₀
  lt_mass : ∀ x s, s₀ x < s → s ≤ 1 → m₀ < dm ν x s
  mass_eq : ∀ x, s₀ x < 1 → dm ν x (s₀ x) = m₀
  attained : ∃ x, s₀ x ≤ 2 * sm

/-- The scale `s` is isolated at `x`: there is little mass between the distances `s / 4` and `4 s`. -/
def Iso (ν : Measure E2) (m₀ d : ℝ) (s₀ : E2 → ℝ) (x : E2) (s : ℝ) : Prop :=
  s₀ x < s ∧ s < 1 ∧ dm ν x (4 * s) ≤ dm ν x (s / 4) + d * m₀

end FilA

end MagneticThreshold

end
