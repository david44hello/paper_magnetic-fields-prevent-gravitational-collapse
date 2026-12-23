/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAMass

/-! # Step 8: no field energy is counted twice -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- The centres of the isolated scales that reach the point `y` lie in one disk. -/
theorem iso_centres (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm d : ℝ} (hm₀ : 0 < m₀) (hd' : d < 1 / 2) {s₀ : E2 → ℝ}
    (h : IsScale ν m₀ sm s₀) (y : E2) {x : E2} (hx : Iso ν m₀ d s₀ x ‖x - y‖) :
    {x | Iso ν m₀ d s₀ x ‖x - y‖} ⊆ Metric.ball x (4 * ‖x - y‖) := by
  set Z := {x | Iso ν m₀ d s₀ x ‖x - y‖} with hZ
  have hlow : ∀ z ∈ Z, sm < ‖z - y‖ := fun z hz => (h.sm_le z).trans_lt hz.1
  set S := (fun x => ‖x - y‖) '' Z with hS
  have hSne : S.Nonempty := ⟨_, x, hx, rfl⟩
  have hSb : BddBelow S := ⟨sm, by rintro _ ⟨z, hz, rfl⟩; exact (hlow z hz).le⟩
  have hinf : sm ≤ sInf S := le_csInf hSne (by rintro _ ⟨z, hz, rfl⟩; exact (hlow z hz).le)
  have hsm := h.sm_pos
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSne (show sInf S < 2 * sInf S by linarith)
  simp only at hlt
  have hhalf : ∀ z ∈ Z, ‖x₁ - y‖ < 2 * ‖z - y‖ := fun z hz => by
    have := csInf_le hSb ⟨z, hz, rfl⟩
    simp only at this
    linarith
  have hclose : ∀ z ∈ Z, dist z x₁ < (‖z - y‖ + ‖x₁ - y‖) / 4 := by
    intro z hz
    have h1 := hhalf z hz
    have hx₁m := Iso.mass_small h hx₁
    by_contra hcon
    push Not at hcon
    have hdis : Disjoint (Metric.ball z (‖z - y‖ / 4)) (Metric.ball x₁ (‖x₁ - y‖ / 4)) :=
      Metric.ball_disjoint_ball (by linarith)
    have hsub : Metric.ball z (‖z - y‖ / 4) ∪ Metric.ball x₁ (‖x₁ - y‖ / 4) ⊆ Metric.ball z (4 * ‖z - y‖) := by
      have hpos : 0 < ‖z - y‖ := hsm.trans (hlow z hz)
      refine union_subset (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_ball' ?_)
      have h2 : dist x₁ z ≤ ‖x₁ - y‖ + ‖z - y‖ := by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle_right _ _ _
      linarith
    have h3 := measureReal_mono (μ := ν) hsub
    rw [measureReal_union hdis Metric.isOpen_ball.measurableSet] at h3
    have h4 : dm ν z (4 * ‖z - y‖) ≤ dm ν z (‖z - y‖ / 4) + d * m₀ := hz.2.2
    simp only [dm] at h4 hx₁m
    nlinarith
  intro z hz
  rw [Metric.mem_ball]
  have h1 := hclose z hz
  have h2 := hclose x hx
  have h3 : ‖z - y‖ ≤ dist z x₁ + ‖x₁ - y‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
  have h4 : ‖x - y‖ ≤ dist x x₁ + ‖x₁ - y‖ := by rw [← dist_eq_norm, ← dist_eq_norm]; exact dist_triangle _ _ _
  have h5 := dist_triangle_right z x x₁
  have h6 := hhalf x hx
  linarith

theorem measurableSet_centres (ν : Measure E2) [IsFiniteMeasure ν] (m₀ d : ℝ) {s₀ : E2 → ℝ} (hs : Measurable s₀) (y : E2) :
    MeasurableSet {x | Iso ν m₀ d s₀ x ‖x - y‖} :=
  (measurableSet_iso_prod ν m₀ d hs).preimage (measurable_id.prodMk (by fun_prop : Measurable fun x : E2 => ‖x - y‖))

theorem omega_bound (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm d : ℝ} (hm₀ : 0 < m₀) (hd : 0 < d) (hd' : d < 1 / 2) {s₀ : E2 → ℝ}
    (h : IsScale ν m₀ sm s₀) (y : E2) :
    ∫⁻ x in {x | Iso ν m₀ d s₀ x ‖x - y‖}, ENNReal.ofReal (1 / dm ν x (‖x - y‖ / 4)) ∂ν ≤ ENNReal.ofReal (1 / (1 - d)) := by
  have hZ := measurableSet_centres ν m₀ d h.lip.continuous.measurable y
  set Z := {x | Iso ν m₀ d s₀ x ‖x - y‖} with hZdef
  have h1d : 0 < 1 - d := by linarith
  rcases eq_or_ne (ν Z) 0 with h0 | h0
  · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]; exact zero_le
  have hZr : 0 < ν.real Z := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hle : ∀ x ∈ Z, ENNReal.ofReal (1 / dm ν x (‖x - y‖ / 4)) ≤ ENNReal.ofReal (1 / ((1 - d) * ν.real Z)) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) ?_)
    have h1 : ν.real Z ≤ dm ν x (4 * ‖x - y‖) := measureReal_mono (iso_centres ν hm₀ hd' h y hx)
    have h2 := hx.2.2
    have h3 := Iso.mass_small h hx
    nlinarith
  refine (setLIntegral_mono' hZ hle).trans (le_of_eq ?_)
  rw [setLIntegral_const, ← ofReal_measureReal (μ := ν) (s := Z), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

end FilA

end MagneticThreshold

end
