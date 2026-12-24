/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The disk: its surface density, and its potential off the plane -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem diskSurface_continuous (M a : ℝ) : Continuous (diskSurface M a) := by
  unfold diskSurface
  fun_prop

theorem diskSurface_eq_zero {M a : ℝ} (ha : 0 < a) {ξ : E2} (hξ : a ≤ ‖ξ‖) : diskSurface M a ξ = 0 := by
  have h1 : 1 - ‖ξ‖ ^ 2 / a ^ 2 ≤ 0 := by
    rw [sub_nonpos, one_le_div (by positivity)]
    exact pow_le_pow_left₀ ha.le hξ 2
  rw [diskSurface, Real.sqrt_eq_zero_of_nonpos h1, mul_zero]

theorem diskSurface_nonneg {M a : ℝ} (hM : 0 < M) (ξ : E2) : 0 ≤ diskSurface M a ξ := by
  rw [diskSurface]
  have := Real.pi_pos
  positivity

theorem diskSurface_le {M a : ℝ} (hM : 0 < M) (ξ : E2) : |diskSurface M a ξ| ≤ 3 * M / (2 * Real.pi * a ^ 2) := by
  have := Real.pi_pos
  rw [abs_of_nonneg (diskSurface_nonneg hM ξ), diskSurface]
  refine mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.2 ?_)
  have : 0 ≤ ‖ξ‖ ^ 2 / a ^ 2 := by positivity
  linarith

theorem diskSurface_compact {M a : ℝ} (ha : 0 < a) : HasCompactSupport (diskSurface M a) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : E2) a) fun ξ hξ => diskSurface_eq_zero ha
    (le_of_not_ge fun h => hξ (mem_closedBall_zero_iff.2 h))

theorem diskSurface_integrable {M a : ℝ} (ha : 0 < a) : Integrable (diskSurface M a) :=
  (diskSurface_continuous M a).integrable_of_hasCompactSupport (diskSurface_compact ha)

theorem continuous_overPoint_zero : Continuous fun η : E2 => overPoint η 0 := by
  unfold overPoint
  fun_prop

theorem disk_coord (x : E3) (η : E2) : (x - overPoint η 0) 0 = x 0 - η 0 ∧ (x - overPoint η 0) 1 = x 1 - η 1 ∧ (x - overPoint η 0) 2 = x 2 := by
  refine ⟨rfl, rfl, ?_⟩
  change x 2 - 0 = x 2
  rw [sub_zero]

/-- Every point of the disk has at least the distance `|x₂|` from `x`. -/
theorem disk_dist_ge (x : E3) (η : E2) : |x 2| ≤ ‖x - overPoint η 0‖ := by
  have h := PiLp.norm_apply_le (x - overPoint η 0) 2
  rwa [(disk_coord x η).2.2, Real.norm_eq_abs] at h

theorem disk_norm_sq (ξ η : E2) (z : ℝ) : ‖overPoint ξ z - overPoint η 0‖ ^ 2 = ‖ξ - η‖ ^ 2 + z ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := disk_coord (overPoint ξ z) η
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two, h0, h1, h2]
  rfl

theorem disk_norm (ξ η : E2) (z : ℝ) : ‖overPoint ξ z - overPoint η 0‖ = √(‖ξ - η‖ ^ 2 + z ^ 2) := by
  rw [← disk_norm_sq, Real.sqrt_sq (norm_nonneg _)]

/-- The derivative of `1 / |y - p|`. -/
theorem hasFDerivAt_inv_dist (p x : E3) (h : x ≠ p) :
    HasFDerivAt (fun y : E3 => ‖y - p‖⁻¹) (-(‖x - p‖ ^ 3)⁻¹ • innerSL ℝ (x - p)) x := by
  have hn : 0 < ‖x - p‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have h1 : HasFDerivAt (fun y : E3 => ‖y - p‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - p)) x := by
    have h2 := (hasStrictFDerivAt_norm_sq (x - p)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const p)
    convert! h2 using 1
    ext v
    simp [two_smul]
  have h3 : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(1 / 2) * (‖x - p‖ ^ 3)⁻¹) (‖x - p‖ ^ 2) := by
    have h4 := (Real.hasDerivAt_sqrt (x := ‖x - p‖ ^ 2) (by positivity)).inv (by positivity)
    convert! h4 using 1
    rw [Real.sqrt_sq hn.le]
    field_simp
  have h5 := h3.comp_hasFDerivAt x h1
  convert! h5 using 1
  · ext y
    simp [Real.sqrt_sq (norm_nonneg _)]
  · rw [smul_smul]
    congr 1
    ring

/-- The potential of the disk without the constant of gravity and with the sign changed. -/
def diskPhi (M a : ℝ) (x : E3) : ℝ := ∫ η : E2, diskSurface M a η * ‖x - overPoint η 0‖⁻¹

theorem disk_kernel_continuous (M a : ℝ) {x : E3} (hx : x 2 ≠ 0) :
    (Continuous fun η : E2 => diskSurface M a η * ‖x - overPoint η 0‖⁻¹) ∧
      Continuous fun η : E2 => (diskSurface M a η / ‖x - overPoint η 0‖ ^ 3) • (x - overPoint η 0) := by
  have h1 : Continuous fun η : E2 => x - overPoint η 0 := continuous_const.sub continuous_overPoint_zero
  have h2 : ∀ η : E2, ‖x - overPoint η 0‖ ≠ 0 := fun η => ((abs_pos.2 hx).trans_le (disk_dist_ge x η)).ne'
  exact ⟨(diskSurface_continuous M a).mul (h1.norm.inv₀ h2),
    ((diskSurface_continuous M a).div (h1.norm.pow 3) fun η => pow_ne_zero 3 (h2 η)).smul h1⟩

theorem disk_kernel_integrable {M a : ℝ} (ha : 0 < a) {x : E3} (hx : x 2 ≠ 0) :
    (Integrable fun η : E2 => diskSurface M a η * ‖x - overPoint η 0‖⁻¹) ∧
      Integrable fun η : E2 => (diskSurface M a η / ‖x - overPoint η 0‖ ^ 3) • (x - overPoint η 0) := by
  obtain ⟨h1, h2⟩ := disk_kernel_continuous M a hx
  refine ⟨h1.integrable_of_hasCompactSupport (diskSurface_compact ha).mul_right, h2.integrable_of_hasCompactSupport ?_⟩
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E2) a) fun ξ hξ => ?_
  rw [diskSurface_eq_zero ha (le_of_not_ge fun h => hξ (mem_closedBall_zero_iff.2 h)), zero_div, zero_smul]

/-- Off the plane the potential is differentiable, and its gradient is the field. -/
theorem hasFDerivAt_diskPhi {M a : ℝ} (ha : 0 < a) {x : E3} (hx : x 2 ≠ 0) :
    HasFDerivAt (diskPhi M a) (innerSL ℝ (diskGrav 1 M a x)) x := by
  let F' : E3 → E2 → E3 →L[ℝ] ℝ := fun y η => diskSurface M a η • (-(‖y - overPoint η 0‖ ^ 3)⁻¹ • innerSL ℝ (y - overPoint η 0))
  let d : ℝ := |x 2| / 2
  have hd : 0 < d := by have := abs_pos.2 hx; positivity
  have hball : ∀ y ∈ Metric.ball x d, d ≤ |y 2| := by
    intro y hy
    have h1 : |x 2 - y 2| ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 2
    have h2 : ‖x - y‖ < d := by rw [← dist_eq_norm, dist_comm]; exact hy
    have h3 := abs_sub_abs_le_abs_sub (x 2) (y 2)
    have h4 : |x 2| = 2 * d := by simp only [d]; ring
    linarith
  have hne : ∀ y ∈ Metric.ball x d, y 2 ≠ 0 := fun y hy => abs_pos.1 (hd.trans_le (hball y hy))
  have hF'eq : ∀ y η, F' y η = -innerSL ℝ ((diskSurface M a η / ‖y - overPoint η 0‖ ^ 3) • (y - overPoint η 0)) := by
    intro y η
    simp only [F']
    rw [map_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (volume : Measure E2)) (𝕜 := ℝ) (F := fun y η => diskSurface M a η * ‖y - overPoint η 0‖⁻¹) (F' := F')
    (bound := fun η => |diskSurface M a η| * (d ^ 2)⁻¹) (x₀ := x) (Metric.ball_mem_nhds x hd) ?_ (disk_kernel_integrable ha hx).1 ?_ ?_ ?_ ?_
  · have h1 : ∫ η, F' x η = innerSL ℝ (diskGrav 1 M a x) := by
      rw [integral_congr_ae (ae_of_all _ (hF'eq x)), integral_neg, ContinuousLinearMap.integral_comp_comm _ (disk_kernel_integrable ha hx).2, diskGrav, neg_smul, one_smul, map_neg]
    rw [← h1]
    exact h
  · filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    exact (disk_kernel_continuous M a (hne y hy)).1.aestronglyMeasurable
  · exact ((innerSL ℝ).continuous.comp (disk_kernel_continuous M a hx).2).neg.aestronglyMeasurable.congr (ae_of_all _ fun η => (hF'eq x η).symm)
  · refine ae_of_all _ fun η y hy => ?_
    have h1 : d ≤ ‖y - overPoint η 0‖ := (hball y hy).trans (disk_dist_ge y η)
    have h2 : 0 < ‖y - overPoint η 0‖ := hd.trans_le h1
    rw [hF'eq, norm_neg, innerSL_apply_norm, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h2 3)]
    have h3 : |diskSurface M a η| / ‖y - overPoint η 0‖ ^ 3 * ‖y - overPoint η 0‖ = |diskSurface M a η| * (‖y - overPoint η 0‖ ^ 2)⁻¹ := by
      field_simp
    rw [h3]
    gcongr
  · exact (diskSurface_integrable ha).abs.mul_const _
  · refine ae_of_all _ fun η y hy => ?_
    refine (hasFDerivAt_inv_dist (overPoint η 0) y fun h1 => hne y hy ?_).const_mul (diskSurface M a η)
    rw [h1]
    rfl

end MagneticThreshold

end
