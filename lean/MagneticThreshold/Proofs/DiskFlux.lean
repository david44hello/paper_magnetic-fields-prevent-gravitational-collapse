/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DiskPot
import all MagneticThreshold.Proofs.GravWeak

/-! # The flux of the field of the disk through the plane -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem realSign_mul_pos {r : ℝ} (hr : 0 < r) (t : ℝ) : Real.sign (r * t) = Real.sign t := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hr h)]
  · rw [h, mul_zero]
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hr h)]

theorem abs_realSign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num

private lemma flux_sign_meas : Measurable fun x : E3 => Real.sign (x 2) := measurable_realSign.comp (by fun_prop)

/-- The upper and the lower half of the unit sphere have the same area. -/
private lemma flux_sphere : ∫ w : Metric.sphere (0 : E3) 1, Real.sign ((w : E3) 2) ∂((volume : Measure E3).toSphere) = 0 := by
  let f : E3 → ℝ := (Metric.ball (0 : E3) 1).indicator fun x => Real.sign (x 2)
  have hf : Integrable f := by
    rw [integrable_indicator_iff measurableSet_ball]
    have h1 : IntegrableOn (fun _ : E3 => (1 : ℝ)) (Metric.ball (0 : E3) 1) := integrableOn_const (measure_ball_lt_top).ne
    exact Integrable.mono' h1 flux_sign_meas.aestronglyMeasurable (ae_of_all _ fun x => abs_realSign_le _)
  have h1 : ∫ x, f x = 0 := by
    have h2 : ∫ x, f (-x) = ∫ x, f x := integral_neg_eq_self f volume
    have h3 : ∀ x, f (-x) = -f x := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : E3) 1
      · have hx' : -x ∈ Metric.ball (0 : E3) 1 := by rw [mem_ball_zero_iff] at hx ⊢; rwa [norm_neg]
        simp only [f, indicator_of_mem hx, indicator_of_mem hx', PiLp.neg_apply, Real.sign_neg]
      · have hx' : -x ∉ Metric.ball (0 : E3) 1 := by rw [mem_ball_zero_iff] at hx ⊢; rwa [norm_neg]
        simp only [f, indicator_of_notMem hx, indicator_of_notMem hx', neg_zero]
    simp only [h3, integral_neg] at h2
    linarith
  rw [polar hf] at h1
  have h4 : ∀ w : Metric.sphere (0 : E3) 1, ∫ r in Ioi (0 : ℝ), r ^ 2 * f (r • (w : E3)) = Real.sign ((w : E3) 2) * (1 / 3) := by
    intro w
    have hw : ‖(w : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    have h5 : ∀ r ∈ Ioi (0 : ℝ), r ^ 2 * f (r • (w : E3)) = (Iio (1 : ℝ)).indicator (fun r => Real.sign ((w : E3) 2) * r ^ 2) r := by
      intro r hr
      have hr0 : (0 : ℝ) < r := hr
      have hn : ‖r • (w : E3)‖ = r := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg hr0.le]
      by_cases h : r < 1
      · have h6 : r • (w : E3) ∈ Metric.ball (0 : E3) 1 := by rw [mem_ball_zero_iff, hn]; exact h
        simp only [f, indicator_of_mem h6, indicator_of_mem (show r ∈ Iio (1 : ℝ) from h), PiLp.smul_apply, smul_eq_mul, realSign_mul_pos hr0]
        ring
      · have h6 : r • (w : E3) ∉ Metric.ball (0 : E3) 1 := by rw [mem_ball_zero_iff, hn]; exact h
        simp only [f, indicator_of_notMem h6, indicator_of_notMem (show r ∉ Iio (1 : ℝ) from h), mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi h5, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  simp only [h4] at h1
  rw [integral_mul_const] at h1
  linarith

private lemma flux_point_meas {φ : E3 → ℝ} (hφ : IsTest φ) :
    Measurable fun q : E3 × E3 => Real.sign (q.1 2) * (fderiv ℝ φ q.1 (q.1 - q.2) / ‖q.1 - q.2‖ ^ 3) :=
  (flux_sign_meas.comp measurable_fst).mul (flux_meas hφ)

private lemma flux_point_bound {φ : E3 → ℝ} {C : ℝ} (h2 : ∀ x v, |fderiv ℝ φ x v| ≤ C * ‖v‖) (x y : E3) :
    |Real.sign (x 2) * (fderiv ℝ φ x (x - y) / ‖x - y‖ ^ 3)| ≤ C * (‖x - y‖⁻¹) ^ 2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le _)).trans (cube_bound (norm_nonneg _) (h2 x (x - y)))

/-- The field of one point of the plane, turned over below the plane, has no net flux against a test function. -/
theorem kernel_test_sign {φ : E3 → ℝ} (hφ : IsTest φ) {y : E3} (hy : y 2 = 0) :
    ∫ x : E3, Real.sign (x 2) * (fderiv ℝ φ x (x - y) / ‖x - y‖ ^ 3) = 0 := by
  obtain ⟨C, R, -, -, h2, -, h4⟩ := bounds hφ
  let k : E3 → ℝ := fun x => Real.sign (x 2) * (fderiv ℝ φ x (x - y) / ‖x - y‖ ^ 3)
  have hint : Integrable k :=
    weighted (k := fun x y : E3 => Real.sign (x 2) * (fderiv ℝ φ x (x - y) / ‖x - y‖ ^ 3)) (C := C) (R := R) (flux_point_meas hφ) le_rfl
      (fun x y => flux_point_bound h2 x y) (fun x y hx => by simp [h4 x hx]) y
  have hi : Integrable fun x : E3 => k (x + y) := hint.comp_add_right y
  have e1 : ∫ x : E3, k (x + y) = ∫ x : E3, k x := integral_add_right_eq_self (μ := (volume : Measure E3)) k y
  change ∫ x, k x = 0
  rw [← e1, polar hi]
  have hw : ∀ w : Metric.sphere (0 : E3) 1, ∫ r in Ioi (0 : ℝ), r ^ 2 * k (r • (w : E3) + y) = Real.sign ((w : E3) 2) * -φ y := by
    intro w
    rw [← ray hφ y (w : E3) (mem_sphere_zero_iff_norm.1 w.2), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    have h5 : (r • (w : E3) + y) 2 = r * (w : E3) 2 := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hy, add_zero]
    simp only [k, h5, realSign_mul_pos hr0]
    ring
  simp only [hw]
  rw [integral_mul_const, flux_sphere, zero_mul]

/-- The square of the inverse distance is integrable over a ball times the disk. -/
private lemma flux_ker_prod {M a : ℝ} (ha : 0 < a) (R : ℝ) :
    Integrable (fun q : E3 × E2 => |diskSurface M a q.2| * (‖q.1 - overPoint q.2 0‖⁻¹) ^ 2) (((volume : Measure E3).restrict (Metric.ball 0 R)).prod (volume : Measure E2)) := by
  have hς := diskSurface_continuous M a
  have hov := continuous_overPoint_zero
  obtain ⟨k, hk, hkb⟩ := ker_near (p := 2) le_rfl
  have hm : Measurable fun q : E3 × E2 => |diskSurface M a q.2| * (‖q.1 - overPoint q.2 0‖⁻¹) ^ 2 := by
    have h1 : Continuous fun q : E3 × E2 => q.1 - overPoint q.2 0 := continuous_fst.sub (hov.comp continuous_snd)
    have h2 : Continuous fun q : E3 × E2 => |diskSurface M a q.2| := (hς.comp continuous_snd).abs
    exact h2.measurable.mul (h1.norm.measurable.inv.pow_const 2)
  haveI : IsFiniteMeasure ((volume : Measure E3).restrict (Metric.ball 0 R)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let D : ℝ := (∫ x : E3, |k x|) + (volume : Measure E3).real (Metric.ball 0 R)
  have hD : ∀ η : E2, ∫ x in Metric.ball (0 : E3) R, (‖x - overPoint η 0‖⁻¹) ^ 2 ≤ D := by
    intro η
    have i1 : Integrable fun x : E3 => |k (x - overPoint η 0)| := (hk.comp_sub_right _).abs
    have i2 : IntegrableOn (fun x : E3 => |k (x - overPoint η 0)| + 1) (Metric.ball (0 : E3) R) := i1.integrableOn.add (integrable_const _)
    calc ∫ x in Metric.ball (0 : E3) R, (‖x - overPoint η 0‖⁻¹) ^ 2 ≤ ∫ x in Metric.ball (0 : E3) R, (|k (x - overPoint η 0)| + 1) :=
          integral_mono (ker_single (p := 2) le_rfl (overPoint η 0) R) i2 fun x => (hkb (x - overPoint η 0)).trans (by gcongr; exact le_abs_self _)
      _ = (∫ x in Metric.ball (0 : E3) R, |k (x - overPoint η 0)|) + (volume : Measure E3).real (Metric.ball 0 R) := by
          rw [integral_add i1.integrableOn (integrable_const _)]
          simp
      _ ≤ (∫ x : E3, |k (x - overPoint η 0)|) + (volume : Measure E3).real (Metric.ball 0 R) :=
          add_le_add (setIntegral_le_integral i1 (ae_of_all _ fun x => abs_nonneg _)) le_rfl
      _ = D := by rw [integral_sub_right_eq_self (fun x : E3 => |k x|)]
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun η => Integrable.const_mul (ker_single (p := 2) le_rfl (overPoint η 0) R) |diskSurface M a η|, ?_⟩
  refine Integrable.mono' ((diskSurface_integrable (M := M) ha).abs.mul_const D) hm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' (ae_of_all _ fun η => ?_)
  have h3 : ∀ x : E3, ‖|diskSurface M a η| * (‖x - overPoint η 0‖⁻¹) ^ 2‖ = |diskSurface M a η| * (‖x - overPoint η 0‖⁻¹) ^ 2 := fun x =>
    Real.norm_of_nonneg (by positivity)
  simp only [h3]
  rw [integral_const_mul, Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (integral_nonneg fun x => by positivity))]
  exact mul_le_mul_of_nonneg_left (hD η) (abs_nonneg _)

private lemma flux_grav_meas (M a : ℝ) : Measurable fun q : E3 × E2 => (diskSurface M a q.2 / ‖q.1 - overPoint q.2 0‖ ^ 3) • (q.1 - overPoint q.2 0) := by
  have h1 : Continuous fun q : E3 × E2 => q.1 - overPoint q.2 0 := continuous_fst.sub (continuous_overPoint_zero.comp continuous_snd)
  have h2 : Continuous fun q : E3 × E2 => diskSurface M a q.2 := (diskSurface_continuous M a).comp continuous_snd
  exact (h2.measurable.div (h1.norm.measurable.pow_const 3)).smul h1.measurable

theorem diskGrav_locallyIntegrable (G : ℝ) {M a : ℝ} (ha : 0 < a) : LocallyIntegrable (diskGrav G M a) := by
  intro x
  refine ⟨Metric.ball 0 (‖x‖ + 1), Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)), ?_⟩
  have h1 : Integrable (fun q : E3 × E2 => (diskSurface M a q.2 / ‖q.1 - overPoint q.2 0‖ ^ 3) • (q.1 - overPoint q.2 0))
      (((volume : Measure E3).restrict (Metric.ball 0 (‖x‖ + 1))).prod (volume : Measure E2)) :=
    (flux_ker_prod ha _).mono' (flux_grav_meas M a).aestronglyMeasurable (ae_of_all _ fun q => (norm_kernel _ _).le)
  exact h1.integral_prod_left.smul (-G)

theorem diskMag_locallyIntegrable (G lam : ℝ) {M a : ℝ} (ha : 0 < a) : LocallyIntegrable (diskMag G lam M a) := by
  intro x
  obtain ⟨A, hA, h⟩ := diskGrav_locallyIntegrable G (M := M) ha x
  refine ⟨A, hA, ?_⟩
  refine Integrable.mono' (h.norm.const_mul |(√G * lam)⁻¹|) ?_ (ae_of_all _ fun y => ?_)
  · exact ((flux_sign_meas.div_const _).neg.aestronglyMeasurable).smul h.aestronglyMeasurable
  · rw [diskMag, norm_smul, norm_neg, div_eq_mul_inv, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    gcongr
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_realSign_le _)

/-- The magnetic field of the disk has no divergence, also across the plane. -/
theorem diskMag_weakDiv (G lam : ℝ) {M a : ℝ} (ha : 0 < a) : HasWeakDiv (diskMag G lam M a) 0 := by
  refine ⟨diskMag_locallyIntegrable G lam ha, (continuous_const (y := (0 : ℝ))).locallyIntegrable, fun φ hφ => ?_⟩
  obtain ⟨C, R, hC, -, h2, -, h4⟩ := bounds hφ
  let T : E3 → E2 → ℝ := fun x η => diskSurface M a η * (Real.sign (x 2) * (fderiv ℝ φ x (x - overPoint η 0) / ‖x - overPoint η 0‖ ^ 3))
  have hTm : Measurable (Function.uncurry T) := by
    have h1 : Measurable fun q : E3 × E2 => (q.1, overPoint q.2 0) := measurable_fst.prodMk (continuous_overPoint_zero.measurable.comp measurable_snd)
    exact ((diskSurface_continuous M a).measurable.comp measurable_snd).mul ((flux_point_meas hφ).comp h1)
  have hT : Integrable (Function.uncurry T) ((volume : Measure E3).prod (volume : Measure E2)) := by
    have h1 : IntegrableOn (Function.uncurry T) (Metric.ball (0 : E3) R ×ˢ univ) ((volume : Measure E3).prod (volume : Measure E2)) := by
      unfold IntegrableOn
      rw [← Measure.prod_restrict, Measure.restrict_univ]
      refine ((flux_ker_prod (M := M) ha R).const_mul C).mono' hTm.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      change |diskSurface M a q.2 * _| ≤ C * (|diskSurface M a q.2| * (‖q.1 - overPoint q.2 0‖⁻¹) ^ 2)
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left (flux_point_bound h2 q.1 (overPoint q.2 0)) (abs_nonneg _)).trans (le_of_eq ?_)
      ring
    refine of_supp h1 fun q hq => ?_
    have h3 : q.1 ∉ Metric.ball (0 : E3) R := fun h => hq (Set.mem_prod.2 ⟨h, mem_univ _⟩)
    simp [Function.uncurry, T, h4 _ h3]
  have hpt : ∀ x : E3, fderiv ℝ φ x (diskMag G lam M a x) = G / (√G * lam) * ∫ η, T x η := by
    intro x
    rcases eq_or_ne (x 2) 0 with hx | hx
    · simp [diskMag, T, hx]
    · have h5 : fderiv ℝ φ x (∫ η : E2, (diskSurface M a η / ‖x - overPoint η 0‖ ^ 3) • (x - overPoint η 0)) =
          ∫ η : E2, diskSurface M a η * (fderiv ℝ φ x (x - overPoint η 0) / ‖x - overPoint η 0‖ ^ 3) := by
        rw [← ContinuousLinearMap.integral_comp_comm _ (disk_kernel_integrable ha hx).2]
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        simp only [map_smul, smul_eq_mul]
        ring
      have h6 : ∫ η, T x η = Real.sign (x 2) * ∫ η : E2, diskSurface M a η * (fderiv ℝ φ x (x - overPoint η 0) / ‖x - overPoint η 0‖ ^ 3) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun η => ?_)
        simp only [T]
        ring
      rw [diskMag, diskGrav, map_smul, map_smul, h5, h6, smul_eq_mul, smul_eq_mul]
      ring
  simp only [hpt]
  rw [integral_const_mul, integral_integral_swap hT]
  have h7 : ∀ η : E2, ∫ x, T x η = 0 := fun η => by
    simp only [T]
    rw [integral_const_mul, kernel_test_sign hφ (show (overPoint η 0) 2 = 0 from rfl), mul_zero]
  simp [h7]

end MagneticThreshold

end
