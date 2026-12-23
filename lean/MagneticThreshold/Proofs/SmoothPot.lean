/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MaxwellCapacity.SelfOperator.FarPotential
public import MaxwellCapacity.SelfOperator.NewtonKernel

/-! # The potential of a smooth density with compact support -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ## Test functions -/

private theorem smooth_split {f : E3 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    Differentiable ℝ f ∧ ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := by
  first
    | exact contDiff_infty_iff_fderiv.mp hf
    | exact ⟨hf.differentiable (by simp), hf.fderiv_right (by simp)⟩
    | exact ⟨hf.differentiable (by simp), hf.fderiv_right (by exact_mod_cast le_top)⟩

private theorem test_diff {f : E3 → ℝ} (hf : IsTest f) : Differentiable ℝ f :=
  (smooth_split hf.1).1

private theorem cs_mul {a b : E3 → ℝ} (hb : HasCompactSupport b) : HasCompactSupport (fun y => a y * b y) := by
  refine hb.mono fun y hy => Function.mem_support.mpr fun h0 => Function.mem_support.mp hy ?_
  show a y * b y = 0
  rw [h0, mul_zero]

private theorem cs_abs {b : E3 → ℝ} (hb : HasCompactSupport b) : HasCompactSupport (fun y => |b y|) := by
  refine hb.mono fun y hy => Function.mem_support.mpr fun h0 => Function.mem_support.mp hy ?_
  show |b y| = 0
  rw [h0, abs_zero]

private theorem test_deriv {f : E3 → ℝ} (hf : IsTest f) (v : E3) : IsTest (fun y => fderiv ℝ f y v) := by
  refine ⟨((smooth_split hf.1).2).clm_apply contDiff_const, ?_⟩
  refine (hf.2.fderiv (𝕜 := ℝ)).mono fun y hy => Function.mem_support.mpr fun h0 => Function.mem_support.mp hy ?_
  show fderiv ℝ f y v = 0
  simp only [h0, ContinuousLinearMap.zero_apply]

/-- The partial derivative number `i`. -/
private def dd (f : E3 → ℝ) (i : Fin 3) (y : E3) : ℝ := fderiv ℝ f y (EuclideanSpace.single i (1 : ℝ))

private theorem test_dd {f : E3 → ℝ} (hf : IsTest f) (i : Fin 3) : IsTest (dd f i) :=
  test_deriv hf (EuclideanSpace.single i (1 : ℝ))

/-! ## The kernel -/

private theorem nontriv : Nontrivial E3 := by
  first
    | infer_instance
    | exact Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; norm_num)

private theorem invPow_locInt (m : ℕ) (hm : m ≤ 2) :
    LocallyIntegrable (fun y : E3 => ‖y‖⁻¹ ^ m) volume := by
  haveI := nontriv
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E3)
  have h0 : IntegrableOn (fun s : ℝ => s ^ (2 - m)) (Icc 0 R) volume :=
    (continuous_pow (2 - m)).integrableOn_Icc
  have h2 : IntegrableOn (fun s : ℝ => s ^ (2 - m)) (Ioc 0 R) volume := h0.mono_set Ioc_subset_Icc_self
  have h1 : IntegrableOn ((Iic R).indicator (fun s : ℝ => s ^ (2 - m))) (Ioi 0) volume := by
    unfold IntegrableOn
    rw [integrable_indicator_iff measurableSet_Iic]
    unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Iic]
    exact IntegrableOn.mono_set h2 (fun s hs => ⟨hs.2, hs.1⟩)
  have hd : Module.finrank ℝ E3 - 1 = 2 := by
    rw [finrank_euclideanSpace_fin] <;> rfl
  have h3 : IntegrableOn (fun r : ℝ => r ^ (Module.finrank ℝ E3 - 1) •
      (Iic R).indicator (fun s : ℝ => s⁻¹ ^ m) r) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun h1 ?_ measurableSet_Ioi
    intro r hr
    have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
    show (Iic R).indicator (fun s : ℝ => s ^ (2 - m)) r =
      r ^ (Module.finrank ℝ E3 - 1) • (Iic R).indicator (fun s : ℝ => s⁻¹ ^ m) r
    rw [hd]
    by_cases hr1 : r ∈ Iic R
    · rw [indicator_of_mem hr1, indicator_of_mem hr1, smul_eq_mul, inv_pow]
      exact pow_sub₀ r hr0 hm
    · rw [indicator_of_notMem hr1, indicator_of_notMem hr1, smul_zero]
  have h4 : Integrable (fun y : E3 => (Iic R).indicator (fun s : ℝ => s⁻¹ ^ m) ‖y‖) volume :=
    (integrable_fun_norm_addHaar (μ := (volume : Measure E3))
      (f := (Iic R).indicator (fun s : ℝ => s⁻¹ ^ m))).mpr h3
  refine IntegrableOn.congr_fun h4.integrableOn ?_ hK.measurableSet
  intro y hy
  have hy1 : ‖y‖ ≤ R := by simpa using hR hy
  exact indicator_of_mem (mem_Iic.mpr hy1) (fun s : ℝ => s⁻¹ ^ m)

private theorem prodInt {φ : E3 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) (x : E3) (m : ℕ) (hm : m ≤ 2) :
    Integrable (fun y => φ y * ‖x - y‖⁻¹ ^ m) volume := by
  have hc : Continuous fun z : E3 => φ (x - z) := hφ.comp (continuous_const.sub continuous_id)
  have hs' : HasCompactSupport fun z : E3 => φ (x - z) := hs.comp_homeomorph (Homeomorph.subLeft x)
  have h0 : Integrable (fun z : E3 => φ (x - z) • ‖z‖⁻¹ ^ m) volume :=
    (invPow_locInt m hm).integrable_smul_left_of_hasCompactSupport hc hs'
  have h := h0.comp_sub_left x
  simpa only [sub_sub_cancel, smul_eq_mul] using h

private theorem cube (n : ℝ) : n⁻¹ ^ 3 * n = n⁻¹ ^ 2 := by
  rcases eq_or_ne n 0 with h | h
  · rw [h]; norm_num
  · calc n⁻¹ ^ 3 * n = n⁻¹ ^ 2 * (n⁻¹ * n) := by rw [pow_succ, mul_assoc]
      _ = n⁻¹ ^ 2 := by rw [inv_mul_cancel₀ h, mul_one]

private theorem green_eq (z : E3) :
    MaxwellCapacity.green 0 z = (((4 * Real.pi)⁻¹ * ‖z‖⁻¹ : ℝ) : ℂ) := by
  unfold MaxwellCapacity.green MaxwellCapacity.outgoing
  rw [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  push_cast
  ring

private theorem green_locInt : LocallyIntegrable (MaxwellCapacity.green 0) (volume : Measure E3) := by
  rw [locallyIntegrable_iff]
  intro K hK
  have h1 : Integrable (fun y : E3 => ‖y‖⁻¹ ^ 1) (volume.restrict K) :=
    (invPow_locInt 1 (by norm_num)).integrableOn_isCompact hK
  have h2 : Integrable (fun y : E3 => (4 * Real.pi)⁻¹ * ‖y‖⁻¹ ^ 1) (volume.restrict K) := h1.const_mul _
  have h3 : Integrable (fun y : E3 => (((4 * Real.pi)⁻¹ * ‖y‖⁻¹ ^ 1 : ℝ) : ℂ)) (volume.restrict K) :=
    Complex.ofRealCLM.integrable_comp h2
  have h4 : (MaxwellCapacity.green 0 : E3 → ℂ) = fun y : E3 => (((4 * Real.pi)⁻¹ * ‖y‖⁻¹ ^ 1 : ℝ) : ℂ) := by
    funext y
    rw [green_eq, pow_one]
  show Integrable (MaxwellCapacity.green 0) (volume.restrict K)
  rw [h4]
  exact h3

/-! ## Transfer from complex densities -/

private theorem bridge (f : E3 → ℝ) (x : E3) :
    MaxwellCapacity.FarPotential.pot (MaxwellCapacity.green 0) (fun y => (f y : ℂ)) x =
      (((4 * Real.pi)⁻¹ * newtonPot f x : ℝ) : ℂ) := by
  unfold MaxwellCapacity.FarPotential.pot newtonPot
  rw [← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  show (f y : ℂ) • MaxwellCapacity.green 0 (x - y) = (((4 * Real.pi)⁻¹ * (f y / ‖x - y‖) : ℝ) : ℂ)
  rw [green_eq, smul_eq_mul]
  push_cast
  ring

private theorem castD {g : E3 → ℝ} {L : E3 →L[ℝ] ℝ} {x : E3} (h : HasFDerivAt g L x) (v : E3) :
    fderiv ℝ (fun y => (g y : ℂ)) x v = ((L v : ℝ) : ℂ) := by
  have h1 : HasFDerivAt (fun y => (g y : ℂ)) (Complex.ofRealCLM.comp L) x :=
    (Complex.ofRealCLM.hasFDerivAt (x := g x)).comp x h
  rw [h1.fderiv]
  rfl

private theorem cast_contDiff {f : E3 → ℝ} (hf : IsTest f) : ContDiff ℝ (⊤ : ℕ∞) (fun y => (f y : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp hf.1

private theorem cast_cs {f : E3 → ℝ} (hf : IsTest f) : HasCompactSupport (fun y => (f y : ℂ)) := by
  refine hf.2.mono fun y hy => Function.mem_support.mpr fun h0 => Function.mem_support.mp hy ?_
  show (f y : ℂ) = 0
  rw [h0, Complex.ofReal_zero]

private theorem four_pi_ne : (4 * Real.pi) ≠ 0 := by positivity

private theorem newtonPot_contDiff {f : E3 → ℝ} (hf : IsTest f) : ContDiff ℝ (⊤ : ℕ∞) (newtonPot f) := by
  have e : newtonPot f = fun x => 4 * Real.pi * Complex.reCLM
      (MaxwellCapacity.FarPotential.pot (MaxwellCapacity.green 0) (fun y => (f y : ℂ)) x) := by
    funext x
    rw [bridge, Complex.reCLM_apply, Complex.ofReal_re, ← mul_assoc, mul_inv_cancel₀ four_pi_ne, one_mul]
  rw [e]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp
    (MaxwellCapacity.FarPotential.pot_contDiff green_locInt (cast_contDiff hf) (cast_cs hf)))

private theorem newtonPot_diff {f : E3 → ℝ} (hf : IsTest f) : Differentiable ℝ (newtonPot f) :=
  (smooth_split (newtonPot_contDiff hf)).1

/-- The derivative of the potential, put on the density. -/
private theorem newtonPot_fderiv {f : E3 → ℝ} (hf : IsTest f) (x v : E3) :
    fderiv ℝ (newtonPot f) x v = newtonPot (fun y => fderiv ℝ f y v) x := by
  have h := MaxwellCapacity.FarPotential.pot_fderiv_density green_locInt (cast_contDiff hf) (cast_cs hf) x v
  have e1 : MaxwellCapacity.FarPotential.pot (MaxwellCapacity.green 0) (fun y => (f y : ℂ)) =
      fun x => (((4 * Real.pi)⁻¹ * newtonPot f x : ℝ) : ℂ) := funext (bridge f)
  have e2 : (fun y => fderiv ℝ (fun y => (f y : ℂ)) y v) = fun y => ((fderiv ℝ f y v : ℝ) : ℂ) :=
    funext fun y => castD (test_diff hf y).hasFDerivAt v
  have e3 : MaxwellCapacity.FarPotential.pot (MaxwellCapacity.green 0) (fun y => ((fderiv ℝ f y v : ℝ) : ℂ)) x =
      (((4 * Real.pi)⁻¹ * newtonPot (fun y => fderiv ℝ f y v) x : ℝ) : ℂ) := bridge (fun y => fderiv ℝ f y v) x
  have h1 : HasFDerivAt (fun x => (4 * Real.pi)⁻¹ * newtonPot f x) ((4 * Real.pi)⁻¹ • fderiv ℝ (newtonPot f) x) x :=
    (newtonPot_diff hf x).hasFDerivAt.const_mul _
  have e4 : fderiv ℝ (fun x => (((4 * Real.pi)⁻¹ * newtonPot f x : ℝ) : ℂ)) x v =
      (((4 * Real.pi)⁻¹ * fderiv ℝ (newtonPot f) x v : ℝ) : ℂ) := castD h1 v
  rw [e1, e2, e3, e4] at h
  exact mul_left_cancel₀ (inv_ne_zero four_pi_ne) (Complex.ofReal_injective h)

/-! ## The regularized kernel -/

private def rk (ε : ℝ) (z : E3) : ℝ := (√(‖z‖ ^ 2 + ε ^ 2))⁻¹

private theorem rk_nonneg (ε : ℝ) (z : E3) : 0 ≤ rk ε z := inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem rk_le (ε : ℝ) {z : E3} (hz : z ≠ 0) : rk ε z ≤ ‖z‖⁻¹ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  exact inv_anti₀ hp ((Real.le_sqrt' hp).mpr (le_add_of_nonneg_right (sq_nonneg ε)))

private theorem rk_cont {ε : ℝ} (hε : 0 < ε) : Continuous (rk ε) := by
  show Continuous fun z : E3 => (√(‖z‖ ^ 2 + ε ^ 2))⁻¹
  have h1 : Continuous fun z : E3 => √(‖z‖ ^ 2 + ε ^ 2) :=
    Real.continuous_sqrt.comp ((continuous_norm.pow 2).add continuous_const)
  exact h1.inv₀ fun z => (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem rk_tendsto {z : E3} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => rk (1 / ((n : ℝ) + 1)) z) atTop (𝓝 (‖z‖⁻¹)) := by
  have h0 : Tendsto (fun n : ℕ => ‖z‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (‖z‖ ^ 2 + 0 ^ 2)) :=
    tendsto_const_nhds.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2)
  have h : Tendsto (fun n : ℕ => √(‖z‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)) atTop (𝓝 (√(‖z‖ ^ 2 + 0 ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp h0
  have e : √(‖z‖ ^ 2 + 0 ^ 2) = ‖z‖ := by
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg z)]
  rw [e] at h
  exact h.inv₀ (norm_ne_zero_iff.mpr hz)

private theorem rk_line {ε : ℝ} (hε : 0 < ε) (x y v : E3) :
    HasLineDerivAt ℝ (fun y => rk ε (x - y)) (rk ε (x - y) ^ 3 * ⟪x - y, v⟫) y v := by
  have hz : x - (y + (0 : ℝ) • v) = x - y := by rw [zero_smul, add_zero]
  have h1 : HasDerivAt (fun t : ℝ => x - (y + t • v)) (-((1 : ℝ) • v)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y).const_sub x
  rw [one_smul] at h1
  have h2 : HasDerivAt (fun t : ℝ => ‖x - (y + t • v)‖ ^ 2) (2 * ⟪x - (y + (0 : ℝ) • v), -v⟫) 0 := h1.norm_sq
  rw [hz, inner_neg_right] at h2
  have h3 : HasDerivAt (fun t : ℝ => ‖x - (y + t • v)‖ ^ 2 + ε ^ 2) (2 * -⟪x - y, v⟫) 0 := h2.add_const (ε ^ 2)
  have hs : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  have h4 := h3.sqrt (by simp only [hz]; exact hs.ne')
  simp only [hz] at h4
  have h5 := h4.inv (by simp only [hz]; exact (Real.sqrt_pos.mpr hs).ne')
  simp only [hz] at h5
  have h6 : HasDerivAt (fun t : ℝ => rk ε (x - (y + t • v))) _ 0 := h5
  have h7 : HasDerivAt (fun t : ℝ => rk ε (x - (y + t • v))) (rk ε (x - y) ^ 3 * ⟪x - y, v⟫) 0 :=
    h6.congr_deriv (by unfold rk; ring)
  exact h7

/-- Integration by parts with the regularized kernel. -/
private theorem rk_parts {ε : ℝ} (hε : 0 < ε) {f : E3 → ℝ} (hf : IsTest f) (x v : E3) :
    ∫ y, rk ε (x - y) * fderiv ℝ f y v = -∫ y, rk ε (x - y) ^ 3 * ⟪x - y, v⟫ * f y := by
  have hsub : Continuous fun y : E3 => x - y := continuous_const.sub continuous_id
  have hk : Continuous fun y : E3 => rk ε (x - y) := (rk_cont hε).comp hsub
  have hin : Continuous fun y : E3 => ⟪x - y, v⟫ := by fun_prop
  have hk3 : Continuous fun y : E3 => rk ε (x - y) ^ 3 * ⟪x - y, v⟫ := (hk.pow 3).mul hin
  have hfc : Continuous f := (test_diff hf).continuous
  have hd := test_deriv hf v
  have hdc : Continuous fun y => fderiv ℝ f y v := (test_diff hd).continuous
  have i1 : Integrable (fun y => rk ε (x - y) ^ 3 * ⟪x - y, v⟫ * f y) volume :=
    (hk3.mul hfc).integrable_of_hasCompactSupport (cs_mul (a := fun y => rk ε (x - y) ^ 3 * ⟪x - y, v⟫) hf.2)
  have i2 : Integrable (fun y => rk ε (x - y) * fderiv ℝ f y v) volume :=
    (hk.mul hdc).integrable_of_hasCompactSupport (cs_mul (a := fun y => rk ε (x - y)) hd.2)
  have i3 : Integrable (fun y => rk ε (x - y) * f y) volume :=
    (hk.mul hfc).integrable_of_hasCompactSupport (cs_mul (a := fun y => rk ε (x - y)) hf.2)
  exact integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := (volume : Measure E3))
    (f := fun y => rk ε (x - y)) (f' := fun y => rk ε (x - y) ^ 3 * ⟪x - y, v⟫)
    (g := f) (g' := fun y => fderiv ℝ f y v) (v := v) (B := ContinuousLinearMap.mul ℝ ℝ) i1 i2 i3
    (fun y _ => rk_line hε x y v) (fun y _ => (test_diff hf y).hasFDerivAt.hasLineDerivAt v)

/-- Dominated convergence for kernels against a continuous function with compact support. -/
private theorem kernel_lim {k : ℕ → E3 → ℝ} {k₀ : E3 → ℝ} (hk : ∀ n, Continuous (k n)) (C : ℝ) (m : ℕ) (hm : m ≤ 2)
    (hb : ∀ n, ∀ z ≠ 0, |k n z| ≤ C * ‖z‖⁻¹ ^ m) (hl : ∀ z ≠ 0, Tendsto (fun n => k n z) atTop (𝓝 (k₀ z)))
    {φ : E3 → ℝ} (hφ : Continuous φ) (hs : HasCompactSupport φ) (x : E3) :
    Tendsto (fun n => ∫ y, k n (x - y) * φ y) atTop (𝓝 (∫ y, k₀ (x - y) * φ y)) := by
  haveI := nontriv
  have hne : ∀ᵐ y : E3 ∂volume, x - y ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure E3)) x)] with y hy
    exact sub_ne_zero.mpr fun h => hy (mem_singleton_iff.mpr h.symm)
  have hsub : Continuous fun y : E3 => x - y := continuous_const.sub continuous_id
  refine tendsto_integral_of_dominated_convergence (fun y => C * (|φ y| * ‖x - y‖⁻¹ ^ m)) ?_ ?_ ?_ ?_
  · exact fun n => (((hk n).comp hsub).mul hφ).aestronglyMeasurable
  · exact (prodInt hφ.abs (cs_abs hs) x m hm).const_mul C
  · intro n
    filter_upwards [hne] with y hy
    show ‖k n (x - y) * φ y‖ ≤ C * (|φ y| * ‖x - y‖⁻¹ ^ m)
    rw [Real.norm_eq_abs, abs_mul]
    calc |k n (x - y)| * |φ y| ≤ C * ‖x - y‖⁻¹ ^ m * |φ y| :=
          mul_le_mul_of_nonneg_right (hb n _ hy) (abs_nonneg _)
      _ = C * (|φ y| * ‖x - y‖⁻¹ ^ m) := by ring
  · filter_upwards [hne] with y hy
    exact (hl _ hy).mul_const (φ y)

/-- The derivative of the potential, put on the kernel. -/
private theorem newtonPot_kernel {f : E3 → ℝ} (hf : IsTest f) (x v : E3) :
    fderiv ℝ (newtonPot f) x v = -∫ y, f y / ‖x - y‖ ^ 3 * ⟪x - y, v⟫ := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hin : Continuous fun z : E3 => ⟪z, v⟫ := by fun_prop
  have hd := test_deriv hf v
  have A : Tendsto (fun n : ℕ => ∫ y, rk (1 / ((n : ℝ) + 1)) (x - y) * fderiv ℝ f y v) atTop
      (𝓝 (∫ y, ‖x - y‖⁻¹ * fderiv ℝ f y v)) := by
    refine kernel_lim (k := fun n : ℕ => rk (1 / ((n : ℝ) + 1))) (k₀ := fun z => ‖z‖⁻¹)
      (fun n => rk_cont (hpos n)) 1 1 (by norm_num) ?_ (fun z hz => rk_tendsto hz) (test_diff hd).continuous hd.2 x
    intro n z hz
    show |rk (1 / ((n : ℝ) + 1)) z| ≤ 1 * ‖z‖⁻¹ ^ 1
    rw [abs_of_nonneg (rk_nonneg _ z), one_mul, pow_one]
    exact rk_le _ hz
  have B : Tendsto (fun n : ℕ => ∫ y, rk (1 / ((n : ℝ) + 1)) (x - y) ^ 3 * ⟪x - y, v⟫ * f y) atTop
      (𝓝 (∫ y, ‖x - y‖⁻¹ ^ 3 * ⟪x - y, v⟫ * f y)) := by
    refine kernel_lim (k := fun (n : ℕ) z => rk (1 / ((n : ℝ) + 1)) z ^ 3 * ⟪z, v⟫)
      (k₀ := fun z => ‖z‖⁻¹ ^ 3 * ⟪z, v⟫) (fun n => ((rk_cont (hpos n)).pow 3).mul hin) ‖v‖ 2 le_rfl ?_
      (fun z hz => ((rk_tendsto hz).pow 3).mul_const _) (test_diff hf).continuous hf.2 x
    intro n z hz
    show |rk (1 / ((n : ℝ) + 1)) z ^ 3 * ⟪z, v⟫| ≤ ‖v‖ * ‖z‖⁻¹ ^ 2
    rw [abs_mul, abs_of_nonneg (pow_nonneg (rk_nonneg _ z) 3)]
    calc rk (1 / ((n : ℝ) + 1)) z ^ 3 * |⟪z, v⟫| ≤ ‖z‖⁻¹ ^ 3 * (‖z‖ * ‖v‖) :=
          mul_le_mul (pow_le_pow_left₀ (rk_nonneg _ z) (rk_le _ hz) 3) (abs_real_inner_le_norm z v)
            (abs_nonneg _) (by positivity)
      _ = ‖v‖ * (‖z‖⁻¹ ^ 3 * ‖z‖) := by ring
      _ = ‖v‖ * ‖z‖⁻¹ ^ 2 := by rw [cube]
  have E : (fun n : ℕ => ∫ y, rk (1 / ((n : ℝ) + 1)) (x - y) * fderiv ℝ f y v) =
      fun n : ℕ => -∫ y, rk (1 / ((n : ℝ) + 1)) (x - y) ^ 3 * ⟪x - y, v⟫ * f y :=
    funext fun n => rk_parts (hpos n) hf x v
  rw [E] at A
  have h := tendsto_nhds_unique A B.neg
  rw [newtonPot_fderiv hf]
  have e1 : newtonPot (fun y => fderiv ℝ f y v) x = ∫ y, ‖x - y‖⁻¹ * fderiv ℝ f y v := by
    unfold newtonPot
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show fderiv ℝ f y v / ‖x - y‖ = ‖x - y‖⁻¹ * fderiv ℝ f y v
    rw [div_eq_inv_mul]
  have e2 : ∫ y, f y / ‖x - y‖ ^ 3 * ⟪x - y, v⟫ = ∫ y, ‖x - y‖⁻¹ ^ 3 * ⟪x - y, v⟫ * f y := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show f y / ‖x - y‖ ^ 3 * ⟪x - y, v⟫ = ‖x - y‖⁻¹ ^ 3 * ⟪x - y, v⟫ * f y
    rw [inv_pow, div_eq_mul_inv]
    ring
  rw [e1, e2]
  exact h

/-! ## Decay -/

private theorem far_int {f : E3 → ℝ} (hf : IsTest f) (m : ℕ) (hm : m ≤ 2) :
    ∃ A ρ : ℝ, ∀ x : E3, ρ ≤ ‖x‖ → ∫ y, |f y| * ‖x - y‖⁻¹ ^ m ≤ A * (1 + ‖x‖)⁻¹ ^ m := by
  obtain ⟨R, hR⟩ := hf.2.isCompact.isBounded.subset_closedBall (0 : E3)
  have hfc : Continuous f := (test_diff hf).continuous
  have hi : Integrable (fun y => |f y|) volume := hfc.abs.integrable_of_hasCompactSupport (cs_abs hf.2)
  refine ⟨(∫ y, |f y|) * 2 ^ m, 2 * |R| + 1, fun x hx => ?_⟩
  have hx0 : 0 < 1 + ‖x‖ := by positivity
  have hpt : ∀ y, |f y| * ‖x - y‖⁻¹ ^ m ≤ |f y| * (2 * (1 + ‖x‖)⁻¹) ^ m := by
    intro y
    by_cases h0 : f y = 0
    · rw [h0, abs_zero, zero_mul, zero_mul]
    · have hy : ‖y‖ ≤ R := by
        simpa using hR (subset_tsupport f (Function.mem_support.mpr h0))
      have h1 : (1 + ‖x‖) / 2 ≤ ‖x - y‖ := by
        have h2 := norm_sub_norm_le x y
        have h3 := le_abs_self R
        linarith
      have h4 : ‖x - y‖⁻¹ ≤ 2 * (1 + ‖x‖)⁻¹ := by
        have h5 := inv_anti₀ (by positivity : 0 < (1 + ‖x‖) / 2) h1
        rwa [inv_div, div_eq_mul_inv] at h5
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h4 m) (abs_nonneg _)
  calc ∫ y, |f y| * ‖x - y‖⁻¹ ^ m ≤ ∫ y, |f y| * (2 * (1 + ‖x‖)⁻¹) ^ m :=
        integral_mono (prodInt hfc.abs (cs_abs hf.2) x m hm) (hi.mul_const _) hpt
    _ = (∫ y, |f y|) * 2 ^ m * (1 + ‖x‖)⁻¹ ^ m := by rw [integral_mul_const, mul_pow, mul_assoc]

private theorem decay_glue {g : E3 → ℝ} (hg : Continuous g) (m : ℕ) (A ρ : ℝ)
    (h : ∀ x : E3, ρ ≤ ‖x‖ → g x ≤ A * (1 + ‖x‖)⁻¹ ^ m) :
    ∃ C : ℝ, ∀ x : E3, g x ≤ C / (1 + ‖x‖) ^ m := by
  have hc : Continuous fun x : E3 => g x * (1 + ‖x‖) ^ m :=
    hg.mul ((continuous_const.add continuous_norm).pow m)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max A M, fun x => ?_⟩
  have hp : 0 < (1 + ‖x‖) ^ m := by positivity
  rw [le_div_iff₀ hp]
  rcases le_total ρ ‖x‖ with hx | hx
  · have h1 := mul_le_mul_of_nonneg_right (h x hx) hp.le
    have h2 : A * (1 + ‖x‖)⁻¹ ^ m * (1 + ‖x‖) ^ m = A := by
      rw [inv_pow, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one]
    rw [h2] at h1
    exact h1.trans (le_max_left _ _)
  · have h1 := hM x (by simpa using hx)
    exact ((Real.le_norm_self _).trans h1).trans (le_max_right _ _)

private theorem newtonPot_abs_le {f : E3 → ℝ} (hf : IsTest f) (x : E3) :
    |newtonPot f x| ≤ ∫ y, |f y| * ‖x - y‖⁻¹ ^ 1 := by
  have h := prodInt (test_diff hf).continuous.abs (cs_abs hf.2) x 1 (by norm_num)
  unfold newtonPot
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le h (Eventually.of_forall fun y => ?_)
  show ‖f y / ‖x - y‖‖ ≤ |f y| * ‖x - y‖⁻¹ ^ 1
  rw [Real.norm_eq_abs, abs_div, abs_norm, pow_one, div_eq_mul_inv]

private theorem newtonPot_grad_le {f : E3 → ℝ} (hf : IsTest f) (x : E3) :
    ‖fderiv ℝ (newtonPot f) x‖ ≤ ∫ y, |f y| * ‖x - y‖⁻¹ ^ 2 := by
  have h := prodInt (test_diff hf).continuous.abs (cs_abs hf.2) x 2 le_rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun y =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr (norm_nonneg _)) 2)) fun v => ?_
  rw [newtonPot_kernel hf, norm_neg, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (h.mul_const ‖v‖) (Eventually.of_forall fun y => ?_)
  show ‖f y / ‖x - y‖ ^ 3 * ⟪x - y, v⟫‖ ≤ |f y| * ‖x - y‖⁻¹ ^ 2 * ‖v‖
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_norm, div_eq_mul_inv, ← inv_pow]
  calc |f y| * ‖x - y‖⁻¹ ^ 3 * |⟪x - y, v⟫| ≤ |f y| * ‖x - y‖⁻¹ ^ 3 * (‖x - y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = |f y| * (‖x - y‖⁻¹ ^ 3 * ‖x - y‖) * ‖v‖ := by
        simp only [mul_assoc]
    _ = |f y| * ‖x - y‖⁻¹ ^ 2 * ‖v‖ := by rw [cube]

private theorem newtonPot_decay {f : E3 → ℝ} (hf : IsTest f) :
    ∃ C : ℝ, ∀ x, |newtonPot f x| ≤ C / (1 + ‖x‖) ∧ ‖fderiv ℝ (newtonPot f) x‖ ≤ C / (1 + ‖x‖) ^ 2 := by
  have hN := smooth_split (newtonPot_contDiff hf)
  obtain ⟨A₁, ρ₁, h₁⟩ := far_int hf 1 (by norm_num)
  obtain ⟨A₂, ρ₂, h₂⟩ := far_int hf 2 le_rfl
  obtain ⟨C₁, H₁⟩ := decay_glue (g := fun x => |newtonPot f x|) hN.1.continuous.abs 1 A₁ ρ₁
    fun x hx => (newtonPot_abs_le hf x).trans (h₁ x hx)
  obtain ⟨C₂, H₂⟩ := decay_glue (g := fun x => ‖fderiv ℝ (newtonPot f) x‖) hN.2.continuous.norm 2 A₂ ρ₂
    fun x hx => (newtonPot_grad_le hf x).trans (h₂ x hx)
  refine ⟨max C₁ C₂, fun x => ⟨?_, ?_⟩⟩
  · have h := H₁ x
    rw [pow_one] at h
    exact h.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (H₂ x).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-! ## The Poisson equation -/

private theorem div_int {φ : E3 → ℝ} (hφ : IsTest φ) (x : E3) : Integrable (fun y => φ y / ‖x - y‖) volume := by
  have h := prodInt (test_diff hφ).continuous hφ.2 x 1 (by norm_num)
  simpa only [pow_one, ← div_eq_mul_inv] using h

/-- The potential of the Laplacian. -/
private theorem lap_pot {f : E3 → ℝ} (hf : IsTest f) (x : E3) :
    ∑ i, newtonPot (dd (dd f i) i) x = 4 * Real.pi * -f x := by
  have h := MaxwellCapacity.newton_representation (fun y => (f y : ℂ)) (cast_contDiff hf) (cast_cs hf) x
  have e2 : ∀ (i : Fin 3) (y : E3),
      fderiv ℝ (fun y' => fderiv ℝ (fun y => (f y : ℂ)) y' (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) = ((dd (dd f i) i y : ℝ) : ℂ) := by
    intro i y
    have e1 : (fun y' => fderiv ℝ (fun y => (f y : ℂ)) y' (EuclideanSpace.single i 1)) =
        fun y' => ((dd f i y' : ℝ) : ℂ) :=
      funext fun y' => castD (test_diff hf y').hasFDerivAt _
    rw [e1]
    exact castD (test_diff (test_dd hf i) y).hasFDerivAt _
  have h2 : ∫ y, (((4 * Real.pi)⁻¹ * ∑ i, dd (dd f i) i y / ‖x - y‖ : ℝ) : ℂ) = ((-f x : ℝ) : ℂ) := by
    rw [Complex.ofReal_neg]
    refine Eq.trans ?_ h
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [e2, green_eq]
    push_cast
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [integral_complex_ofReal] at h2
  have h3 := Complex.ofReal_injective h2
  rw [integral_const_mul, integral_finset_sum _ fun i _ => div_int (test_dd (test_dd hf i) i) x] at h3
  have h4 : (4 * Real.pi)⁻¹ * ∑ i, newtonPot (dd (dd f i) i) x = -f x := h3
  exact (inv_mul_eq_iff_eq_mul₀ four_pi_ne).mp h4

private theorem grad_inner (g : E3 → ℝ) (x v : E3) : ⟪gradient g x, v⟫ = fderiv ℝ g x v := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

private theorem fderiv_gradient (ψ N : E3 → ℝ) (x : E3) :
    fderiv ℝ ψ x (gradient N x) = ∑ i, dd N i x * dd ψ i x := by
  rw [← grad_inner ψ x (gradient N x), ← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gradient N x) (EuclideanSpace.basisFun (Fin 3) ℝ i), grad_inner, grad_inner,
    EuclideanSpace.basisFun_apply, mul_comm]
  rfl

private theorem newtonPot_poisson {f ψ : E3 → ℝ} (hf : IsTest f) (hψ : IsTest ψ) :
    ∫ x, fderiv ℝ ψ x (gradient (newtonPot f) x) = 4 * Real.pi * ∫ x, f x * ψ x := by
  have hψc : Continuous ψ := (test_diff hψ).continuous
  have d1 : ∀ i, dd (newtonPot f) i = newtonPot (dd f i) := fun i => funext fun x => newtonPot_fderiv hf x _
  have d2 : ∀ i, dd (newtonPot (dd f i)) i = newtonPot (dd (dd f i) i) := fun i =>
    funext fun x => newtonPot_fderiv (test_dd hf i) x _
  have c1 : ∀ i, Continuous (newtonPot (dd f i)) := fun i => (newtonPot_diff (test_dd hf i)).continuous
  have c2 : ∀ i, Continuous (newtonPot (dd (dd f i) i)) := fun i =>
    (newtonPot_diff (test_dd (test_dd hf i) i)).continuous
  have i1 : ∀ i, Integrable (fun x => newtonPot (dd f i) x * dd ψ i x) volume := fun i =>
    ((c1 i).mul (test_diff (test_dd hψ i)).continuous).integrable_of_hasCompactSupport (cs_mul (test_dd hψ i).2)
  have i2 : ∀ i, Integrable (fun x => newtonPot (dd (dd f i) i) x * ψ x) volume := fun i =>
    ((c2 i).mul hψc).integrable_of_hasCompactSupport (cs_mul hψ.2)
  have i3 : ∀ i, Integrable (fun x => newtonPot (dd f i) x * ψ x) volume := fun i =>
    ((c1 i).mul hψc).integrable_of_hasCompactSupport (cs_mul hψ.2)
  have parts : ∀ i, ∫ x, newtonPot (dd f i) x * dd ψ i x = -∫ x, newtonPot (dd (dd f i) i) x * ψ x := by
    intro i
    have j : Integrable (fun x => dd (newtonPot (dd f i)) i x * ψ x) volume := by
      rw [d2 i]
      exact i2 i
    have h : ∫ x, newtonPot (dd f i) x * dd ψ i x = -∫ x, dd (newtonPot (dd f i)) i x * ψ x :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure E3))
        (f := newtonPot (dd f i)) (g := ψ) (v := EuclideanSpace.single i (1 : ℝ)) j (i1 i) (i3 i)
        (fun x _ => newtonPot_diff (test_dd hf i) x) (fun x _ => test_diff hψ x)
    rw [d2 i] at h
    exact h
  calc ∫ x, fderiv ℝ ψ x (gradient (newtonPot f) x) = ∫ x, ∑ i, newtonPot (dd f i) x * dd ψ i x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show fderiv ℝ ψ x (gradient (newtonPot f) x) = ∑ i, newtonPot (dd f i) x * dd ψ i x
        rw [fderiv_gradient]
        exact Finset.sum_congr rfl fun i _ => by rw [d1 i]
    _ = ∑ i, ∫ x, newtonPot (dd f i) x * dd ψ i x := integral_finset_sum _ fun i _ => i1 i
    _ = ∑ i, -∫ x, newtonPot (dd (dd f i) i) x * ψ x := Finset.sum_congr rfl fun i _ => parts i
    _ = -∫ x, ∑ i, newtonPot (dd (dd f i) i) x * ψ x := by
        rw [Finset.sum_neg_distrib, integral_finset_sum _ fun i _ => i2 i]
    _ = -∫ x, -(4 * Real.pi) * (f x * ψ x) := by
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        show ∑ i, newtonPot (dd (dd f i) i) x * ψ x = -(4 * Real.pi) * (f x * ψ x)
        rw [← Finset.sum_mul, lap_pot hf x]
        ring
    _ = 4 * Real.pi * ∫ x, f x * ψ x := by
        rw [integral_const_mul]
        ring

/-- The potential of a test function is smooth, its derivative is given by the kernel, both decay at infinity, and it solves the Poisson
equation in the weak sense. -/
theorem newtonPot_test {f : E3 → ℝ} (hf : IsTest f) :
    ContDiff ℝ ∞ (newtonPot f) ∧
    (∀ x v, fderiv ℝ (newtonPot f) x v = -∫ y, f y / ‖x - y‖ ^ 3 * ⟪x - y, v⟫) ∧
    (∃ C : ℝ, ∀ x, |newtonPot f x| ≤ C / (1 + ‖x‖) ∧ ‖fderiv ℝ (newtonPot f) x‖ ≤ C / (1 + ‖x‖) ^ 2) ∧
    ∀ ψ : E3 → ℝ, IsTest ψ → ∫ x, fderiv ℝ ψ x (gradient (newtonPot f) x) = 4 * Real.pi * ∫ x, f x * ψ x :=
  ⟨newtonPot_contDiff hf, newtonPot_kernel hf, newtonPot_decay hf, fun _ hψ => newtonPot_poisson hf hψ⟩

end MagneticThreshold

end
