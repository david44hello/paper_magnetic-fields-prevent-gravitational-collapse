/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerFub

/-! # Cut-off functions of the height -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ}

/-- Cut-off functions that grow to one. -/
structure IsCutoff (χ : ℕ → ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ∀ n, ContDiff ℝ ∞ (χ n)
  compact : ∀ n, HasCompactSupport (χ n)
  nonneg : ∀ n z, 0 ≤ χ n z
  le_one : ∀ n z, χ n z ≤ 1
  tendsto : ∀ z, Tendsto (fun n => χ n z) atTop (𝓝 1)
  deriv_le : ∀ n z, |deriv (χ n) z| ≤ C * (1 + |z|)⁻¹
  deriv_tendsto : ∀ z, Tendsto (fun n => deriv (χ n) z) atTop (𝓝 0)

theorem exists_cutoff : ∃ χ C, IsCutoff χ C := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  have hbd : Differentiable ℝ b := hb.differentiable (by simp)
  have hcd : Continuous (deriv b) := hb.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := b.hasCompactSupport.deriv.exists_bound_of_continuous hcd
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hsupp : ∀ t : ℝ, 2 < |t| → deriv b t = 0 := by
    intro t ht
    by_contra h
    have h1 : t ∈ tsupport b := support_deriv_subset h
    rw [b.tsupport_eq, mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    exact absurd h1 (not_le.mpr ht)
  have hp : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have hder : ∀ (n : ℕ) (z : ℝ), deriv (fun z => b (((n : ℝ) + 1)⁻¹ * z)) z = ((n : ℝ) + 1)⁻¹ * deriv b (((n : ℝ) + 1)⁻¹ * z) := by
    intro n z
    have h1 : HasDerivAt (fun z : ℝ => ((n : ℝ) + 1)⁻¹ * z) (((n : ℝ) + 1)⁻¹) z := by simpa using (hasDerivAt_id z).const_mul (((n : ℝ) + 1)⁻¹)
    have h2 : deriv (fun z => b (((n : ℝ) + 1)⁻¹ * z)) z = deriv b (((n : ℝ) + 1)⁻¹ * z) * ((n : ℝ) + 1)⁻¹ := ((hbd _).hasDerivAt.comp z h1).deriv
    rw [h2, mul_comm]
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨fun n z => b (((n : ℝ) + 1)⁻¹ * z), 3 * C, ⟨fun n => hb.comp (by fun_prop), fun n => ?_, fun n z => b.nonneg, fun n z => b.le_one, fun z => ?_, fun n z => ?_, fun z => ?_⟩⟩
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (2 * (n + 1))) fun z hz => ?_
    have h1 : ((n : ℝ) + 1)⁻¹ * z ∈ Function.support b := hz
    rw [b.support_eq, mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hp n)), ← div_eq_inv_mul, div_lt_iff₀ (hp n)] at h1
    rw [mem_closedBall_zero_iff]; exact h1.le
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨m, hm⟩ := exists_nat_ge |z|
    filter_upwards [eventually_ge_atTop m] with n hn
    refine (b.one_of_mem_closedBall ?_).symm
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (hp n)), ← div_eq_inv_mul, div_le_iff₀ (hp n)]
    have : (m : ℝ) ≤ n := by exact_mod_cast hn
    show |z| ≤ 1 * ((n : ℝ) + 1)
    linarith
  · rw [hder, abs_mul, abs_of_pos (inv_pos.mpr (hp n))]
    by_cases h : 2 < |((n : ℝ) + 1)⁻¹ * z|
    · rw [hsupp _ h, abs_zero, mul_zero]; positivity
    · rw [not_lt, abs_mul, abs_of_pos (inv_pos.mpr (hp n)), ← div_eq_inv_mul, div_le_iff₀ (hp n)] at h
      have h1 : |deriv b (((n : ℝ) + 1)⁻¹ * z)| ≤ C := hC _
      have h2 : ((n : ℝ) + 1)⁻¹ ≤ 3 * (1 + |z|)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← div_eq_inv_mul, div_le_iff₀ (hp n)]
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      calc _ ≤ 3 * (1 + |z|)⁻¹ * C := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
        _ = _ := by ring
  · simp_rw [hder]
    refine squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * C) (fun n => ?_) (by simpa using hlim.mul_const C)
    rw [norm_mul, Real.norm_of_nonneg (inv_pos.mpr (hp n)).le]
    exact mul_le_mul_of_nonneg_left (hC _) (inv_pos.mpr (hp n)).le

theorem integrable_one_add_abs_inv_sq : Integrable fun z : ℝ => ((1 + |z|)⁻¹) ^ 2 := by
  refine integrable_inv_one_add_sq.mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity), inv_pow]
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg z, sq_abs z]

variable {χ : ℕ → ℝ → ℝ} {C : ℝ}

/-- The integrals over the parts that are cut off tend to the whole integral. -/
theorem IsCutoff.tendsto_integral (hχ : IsCutoff χ C) {g : E3 → ℝ} (hg : IntegrableOn g (layerCell L)) :
    Tendsto (fun n => ∫ x in layerCell L, χ n (x 2) * g x) atTop (𝓝 (∫ x in layerCell L, g x)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖) (fun n => ?_) hg.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
  · exact ((hχ.smooth n).continuous.comp (by fun_prop : Continuous fun x : E3 => x 2)).aestronglyMeasurable.mul hg.aestronglyMeasurable
  · rw [norm_mul, Real.norm_of_nonneg (hχ.nonneg n _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one n _)
  · simpa using (hχ.tendsto (x 2)).mul_const (g x)

/-- The terms with the derivative of the cut-off function tend to zero. -/
theorem IsCutoff.tendsto_deriv (hχ : IsCutoff χ C) {u w g : E3 → ℝ} (hu : MemLp u 2 (volume.restrict (layerCell L)))
    (hw : AEStronglyMeasurable w (volume.restrict (layerCell L))) (hg : MemLp g 2 (volume.restrict (layerCell L))) {A : ℝ}
    (hb : ∀ᵐ x ∂volume.restrict (layerCell L), |w x| ≤ A + |g x|) :
    Tendsto (fun n => ∫ x in layerCell L, deriv (χ n) (x 2) * (u x * w x)) atTop (𝓝 0) := by
  have hC : 0 ≤ C := by have := (abs_nonneg _).trans (hχ.deriv_le 0 0); simpa using this
  have h1 : MemLp (fun x : E3 => (1 + |x 2|)⁻¹) 2 (volume.restrict (layerCell L)) := by
    have hm : AEStronglyMeasurable (fun x : E3 => (1 + |x 2|)⁻¹) (volume.restrict (layerCell L)) :=
      (by fun_prop : Measurable fun x : E3 => (1 + |x 2|)⁻¹).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    exact integrableOn_height integrable_one_add_abs_inv_sq
  have i1 : Integrable (fun x => |u x| * (1 + |x 2|)⁻¹) (volume.restrict (layerCell L)) := hu.abs.integrable_mul h1
  have i2 : Integrable (fun x => |u x| * |g x|) (volume.restrict (layerCell L)) := hu.abs.integrable_mul hg.abs
  rw [show (0 : ℝ) = ∫ x in layerCell L, (0 : ℝ) by simp]
  refine tendsto_integral_of_dominated_convergence (fun x => C * A * (|u x| * (1 + |x 2|)⁻¹) + C * (|u x| * |g x|)) (fun n => ?_)
    ((i1.const_mul _).add (i2.const_mul _)) (fun n => ?_) (ae_of_all _ fun x => ?_)
  · exact (((hχ.smooth n).continuous_deriv (by simp)).comp (by fun_prop : Continuous fun x : E3 => x 2)).aestronglyMeasurable.mul (hu.aestronglyMeasurable.mul hw)
  · filter_upwards [hb] with x hx
    have h2 := hχ.deriv_le n (x 2)
    have h3 : (1 + |x 2|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg (x 2)])
    have h4 : 0 < (1 + |x 2|)⁻¹ := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |deriv (χ n) (x 2)| * (|u x| * |w x|) ≤ C * (1 + |x 2|)⁻¹ * (|u x| * (A + |g x|)) :=
          mul_le_mul h2 (mul_le_mul_of_nonneg_left hx (abs_nonneg _)) (by positivity) (by positivity)
      _ = C * A * (|u x| * (1 + |x 2|)⁻¹) + C * (|u x| * |g x|) * (1 + |x 2|)⁻¹ := by ring
      _ ≤ _ := by
          have : C * (|u x| * |g x|) * (1 + |x 2|)⁻¹ ≤ C * (|u x| * |g x|) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
          linarith
  · simpa using (hχ.deriv_tendsto (x 2)).mul_const (u x * w x)

/-- If the integrals of the parts of a nonnegative function converge, the function is integrable and the limit is its integral. -/
theorem IsCutoff.integrable_of_tendsto (hχ : IsCutoff χ C) {q : E3 → ℝ} (hq : AEStronglyMeasurable q (volume.restrict (layerCell L)))
    (h₀ : ∀ᵐ x ∂volume.restrict (layerCell L), 0 ≤ q x) (hi : ∀ n, IntegrableOn (fun x => χ n (x 2) * q x) (layerCell L)) {l : ℝ}
    (hl : Tendsto (fun n => ∫ x in layerCell L, χ n (x 2) * q x) atTop (𝓝 l)) : IntegrableOn q (layerCell L) ∧ ∫ x in layerCell L, q x = l := by
  have h0 : ∀ n, 0 ≤ᵐ[volume.restrict (layerCell L)] fun x => χ n (x 2) * q x := fun n => by
    filter_upwards [h₀] with x hx; exact mul_nonneg (hχ.nonneg n _) hx
  have h1 : ∫⁻ x in layerCell L, ENNReal.ofReal (q x) ≤ liminf (fun n => ∫⁻ x in layerCell L, ENNReal.ofReal (χ n (x 2) * q x)) atTop := by
    refine le_trans (lintegral_mono fun x => ?_) (lintegral_liminf_le' fun n => (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    refine le_of_eq (Tendsto.liminf_eq ?_).symm
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    simpa using (hχ.tendsto (x 2)).mul_const (q x)
  have h2 : Tendsto (fun n => ∫⁻ x in layerCell L, ENNReal.ofReal (χ n (x 2) * q x)) atTop (𝓝 (ENNReal.ofReal l)) := by
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (h0 _)]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hl
  have h3 : IntegrableOn q (layerCell L) := by
    refine ⟨hq, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h₀]
    exact (h1.trans_eq h2.liminf_eq).trans_lt ENNReal.ofReal_lt_top
  exact ⟨h3, tendsto_nhds_unique (hχ.tendsto_integral h3) hl⟩

/-- A function whose mean over the planes is zero does not see functions of the height. -/
theorem zero_mean_integral (hL : 0 < L) {g : E3 → ℝ} (hg : LocallyIntegrable g) (h₀ : ∀ᵐ z, planeMean L g z = 0) {k : ℝ → ℝ} (hk : Measurable k) {A : ℝ}
    (hA : ∀ z, |k z| ≤ A) {φ : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun x => φ (x 2) * (k (x 2) * g x)) (layerCell L) ∧ ∫ x in layerCell L, φ (x 2) * (k (x 2) * g x) = 0 := by
  have hkm : Measurable fun x : E3 => k (x 2) := hk.comp (by fun_prop)
  have hl : LocallyIntegrable fun x : E3 => k (x 2) * g x := by
    intro x
    obtain ⟨s, hs, hi⟩ := hg x
    exact ⟨s, hs, Integrable.bdd_mul hi hkm.aestronglyMeasurable (ae_of_all _ fun x => hA (x 2))⟩
  refine ⟨integrableOn_cell_height_mul hl hφ hc, ?_⟩
  rw [integral_cell_height_mul hL hl hφ hc]
  have : ∫ z, φ z * planeMean L (fun x => k (x 2) * g x) z = ∫ z : ℝ, (0 : ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [h₀] with z hz
    rw [planeMean_height_mul, hz, mul_zero, mul_zero]
  rw [this]; simp

theorem planeMean_add {f g : E3 → ℝ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) :
    ∀ᵐ z, planeMean L (fun x => f x + g x) z = planeMean L f z + planeMean L g z := by
  filter_upwards [(planeMean_locallyIntegrable (L := L) hf).2, (planeMean_locallyIntegrable (L := L) hg).2] with z h1 h2
  unfold planeMean
  rw [integral_add h1 h2, mul_add]

theorem planeMean_neg (f : E3 → ℝ) (z : ℝ) : planeMean L (fun x => -f x) z = -planeMean L f z := by
  unfold planeMean
  rw [integral_neg, mul_neg]

end MagneticThreshold

end
