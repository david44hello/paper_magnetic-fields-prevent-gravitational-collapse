/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAPolar

/-! # Step 7: the field on a circle -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

/-- The velocity on the circle. -/
def polDeriv (s θ : ℝ) : E2 := !₂[-(s * Real.sin θ), s * Real.cos θ]

theorem hasDerivAt_pol (x : E2) (s θ : ℝ) : HasDerivAt (fun t => x + pol s t) (polDeriv s θ) θ := by
  refine HasDerivAt.const_add x ?_
  have h : HasDerivAt (fun t : ℝ => (![s * Real.cos t, s * Real.sin t] : Fin 2 → ℝ)) ![-(s * Real.sin θ), s * Real.cos θ] θ := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using (Real.hasDerivAt_cos θ).const_mul s
    · simpa using (Real.hasDerivAt_sin θ).const_mul s
  exact (PiLp.hasFDerivAt_toLp 2 _).comp_hasDerivAt θ h

theorem norm_polDeriv {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : ‖polDeriv s θ‖ = s := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [polDeriv, Real.norm_eq_abs, sq_abs]
  have : (-(s * Real.sin θ)) ^ 2 + (s * Real.cos θ) ^ 2 = s ^ 2 := by
    rw [neg_sq, mul_pow, mul_pow, ← mul_add, Real.sin_sq_add_cos_sq, mul_one]
  exact (congrArg Real.sqrt this).trans (Real.sqrt_sq hs)

theorem sphere_pol {x w : E2} {s : ℝ} (hw : w ∈ Metric.sphere x s) : ∃ θ ∈ Icc (-Real.pi) Real.pi, w = x + pol s θ := by
  set z : ℂ := ⟨(w - x) 0, (w - x) 1⟩ with hz
  have hn : ‖z‖ = s := by
    have h1 : ‖w - x‖ = s := by rw [← dist_eq_norm]; exact hw
    rw [← h1, EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
    simp only [hz, Real.norm_eq_abs, sq_abs]
    ring_nf
  refine ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, ?_⟩
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  rw [hn] at h1 h2
  have e0 : w 0 = x 0 + s * Real.cos z.arg := by rw [h1]; simp [hz]
  have e1 : w 1 = x 1 + s * Real.sin z.arg := by rw [h2]; simp [hz]
  ext i
  fin_cases i
  · simpa [pol] using e0
  · simpa [pol] using e1

/-- A Lipschitz function on an interval that begins and ends with the same value and that takes two values with the difference `D` has
`∫ f'² ≥ 2 D² / π` on an interval of the length `2 π`. -/
theorem periodic_bound {f : ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) (hper : f (-Real.pi) = f Real.pi) {a b : ℝ}
    (ha : a ∈ Icc (-Real.pi) Real.pi) (hb : b ∈ Icc (-Real.pi) Real.pi) (hab : a ≤ b) :
    2 * (f a - f b) ^ 2 / Real.pi ≤ ∫ t in (-Real.pi)..Real.pi, deriv f t ^ 2 := by
  have hpi := Real.pi_pos
  have hbd : ∀ t, |deriv f t| ≤ C := fun t => by
    rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz hf
  have hi1 : ∀ u v : ℝ, IntervalIntegrable (fun t => |deriv f t|) volume u v := fun u v => by
    refine (intervalIntegrable_const (c := (C : ℝ))).mono_fun (measurable_deriv f).abs.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    simpa using hbd t
  have hi2 : ∀ u v : ℝ, IntervalIntegrable (fun t => deriv f t ^ 2) volume u v := fun u v => by
    refine (intervalIntegrable_const (c := (C : ℝ) ^ 2)).mono_fun ((measurable_deriv f).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    show ‖deriv f t ^ 2‖ ≤ ‖(C : ℝ) ^ 2‖
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbd t) 2
  have hftc : ∀ u v : ℝ, u ≤ v → |f v - f u| ≤ ∫ t in u..v, |deriv f t| := by
    intro u v huv
    have hac : AbsolutelyContinuousOnInterval f u v := hf.lipschitzOnWith.absolutelyContinuousOnInterval
    rw [← hac.integral_deriv_eq_sub]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  set D := |f a - f b| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have h1 : 2 * D ≤ ∫ t in (-Real.pi)..Real.pi, |deriv f t| := by
    have e1 := hftc _ _ ha.1
    have e2 := hftc _ _ hab
    have e3 := hftc _ _ hb.2
    have e4 : (∫ t in (-Real.pi)..Real.pi, |deriv f t|) =
        (∫ t in (-Real.pi)..a, |deriv f t|) + (∫ t in a..b, |deriv f t|) + ∫ t in b..Real.pi, |deriv f t| := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hi1 _ _) (hi1 _ _),
        intervalIntegral.integral_add_adjacent_intervals (hi1 _ _) (hi1 _ _)]
    have e5 : D ≤ |f a - f (-Real.pi)| + |f Real.pi - f b| := by
      rw [hD, hper]
      have : f a - f b = (f a - f Real.pi) + (f Real.pi - f b) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm (f b), ← hD] at e2
    linarith
  rcases hD0.eq_or_lt with h0 | h0
  · have : (f a - f b) ^ 2 = 0 := by rw [← sq_abs, ← hD, ← h0]; ring
    rw [this]
    simp only [mul_zero, zero_div]
    exact intervalIntegral.integral_nonneg (by linarith) fun t _ => sq_nonneg _
  set c := D / Real.pi with hc
  have hc0 : 0 < c := by positivity
  have h2 : ∫ t in (-Real.pi)..Real.pi, |deriv f t| ≤ ∫ t in (-Real.pi)..Real.pi, (c / 2 + 1 / (2 * c) * deriv f t ^ 2) := by
    refine intervalIntegral.integral_mono_on (by linarith) (hi1 _ _) (intervalIntegrable_const.add ((hi2 _ _).const_mul _)) fun t _ => ?_
    have h3 : c / 2 + 1 / (2 * c) * deriv f t ^ 2 - |deriv f t| = (|deriv f t| - c) ^ 2 / (2 * c) := by
      rw [← sq_abs (deriv f t)]; field_simp; ring
    have h4 : 0 ≤ (|deriv f t| - c) ^ 2 / (2 * c) := by positivity
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const ((hi2 _ _).const_mul _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul] at h2
  set J := ∫ t in (-Real.pi)..Real.pi, deriv f t ^ 2 with hJ
  have h5 : 2 * D ≤ D + Real.pi / (2 * D) * J := by
    have e1 : (Real.pi - -Real.pi) • (c / 2) = D := by rw [hc, smul_eq_mul]; field_simp; ring
    have e2 : 1 / (2 * c) = Real.pi / (2 * D) := by rw [hc]; field_simp
    rw [e1, e2] at h2
    linarith
  have h6 : D ≤ Real.pi / (2 * D) * J := by linarith
  have h7 : (f a - f b) ^ 2 = D ^ 2 := (sq_abs _).symm
  rw [h7, div_le_iff₀ hpi]
  have h8 : Real.pi / (2 * D) * J * (2 * D) = J * Real.pi := by field_simp
  nlinarith

theorem circle_bound {ψ : E2 → ℝ} {K : ℝ≥0} (hψ : LipschitzWith K ψ) {b : E2 → ℝ} (_hb : ∀ y, 0 ≤ b y)
    (hd : ∀ᵐ y, ∀ v : E2, |fderiv ℝ ψ y v| ≤ b y * ‖v‖) (x : E2) :
    ∀ᵐ s ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w₁ ∈ Metric.sphere x s, ∀ w₂ ∈ Metric.sphere x s,
      ENNReal.ofReal (2 * (ψ w₁ - ψ w₂) ^ 2 / (Real.pi * s)) ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (b (x + pol s θ) ^ 2 * s) := by
  have hpi := Real.pi_pos
  filter_upwards [ae_pol x (hd.and hψ.ae_differentiableAt), ae_restrict_mem measurableSet_Ioi] with s hs hs0 w₁ hw₁ w₂ hw₂
  have hs0 : 0 < s := hs0
  set f : ℝ → ℝ := fun t => ψ (x + pol s t) with hf
  have hlip : LipschitzWith (K * s.toNNReal) f := by
    refine hψ.comp ?_
    refine lipschitzWith_of_nnnorm_deriv_le (fun t => (hasDerivAt_pol x s t).differentiableAt) fun t => ?_
    rw [(hasDerivAt_pol x s t).deriv, ← NNReal.coe_le_coe, coe_nnnorm, norm_polDeriv hs0.le, Real.coe_toNNReal _ hs0.le]
  have hper : f (-Real.pi) = f Real.pi := by simp [hf, pol]
  have hder : ∀ᵐ t ∂(volume.restrict (Ioo (-Real.pi) Real.pi)), deriv f t ^ 2 / s ≤ b (x + pol s t) ^ 2 * s := by
    filter_upwards [hs] with t ht
    have h1 : HasDerivAt f (fderiv ℝ ψ (x + pol s t) (polDeriv s t)) t := ht.2.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pol x s t)
    have h2 := ht.1 (polDeriv s t)
    rw [norm_polDeriv hs0.le, ← h1.deriv] at h2
    rw [div_le_iff₀ hs0, ← sq_abs (deriv f t)]
    calc |deriv f t| ^ 2 ≤ (b (x + pol s t) * s) ^ 2 := by gcongr
      _ = _ := by ring
  obtain ⟨θ₁, hθ₁, rfl⟩ := sphere_pol hw₁
  obtain ⟨θ₂, hθ₂, rfl⟩ := sphere_pol hw₂
  have hmain : 2 * (f θ₁ - f θ₂) ^ 2 / Real.pi ≤ ∫ t in (-Real.pi)..Real.pi, deriv f t ^ 2 := by
    rcases le_total θ₁ θ₂ with h | h
    · exact periodic_bound hlip hper hθ₁ hθ₂ h
    · have := periodic_bound hlip hper hθ₂ hθ₁ h
      rwa [show (f θ₂ - f θ₁) ^ 2 = (f θ₁ - f θ₂) ^ 2 by ring] at this
  have hint : IntegrableOn (fun t => deriv f t ^ 2 / s) (Ioo (-Real.pi) Real.pi) := by
    refine Integrable.div_const ?_ s
    refine Measure.integrableOn_of_bounded (M := (((K * s.toNNReal : ℝ≥0) : ℝ)) ^ 2) (by simp)
      ((measurable_deriv f).pow_const 2).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hlip) 2
  calc ENNReal.ofReal (2 * (ψ (x + pol s θ₁) - ψ (x + pol s θ₂)) ^ 2 / (Real.pi * s))
      ≤ ENNReal.ofReal (∫ t in Ioo (-Real.pi) Real.pi, deriv f t ^ 2 / s) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_div, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), ← div_div]
        gcongr
    _ = ∫⁻ t in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (deriv f t ^ 2 / s) :=
        ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun t => by positivity)
    _ ≤ _ := lintegral_mono_ae (hder.mono fun t ht => ENNReal.ofReal_le_ofReal ht)

end FilA

end MagneticThreshold

end
