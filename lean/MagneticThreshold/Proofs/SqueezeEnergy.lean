/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DiscField
public import MagneticThreshold.Proofs.SqueezeMap

/-! # The energy of the squeezed field -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem squeeze_vert_eq {δ a ε : ℝ} (ha : 0 < a) {χ : ℝ → ℝ} (x : E3) :
    squeezeRatio δ a ε χ x + squeezeA δ a ε χ x * (x 0 ^ 2 + x 1 ^ 2) / 2 =
      (1 - χ (‖x‖ ^ 2)) * (δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3)) + χ (‖x‖ ^ 2) +
        (x 0 ^ 2 + x 1 ^ 2) * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)) := by
  rw [squeezeRatio_eq, squeezeA, ← innerRatio_vertical (δ := δ) (ε := ε) ha x]; ring

/-- Outside the ball of radius `3 δ` the field is uniform. -/
theorem squeezeField_far {B₀ δ a ε : ℝ} (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ)
    {x : E3} (h : 3 * δ < ‖x‖) : squeezeField B₀ δ a ε χ x = B₀ • ez := by
  have h1 : (3 * δ) ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  have h2 : χ (‖x‖ ^ 2) = 1 := hχ.one _ h1.le
  have h3 : deriv χ (‖x‖ ^ 2) = 0 := by
    have : χ =ᶠ[𝓝 (‖x‖ ^ 2)] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with u hu using hχ.one u (le_of_lt hu)
    rw [this.deriv_eq]; simp
  obtain ⟨b0, b1, b2⟩ := squeezeField_apply (B₀ := B₀) ha hε hχ x
  rw [squeeze_vert_eq ha x, h2, h3] at b2
  rw [squeezeC, h2, h3] at b0 b1
  refine e3_ext ?_ ?_ ?_
  · rw [b0]; simp [ez]
  · rw [b1]; simp [ez]
  · rw [b2]; simp [ez]

/-- The bound in the shell. -/
theorem squeezeField_shell {B₀ δ a ε D : ℝ} (hB₀ : 0 < B₀) (hδ : 0 < δ) (ha : 0 < a) (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ)
    {x : E3} (h1 : 2 * δ ≤ ‖x‖) (h2 : ‖x‖ ≤ 3 * δ) (hD : ‖deriv χ (‖x‖ ^ 2)‖ ≤ D) :
    ‖squeezeField B₀ δ a ε χ x - B₀ • ez‖ ≤ B₀ * (2 * ((3 * δ) / 2 * (1 / (8 * δ) + 6 * δ * D)) + (1 + 9 * δ ^ 2 * D)) := by
  obtain ⟨b0, b1, b2⟩ := squeezeField_apply (B₀ := B₀) ha hε hχ x
  rw [squeeze_vert_eq ha x] at b2
  have hr := discR_pos (ε := ε) ha x
  have hh := discHeight_pos' (ε := ε) ha x
  have hR : 2 * δ ≤ √(discSq a ε x) := by
    apply Real.le_sqrt_of_sq_le
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans (normSq_le_discSq ha x)
  have hhR := discHeight_le_discR (ε := ε) ha x
  obtain ⟨c1, c2⟩ := switch_mem hδ hχ (‖x‖ ^ 2)
  have hx0 : 0 < ‖x‖ := by linarith
  have hq0 := innerRatio_pos (ε := ε) hδ ha x
  have hq1 : innerRatio δ a ε x ≤ 1 := by
    refine (innerRatio_le (δ := δ) (ε := ε) ha x hx0).trans ?_
    rw [div_le_one (by positivity)]; nlinarith
  have hs : |discSlope ε x| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by have := discSlope_sq_le hε x; nlinarith)
  rw [Real.norm_eq_abs] at hD
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD
  have hc : ∀ i, |x i| ≤ 3 * δ := fun i => (abs_coord_le i x).trans h2
  have hE : |deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)| ≤ D := by
    rw [abs_mul]
    have : |1 - innerRatio δ a ε x| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc _ ≤ D * 1 := mul_le_mul hD this (abs_nonneg _) hD0
      _ = D := mul_one D
  have hR3 : (2 * δ) ^ 3 ≤ √(discSq a ε x) ^ 3 := pow_le_pow_left₀ (by positivity) hR 3
  have hC : |squeezeC δ a ε χ x| ≤ 1 / (8 * δ) + 6 * δ * D := by
    unfold squeezeC
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - χ (‖x‖ ^ 2)), abs_of_nonneg (sq_nonneg δ),
        abs_of_pos (pow_pos hr 3)]
      have e1 : δ ^ 2 * |discSlope ε x| / √(discSq a ε x) ^ 3 ≤ δ ^ 2 * 1 / (2 * δ) ^ 3 := by gcongr
      calc _ ≤ 1 * (δ ^ 2 * 1 / (2 * δ) ^ 3) := mul_le_mul (by linarith) e1 (by positivity) zero_le_one
        _ = _ := by field_simp; ring
    · have e : 2 * x 2 * deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x) = 2 * x 2 * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x)) := by ring
      rw [e, abs_mul, abs_mul, abs_two]
      calc _ ≤ 2 * (3 * δ) * D := mul_le_mul (by linarith [hc 2]) hE (abs_nonneg _) (by positivity)
        _ = _ := by ring
  have hhor : ∀ i, |B₀ * (-(x i / 2) * squeezeC δ a ε χ x)| ≤ B₀ * ((3 * δ) / 2 * (1 / (8 * δ) + 6 * δ * D)) := by
    intro i
    rw [abs_mul, abs_of_pos hB₀, abs_mul, abs_neg, abs_div, abs_two]
    apply mul_le_mul_of_nonneg_left _ hB₀.le
    exact mul_le_mul (by linarith [hc i]) hC (abs_nonneg _) (by positivity)
  have hver : |B₀ * ((1 - χ (‖x‖ ^ 2)) * (δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3)) + χ (‖x‖ ^ 2) +
        (x 0 ^ 2 + x 1 ^ 2) * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x))) - B₀| ≤ B₀ * (1 + 9 * δ ^ 2 * D) := by
    set c := δ ^ 2 * discHeight a ε x / (2 * √(discSq a ε x) ^ 3) with hcdef
    have g0 : 0 ≤ c := by positivity
    have g1 : c ≤ 1 := by
      rw [hcdef, div_le_one (by positivity)]
      have e1 : δ ^ 2 * discHeight a ε x ≤ √(discSq a ε x) ^ 2 * √(discSq a ε x) := by
        apply mul_le_mul _ hhR hh.le (by positivity)
        exact pow_le_pow_left₀ hδ.le (by linarith) 2
      have e2 := pow_pos hr 3
      nlinarith
    have e : B₀ * ((1 - χ (‖x‖ ^ 2)) * c + χ (‖x‖ ^ 2) + (x 0 ^ 2 + x 1 ^ 2) * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x))) - B₀ =
        B₀ * ((1 - χ (‖x‖ ^ 2)) * (c - 1) + (x 0 ^ 2 + x 1 ^ 2) * (deriv χ (‖x‖ ^ 2) * (1 - innerRatio δ a ε x))) := by ring
    rw [e, abs_mul, abs_of_pos hB₀]
    apply mul_le_mul_of_nonneg_left _ hB₀.le
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc _ ≤ (1 : ℝ) * 1 := mul_le_mul (by rw [abs_of_nonneg] <;> linarith) (by rw [abs_le]; constructor <;> linarith) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [abs_mul]
      apply mul_le_mul _ hE (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg (by positivity)]
      have := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [e3_norm_sq] at this
      nlinarith [sq_nonneg (x 2)]
  refine (norm_le_sum_abs _).trans ?_
  have hez : (ez : E3) 0 = 0 ∧ (ez : E3) 1 = 0 ∧ (ez : E3) 2 = 1 := by simp [ez]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hez.1, hez.2.1, hez.2.2, mul_zero, sub_zero, mul_one, b0, b1, b2]
  have := hhor 0
  have := hhor 1
  linarith

/-- The energy of the change of the field is at most that of the thin disk plus a constant that does not depend on `a` and `ε`. -/
theorem squeezeField_energy {B₀ δ : ℝ} (hB₀ : 0 < B₀) (hδ : 0 < δ) {χ : ℝ → ℝ} (hχ : IsSwitch δ χ) :
    ∃ C : ℝ, ∀ a ε : ℝ, 0 < a → 0 < ε →
      magEnergy (fun x => squeezeField B₀ δ a ε χ x - B₀ • ez) ≤ (δ ^ 2 * B₀ / 2) ^ 2 / (4 * a) + C := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 ((3 * δ) ^ 2)) (hχ.smooth.continuous_deriv (by simp)).continuousOn
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0 ⟨le_rfl, by positivity⟩)
  set K := B₀ * (2 * ((3 * δ) / 2 * (1 / (8 * δ) + 6 * δ * D)) + (1 + 9 * δ ^ 2 * D)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨1 / (8 * Real.pi) * ((K ^ 2 + B₀ ^ 2) * volume.real (Metric.closedBall (0 : E3) (3 * δ))), fun a ε ha hε => ?_⟩
  set P := δ ^ 2 * B₀ / 2 with hP
  have hpt : ∀ x, ‖squeezeField B₀ δ a ε χ x - B₀ • ez‖ ^ 2 ≤
      P ^ 2 * ((discSq a ε x) ^ 2)⁻¹ + (Metric.closedBall (0 : E3) (3 * δ)).indicator (fun _ => K ^ 2 + B₀ ^ 2) x := by
    intro x
    have hd0 : 0 ≤ P ^ 2 * ((discSq a ε x) ^ 2)⁻¹ := by positivity
    have hez : (ez : E3) 0 = 0 ∧ (ez : E3) 1 = 0 ∧ (ez : E3) 2 = 1 := by simp [ez]
    rcases lt_or_ge ‖x‖ (2 * δ) with h1 | h1
    · have hmem : x ∈ Metric.closedBall (0 : E3) (3 * δ) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      rw [indicator_of_mem hmem, (squeezeField_inner hδ ha hε hχ h1).1]
      have h2 := (discField_norm_le ha hε x).1
      have h3 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [inv_pow] at h3
      have h4 : 0 ≤ discField a ε x 2 := by
        rw [(discField_apply a ε x).2.2]
        have := discR_pos (ε := ε) ha x
        have := discHeight_pos' (ε := ε) ha x
        positivity
      have h5 : ‖(δ ^ 2 * B₀ / 2) • discField a ε x - B₀ • ez‖ ^ 2 = P ^ 2 * ‖discField a ε x‖ ^ 2 - 2 * (P * B₀) * discField a ε x 2 + B₀ ^ 2 := by
        rw [e3_norm_sq, e3_norm_sq]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hez.1, hez.2.1, hez.2.2, ← hP]
        ring
      rw [h5]
      have hP0 : 0 ≤ P := by positivity
      have h6 : 0 ≤ 2 * (P * B₀) * discField a ε x 2 := by positivity
      have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg P)
      nlinarith [sq_nonneg K]
    · rcases le_or_gt ‖x‖ (3 * δ) with h2 | h2
      · have hmem : x ∈ Metric.closedBall (0 : E3) (3 * δ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact h2
        rw [indicator_of_mem hmem]
        have := squeezeField_shell hB₀ hδ ha hε hχ h1 h2 (hD _ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) h2 2⟩)
        have h3 := pow_le_pow_left₀ (norm_nonneg _) this 2
        nlinarith [sq_nonneg B₀]
      · have hnm : x ∉ Metric.closedBall (0 : E3) (3 * δ) := by
          rw [Metric.mem_closedBall, dist_zero_right]; exact not_le.2 h2
        rw [indicator_of_notMem hnm, add_zero]
        rw [squeezeField_far hδ ha hε hχ h2, sub_self, norm_zero]
        simpa using hd0
  obtain ⟨g1, g2⟩ := integral_discSq_le ha hε
  have hvb : volume (Metric.closedBall (0 : E3) (3 * δ)) ≠ ⊤ := measure_closedBall_lt_top.ne
  have hib : Integrable ((Metric.closedBall (0 : E3) (3 * δ)).indicator (fun _ => K ^ 2 + B₀ ^ 2)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 (integrableOn_const hvb)
  have h8 := integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _) ((g1.const_mul (P ^ 2)).add hib) (Eventually.of_forall hpt)
  have h9 : ∫ x, (P ^ 2 * ((discSq a ε x) ^ 2)⁻¹ + (Metric.closedBall (0 : E3) (3 * δ)).indicator (fun _ => K ^ 2 + B₀ ^ 2) x) =
      P ^ 2 * (∫ x, ((discSq a ε x) ^ 2)⁻¹) + (K ^ 2 + B₀ ^ 2) * volume.real (Metric.closedBall (0 : E3) (3 * δ)) := by
    rw [integral_add (g1.const_mul _) hib, integral_const_mul, integral_indicator Metric.isClosed_closedBall.measurableSet]
    simp [mul_comm]
  have h10 : ∫ x, ‖squeezeField B₀ δ a ε χ x - B₀ • ez‖ ^ 2 ≤
      P ^ 2 * (2 * Real.pi / a) + (K ^ 2 + B₀ ^ 2) * volume.real (Metric.closedBall (0 : E3) (3 * δ)) := by
    refine h8.trans (le_of_eq_of_le h9 ?_)
    have := mul_le_mul_of_nonneg_left g2 (sq_nonneg P)
    linarith
  unfold magEnergy
  refine (mul_le_mul_of_nonneg_left h10 (by positivity)).trans (le_of_eq ?_)
  have := Real.pi_pos.ne'
  field_simp
  ring


end MagneticThreshold

end
