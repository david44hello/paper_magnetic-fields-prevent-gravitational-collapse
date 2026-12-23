/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DiskPot

/-! # The field in the plane of the disk -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-! ## The potential in the plane -/

private lemma mac_polar (f : E2 → ℝ) :
    ∫ w, f w = ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, p.1 * f !₂[p.1 * Real.cos p.2, p.1 * Real.sin p.2] := by
  have e1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  have e2 := (volume_preserving_finTwoArrow ℝ).symm
  have e := e1.comp e2
  have hemb : MeasurableEmbedding ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.symm ∘ (MeasurableEquiv.finTwoArrow (α := ℝ)).symm) :=
    (MeasurableEquiv.measurableEmbedding _).comp (MeasurableEquiv.measurableEmbedding _)
  rw [← e.integral_comp hemb, ← integral_comp_polarCoord_symm]
  rfl

private lemma mac_sqrt_unit : ∫ s : ℝ, √(1 - s ^ 2) = Real.pi / 2 := by
  rw [← integral_sqrt_one_sub_sq, intervalIntegral.integral_of_le (by norm_num)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
  refine Real.sqrt_eq_zero_of_nonpos ?_
  by_contra h
  have h1 : s ^ 2 < 1 := by linarith
  obtain ⟨h2, h3⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one s).1 h1)
  exact hs ⟨h2, h3.le⟩

private lemma mac_sqrt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (b : ℝ) : ∫ r : ℝ, √((c - (r + b) ^ 2) / a ^ 2) = Real.pi * c / (2 * a) := by
  rw [integral_add_right_eq_self (fun r : ℝ => √((c - r ^ 2) / a ^ 2)) b]
  have hs : 0 < √c := Real.sqrt_pos.2 hc
  have h1 := Measure.integral_comp_mul_left (fun r : ℝ => √((c - r ^ 2) / a ^ 2)) (√c)
  have h2 : ∀ s : ℝ, √((c - (√c * s) ^ 2) / a ^ 2) = √c / a * √(1 - s ^ 2) := by
    intro s
    have h3 : (c - (√c * s) ^ 2) / a ^ 2 = (√c / a) ^ 2 * (1 - s ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt hc.le]
      ring
    rw [h3, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  simp only [h2] at h1
  rw [integral_const_mul, mac_sqrt_unit, abs_of_pos (inv_pos.2 hs), smul_eq_mul, inv_mul_eq_div, eq_div_iff hs.ne'] at h1
  rw [← h1]
  have h4 := Real.mul_self_sqrt hc.le
  field_simp
  nlinarith

private lemma mac_angle (k x y : ℝ) : ∫ θ in (-Real.pi)..Real.pi, (k + (x * Real.cos θ + y * Real.sin θ) ^ 2) = 2 * Real.pi * k + Real.pi * (x ^ 2 + y ^ 2) := by
  have h : ∀ θ ∈ uIcc (-Real.pi) Real.pi, HasDerivAt (fun θ : ℝ => k * θ + x ^ 2 * ((θ + Real.sin θ * Real.cos θ) / 2) + y ^ 2 * ((θ - Real.sin θ * Real.cos θ) / 2) + x * y * Real.sin θ ^ 2)
      (k + (x * Real.cos θ + y * Real.sin θ) ^ 2) θ := by
    intro θ _
    have h1 := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
    have h2 := (((((hasDerivAt_id θ).const_mul k).add ((((hasDerivAt_id θ).add h1).div_const 2).const_mul (x ^ 2))).add
      ((((hasDerivAt_id θ).sub h1).div_const 2).const_mul (y ^ 2)))).add (((Real.hasDerivAt_sin θ).pow 2).const_mul (x * y))
    convert! h2 using 1
    have h3 := Real.sin_sq_add_cos_sq θ
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination ((x ^ 2) / 2 + y ^ 2 / 2) * h3
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

private lemma mac_line {M a : ℝ} (ha : 0 < a) {ξ : E2} (hξ : ‖ξ‖ < a) (θ : ℝ) :
    ∫ r : ℝ, diskSurface M a (ξ + !₂[r * Real.cos θ, r * Real.sin θ]) =
      3 * M / (4 * a ^ 3) * ((a ^ 2 - ‖ξ‖ ^ 2) + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2) := by
  have hsq : ‖ξ‖ ^ 2 < a ^ 2 := pow_lt_pow_left₀ hξ (norm_nonneg _) two_ne_zero
  have hc : 0 < (a ^ 2 - ‖ξ‖ ^ 2) + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2 := by nlinarith [sq_nonneg (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ)]
  have h1 : ∀ r : ℝ, diskSurface M a (ξ + !₂[r * Real.cos θ, r * Real.sin θ]) =
      3 * M / (2 * Real.pi * a ^ 2) * √(((a ^ 2 - ‖ξ‖ ^ 2) + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2 - (r + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ)) ^ 2) / a ^ 2) := by
    intro r
    rw [diskSurface]
    congr 2
    have h2 : ‖ξ + !₂[r * Real.cos θ, r * Real.sin θ]‖ ^ 2 = (ξ 0 + r * Real.cos θ) ^ 2 + (ξ 1 + r * Real.sin θ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rfl
    have h3 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    rw [h2, h3]
    field_simp
    linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq θ
  simp only [h1]
  rw [integral_const_mul, mac_sqrt ha hc]
  have := Real.pi_pos
  field_simp
  ring

private lemma mac_norm (r θ : ℝ) : ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2)‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h1 : ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2) 0‖ ^ 2 + ‖(!₂[r * Real.cos θ, r * Real.sin θ] : E2) 1‖ ^ 2 = r ^ 2 := by
    simp only [Real.norm_eq_abs, sq_abs]
    change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2
    linear_combination (r ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [h1, Real.sqrt_sq_eq_abs]

private lemma mac_far {M a : ℝ} (ha : 0 < a) (ξ : E2) {r : ℝ} (θ : ℝ) (hr : a + ‖ξ‖ ≤ |r|) :
    diskSurface M a (ξ + !₂[r * Real.cos θ, r * Real.sin θ]) = 0 := by
  refine diskSurface_eq_zero ha ?_
  have h4 := norm_sub_le (ξ + !₂[r * Real.cos θ, r * Real.sin θ]) ξ
  rw [add_sub_cancel_left, mac_norm] at h4
  linarith

private lemma mac_line_integrable {M a : ℝ} (ha : 0 < a) (ξ : E2) (θ : ℝ) :
    Integrable fun r : ℝ => diskSurface M a (ξ + !₂[r * Real.cos θ, r * Real.sin θ]) := by
  refine Continuous.integrable_of_hasCompactSupport ((diskSurface_continuous M a).comp (by fun_prop)) ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -(a + ‖ξ‖)) (b := a + ‖ξ‖)) fun r hr => mac_far ha ξ θ ?_
  by_contra h
  exact hr (abs_le.1 (not_le.1 h).le)

private lemma mac_half {M a : ℝ} (ha : 0 < a) (ξ : E2) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    ∫ w : E2, diskSurface M a (ξ + σ • w) * ‖w‖⁻¹ = ∫ θ in Ioo (-Real.pi) Real.pi, ∫ r in Ioi (0 : ℝ), diskSurface M a (ξ + !₂[σ * r * Real.cos θ, σ * r * Real.sin θ]) ∧
      IntegrableOn (fun θ : ℝ => ∫ r in Ioi (0 : ℝ), diskSurface M a (ξ + !₂[σ * r * Real.cos θ, σ * r * Real.sin θ])) (Ioo (-Real.pi) Real.pi) := by
  have hcont : Continuous fun p : ℝ × ℝ => diskSurface M a (ξ + !₂[σ * p.1 * Real.cos p.2, σ * p.1 * Real.sin p.2]) :=
    (diskSurface_continuous M a).comp (by fun_prop)
  have habs : |σ| = 1 := by rw [← Real.sqrt_sq_eq_abs, hσ, Real.sqrt_one]
  have hint : IntegrableOn (fun p : ℝ × ℝ => diskSurface M a (ξ + !₂[σ * p.1 * Real.cos p.2, σ * p.1 * Real.sin p.2])) (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have h1 : IntegrableOn (fun p : ℝ × ℝ => diskSurface M a (ξ + !₂[σ * p.1 * Real.cos p.2, σ * p.1 * Real.sin p.2])) (Icc (0 : ℝ) (a + ‖ξ‖) ×ˢ Icc (-Real.pi) Real.pi) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine IntegrableOn.of_forall_sdiff_eq_zero h1 (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨⟨hr, hθ⟩, hn⟩
    have hr0 : 0 < r := hr
    have h2 : a + ‖ξ‖ < r := by
      by_contra h
      exact hn ⟨⟨hr0.le, not_lt.1 h⟩, ⟨hθ.1.le, hθ.2.le⟩⟩
    exact mac_far ha ξ θ (by rw [abs_mul, habs, one_mul, abs_of_pos hr0]; exact h2.le)
  have h5 : ∫ w : E2, diskSurface M a (ξ + σ • w) * ‖w‖⁻¹ =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, diskSurface M a (ξ + !₂[σ * p.1 * Real.cos p.2, σ * p.1 * Real.sin p.2]) := by
    rw [mac_polar]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨r, θ⟩ ⟨hr, -⟩
    have hr0 : 0 < r := hr
    have h6 : σ • (!₂[r * Real.cos θ, r * Real.sin θ] : E2) = !₂[σ * r * Real.cos θ, σ * r * Real.sin θ] := by
      ext i
      fin_cases i <;> simp [mul_assoc]
    simp only [mac_norm, h6, abs_of_pos hr0]
    field_simp
  rw [h5, Measure.volume_eq_prod, ← Measure.prod_restrict]
  unfold IntegrableOn at hint
  rw [← Measure.prod_restrict] at hint
  exact ⟨integral_prod_symm _ hint, hint.integral_prod_right⟩

/-- In the plane of the disk the potential is a quadratic polynomial. -/
theorem diskPhi_plane {M a : ℝ} (ha : 0 < a) {ξ : E2} (hξ : ‖ξ‖ < a) :
    diskPhi M a (overPoint ξ 0) = 3 * M * Real.pi / (8 * a ^ 3) * (2 * a ^ 2 - ‖ξ‖ ^ 2) := by
  have h0 : diskPhi M a (overPoint ξ 0) = ∫ w : E2, diskSurface M a (ξ + w) * ‖w‖⁻¹ := by
    unfold diskPhi
    rw [← integral_add_left_eq_self _ ξ]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [disk_norm]
    rw [sub_add_cancel_left, norm_neg, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]
  have h1 : ∫ w : E2, diskSurface M a (ξ + w) * ‖w‖⁻¹ = ∫ w : E2, diskSurface M a (ξ + (1 : ℝ) • w) * ‖w‖⁻¹ := by simp only [one_smul]
  have h2 : ∫ w : E2, diskSurface M a (ξ + w) * ‖w‖⁻¹ = ∫ w : E2, diskSurface M a (ξ + (-1 : ℝ) • w) * ‖w‖⁻¹ := by
    rw [← integral_neg_eq_self]
    simp only [neg_smul, one_smul, norm_neg]
  obtain ⟨e1, i1⟩ := mac_half (M := M) ha ξ 1 (by norm_num)
  obtain ⟨e2, i2⟩ := mac_half (M := M) ha ξ (-1) (by norm_num)
  have hline := mac_line_integrable (M := M) ha ξ
  have h3 : ∀ θ : ℝ, (∫ r in Ioi (0 : ℝ), diskSurface M a (ξ + !₂[1 * r * Real.cos θ, 1 * r * Real.sin θ])) +
      (∫ r in Ioi (0 : ℝ), diskSurface M a (ξ + !₂[-1 * r * Real.cos θ, -1 * r * Real.sin θ])) =
      3 * M / (4 * a ^ 3) * ((a ^ 2 - ‖ξ‖ ^ 2) + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2) := by
    intro θ
    rw [← mac_line ha hξ θ, ← intervalIntegral.integral_Iic_add_Ioi (b := 0) (hline θ).integrableOn (hline θ).integrableOn, add_comm]
    congr 1
    · have h4 := integral_comp_neg_Ioi (0 : ℝ) fun r : ℝ => diskSurface M a (ξ + !₂[r * Real.cos θ, r * Real.sin θ])
      rw [neg_zero] at h4
      rw [← h4]
      simp only [neg_mul, one_mul]
    · simp only [one_mul]
  have h5 : 2 * diskPhi M a (overPoint ξ 0) = ∫ θ in Ioo (-Real.pi) Real.pi, 3 * M / (4 * a ^ 3) * ((a ^ 2 - ‖ξ‖ ^ 2) + (ξ 0 * Real.cos θ + ξ 1 * Real.sin θ) ^ 2) := by
    rw [two_mul]
    nth_rewrite 1 [h0, h1, e1]
    rw [h0, h2, e2, ← integral_add i1 i2]
    simp only [h3]
  have h6 : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), mac_angle, ← h6] at h5
  have h7 : diskPhi M a (overPoint ξ 0) = 3 * M / (4 * a ^ 3) * (2 * Real.pi * (a ^ 2 - ‖ξ‖ ^ 2) + Real.pi * ‖ξ‖ ^ 2) / 2 := by linarith
  rw [h7]
  field_simp
  ring

/-! ## The horizontal field up to the plane -/

private lemma mac_sqrt_sub {δ A B : ℝ} (hδ : 0 < δ) (h : δ ≤ A) : |√A - √B| ≤ |A - B| / √δ := by
  have hA : 0 < A := hδ.trans_le h
  have h1 : √δ ≤ √A + √B := (Real.sqrt_le_sqrt h).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h2 : (√A - √B) * (√A + √B) = A - max B 0 := by
    have h3 : √B * √B = max B 0 := by
      rcases le_total 0 B with hB | hB
      · rw [Real.mul_self_sqrt hB, max_eq_left hB]
      · rw [Real.sqrt_eq_zero_of_nonpos hB, max_eq_right hB, mul_zero]
    have h4 := Real.mul_self_sqrt hA.le
    linear_combination h4 - h3
  have h5 : |A - max B 0| ≤ |A - B| := by
    rcases le_total 0 B with hB | hB
    · rw [max_eq_left hB]
    · rw [max_eq_right hB, sub_zero, abs_of_pos hA, abs_of_nonneg (by linarith)]
      linarith
  rw [le_div_iff₀ (Real.sqrt_pos.2 hδ)]
  calc |√A - √B| * √δ ≤ |√A - √B| * (√A + √B) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |(√A - √B) * (√A + √B)| := by rw [abs_mul, abs_of_nonneg (a := √A + √B) (by positivity)]
    _ ≤ |A - B| := by rw [h2]; exact h5

private lemma mac_lip {M a r₁ : ℝ} (hM : 0 < M) (ha : 0 < a) (hr₁ : 0 ≤ r₁) (h1a : r₁ < a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : E2, ‖ξ‖ ≤ r₁ → ∀ w : E2, |diskSurface M a (ξ + w) - diskSurface M a (ξ - w)| ≤ K * ‖w‖ := by
  have hpi := Real.pi_pos
  let C : ℝ := 3 * M / (2 * Real.pi * a ^ 2)
  have hC : 0 < C := by positivity
  have hsq : 0 < a ^ 2 - r₁ ^ 2 := by nlinarith
  let δ : ℝ := (a ^ 2 - r₁ ^ 2) / (2 * a ^ 2)
  have hδ : 0 < δ := by positivity
  let ρ : ℝ := √((a ^ 2 - r₁ ^ 2) / 2)
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = (a ^ 2 - r₁ ^ 2) / 2 := Real.sq_sqrt (by positivity)
  refine ⟨C * (4 * r₁ / a ^ 2 / √δ) + 2 * C / ρ, by positivity, fun ξ hξ w => ?_⟩
  rcases le_total ‖w‖ ρ with hw | hw
  · have h1 : ‖ξ + w‖ ^ 2 = ‖ξ‖ ^ 2 + 2 * ⟪ξ, w⟫ + ‖w‖ ^ 2 := norm_add_sq_real ξ w
    have h2 : ‖ξ - w‖ ^ 2 = ‖ξ‖ ^ 2 - 2 * ⟪ξ, w⟫ + ‖w‖ ^ 2 := norm_sub_sq_real ξ w
    have h3 : ‖ξ‖ ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξ 2
    have h4 : ‖w‖ ^ 2 ≤ (a ^ 2 - r₁ ^ 2) / 2 := by rw [← hρ2]; exact pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h5 : |⟪ξ, w⟫| ≤ r₁ * ‖w‖ := (abs_real_inner_le_norm ξ w).trans (mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
    let A : ℝ := 1 - ‖ξ + w‖ ^ 2 / a ^ 2
    let B : ℝ := 1 - ‖ξ - w‖ ^ 2 / a ^ 2
    have h6 : 2 * δ ≤ A + B := by
      have h7 : A + B - 2 * δ = (2 * ((r₁ ^ 2 - ‖ξ‖ ^ 2) + ((a ^ 2 - r₁ ^ 2) / 2 - ‖w‖ ^ 2))) / a ^ 2 := by
        simp only [A, B, δ, h1, h2]
        field_simp
        ring
      have h8 : 0 ≤ A + B - 2 * δ := by
        rw [h7]
        exact div_nonneg (by linarith) (by positivity)
      linarith
    have h9 : |A - B| ≤ 4 * r₁ / a ^ 2 * ‖w‖ := by
      have h10 : A - B = -(4 * ⟪ξ, w⟫) / a ^ 2 := by
        simp only [A, B, h1, h2]
        field_simp
        ring
      rw [h10, abs_div, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos (show 0 < a ^ 2 by positivity), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      linarith
    have h11 : |√A - √B| ≤ |A - B| / √δ := by
      by_cases hA : δ ≤ A
      · exact mac_sqrt_sub hδ hA
      · rw [abs_sub_comm, abs_sub_comm A B]
        exact mac_sqrt_sub hδ (by linarith [not_le.1 hA])
    have h12 : diskSurface M a (ξ + w) - diskSurface M a (ξ - w) = C * (√A - √B) := by
      simp only [diskSurface, C, A, B]
      ring
    rw [h12, abs_mul, abs_of_pos hC]
    calc C * |√A - √B| ≤ C * (4 * r₁ / a ^ 2 * ‖w‖ / √δ) := by gcongr; exact h11.trans (by gcongr)
      _ = C * (4 * r₁ / a ^ 2 / √δ) * ‖w‖ := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have h1 : |diskSurface M a (ξ + w) - diskSurface M a (ξ - w)| ≤ C + C :=
      (abs_sub _ _).trans (add_le_add (diskSurface_le hM _) (diskSurface_le hM _))
    calc _ ≤ 2 * C := by linarith
      _ = 2 * C / ρ * ρ := by field_simp
      _ ≤ 2 * C / ρ * ‖w‖ := by gcongr
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

private lemma mac_bound_integrable (K R : ℝ) : Integrable ((Metric.ball (0 : E2) R).indicator fun w : E2 => K * ‖w‖⁻¹) := by
  rw [integrable_indicator_iff measurableSet_ball]
  refine (integrableOn_fun_norm_addHaar (volume : Measure E2) (f := fun r : ℝ => K * r⁻¹)).2 ?_
  have h : IntegrableOn (fun _ : ℝ => K) (Ioo 0 R) := (continuousOn_const.integrableOn_compact (isCompact_Icc (a := (0 : ℝ)) (b := R))).mono_set Ioo_subset_Icc_self
  refine h.congr_fun (fun y hy => ?_) measurableSet_Ioo
  have hy0 : y ≠ 0 := hy.1.ne'
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_one_sub_one, pow_one, smul_eq_mul]
  field_simp

/-- The horizontal field, with the points `ξ + w` and `ξ - w` taken together. -/
def macField (M a : ℝ) (i : Fin 2) (p : E2 × ℝ) : ℝ :=
  ∫ w : E2, (diskSurface M a (p.1 + w) - diskSurface M a (p.1 - w)) / 2 * w i * (√(‖w‖ ^ 2 + p.2 ^ 2) ^ 3)⁻¹

private lemma mac_ae_ne : ∀ᵐ w : E2, w ≠ 0 := by
  have h : ({0}ᶜ : Set E2) ∈ ae (volume : Measure E2) := compl_mem_ae_iff.2 (measure_singleton 0)
  filter_upwards [h] with w hw using hw

private lemma macField_continuousAt {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (i : Fin 2) {ξ : E2} (hξ : ‖ξ‖ < a) :
    ContinuousAt (macField M a i) (ξ, 0) := by
  obtain ⟨K, hK, hlip⟩ := mac_lip (r₁ := (‖ξ‖ + a) / 2) hM ha (by positivity) (by linarith)
  have hς := diskSurface_continuous M a
  have hcoord : Continuous fun w : E2 => w i := by fun_prop
  refine continuousAt_of_dominated (bound := (Metric.ball (0 : E2) (2 * a)).indicator fun w : E2 => K / 2 * ‖w‖⁻¹) ?_ ?_ (mac_bound_integrable _ _) ?_
  · refine Eventually.of_forall fun p => Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ (by fun_prop)
    exact (Continuous.mul (by fun_prop) hcoord).measurable
  · have h1 : ∀ᶠ p : E2 × ℝ in 𝓝 (ξ, 0), ‖p.1‖ < (‖ξ‖ + a) / 2 :=
      (continuous_fst.norm).continuousAt.eventually_lt continuousAt_const (by change ‖ξ‖ < _; linarith)
    filter_upwards [h1] with p hp
    refine ae_of_all _ fun w => ?_
    by_cases hw : w ∈ Metric.ball (0 : E2) (2 * a)
    · rw [indicator_of_mem hw]
      have h2 : |w i| ≤ ‖w‖ := PiLp.norm_apply_le w i
      have h3 := hlip p.1 hp.le w
      rcases eq_or_ne w 0 with h0 | h0
      · simp [h0]
      · have h4 : 0 < ‖w‖ := norm_pos_iff.2 h0
        have h5 : ‖w‖ ≤ √(‖w‖ ^ 2 + p.2 ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg p.2])
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_two, abs_inv, abs_of_nonneg (a := √(‖w‖ ^ 2 + p.2 ^ 2) ^ 3) (by positivity)]
        calc _ ≤ K * ‖w‖ / 2 * ‖w‖ * (‖w‖ ^ 3)⁻¹ := by gcongr
          _ = K / 2 * ‖w‖⁻¹ := by field_simp
    · have h2 : 2 * a ≤ ‖w‖ := not_lt.1 fun h => hw (mem_ball_zero_iff.2 h)
      have h3 : a ≤ ‖p.1 + w‖ := by
        have := norm_sub_le (p.1 + w) p.1
        rw [add_sub_cancel_left] at this
        linarith
      have h4 : a ≤ ‖p.1 - w‖ := by
        have := norm_sub_le p.1 (p.1 - w)
        rw [sub_sub_cancel] at this
        linarith
      rw [indicator_of_notMem hw, diskSurface_eq_zero ha h3, diskSurface_eq_zero ha h4]
      simp
  · filter_upwards [mac_ae_ne] with w hw
    have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h5 : Continuous fun p : E2 × ℝ => (diskSurface M a (p.1 + w) - diskSurface M a (p.1 - w)) / 2 * w i := by fun_prop
    have h6 : Continuous fun p : E2 × ℝ => √(‖w‖ ^ 2 + p.2 ^ 2) ^ 3 := by fun_prop
    exact h5.continuousAt.mul (h6.continuousAt.inv₀ (by positivity))

private lemma macField_eq {M a : ℝ} (ha : 0 < a) (i : Fin 2) (ξ : E2) {z : ℝ} (hz : z ≠ 0) :
    diskGrav 1 M a (overPoint ξ z) (Fin.castSucc i) = macField M a i (ξ, z) := by
  let q : E2 → ℝ := fun w => diskSurface M a (ξ + w) * w i * (√(‖w‖ ^ 2 + z ^ 2) ^ 3)⁻¹
  have hx : (overPoint ξ z) 2 ≠ 0 := hz
  have hint := (disk_kernel_integrable (M := M) ha hx).2
  have hpt : ∀ w : E2, (EuclideanSpace.proj (Fin.castSucc i) : E3 →L[ℝ] ℝ) ((diskSurface M a (ξ + w) / ‖overPoint ξ z - overPoint (ξ + w) 0‖ ^ 3) • (overPoint ξ z - overPoint (ξ + w) 0)) = -q w := by
    intro w
    have h1 : (overPoint ξ z - overPoint (ξ + w) 0) (Fin.castSucc i) = -w i := by
      have h2 : (overPoint ξ z - overPoint (ξ + w) 0) (Fin.castSucc i) = ξ i - (ξ + w) i := by fin_cases i <;> rfl
      rw [h2, PiLp.add_apply]
      ring
    rw [map_smul, smul_eq_mul]
    change _ * (overPoint ξ z - overPoint (ξ + w) 0) (Fin.castSucc i) = _
    rw [h1, disk_norm, sub_add_cancel_left, norm_neg]
    simp only [q]
    ring
  have hq : Integrable q := by
    have h1 := ((EuclideanSpace.proj (Fin.castSucc i) : E3 →L[ℝ] ℝ).integrable_comp hint).comp_add_left ξ
    refine h1.neg.congr (ae_of_all _ fun w => ?_)
    change -((EuclideanSpace.proj (Fin.castSucc i) : E3 →L[ℝ] ℝ) ((diskSurface M a (ξ + w) / ‖overPoint ξ z - overPoint (ξ + w) 0‖ ^ 3) • (overPoint ξ z - overPoint (ξ + w) 0))) = q w
    rw [hpt, neg_neg]
  have h1 : diskGrav 1 M a (overPoint ξ z) (Fin.castSucc i) = ∫ w, q w := by
    change (EuclideanSpace.proj (Fin.castSucc i) : E3 →L[ℝ] ℝ) (diskGrav 1 M a (overPoint ξ z)) = _
    rw [diskGrav, neg_smul, one_smul, map_neg, ← ContinuousLinearMap.integral_comp_comm _ hint, ← integral_add_left_eq_self _ ξ]
    simp only [hpt]
    rw [integral_neg, neg_neg]
  have h2 : ∫ w, q (-w) = ∫ w, q w := integral_neg_eq_self q volume
  have h3 : macField M a i (ξ, z) = ∫ w, (q w + q (-w)) / 2 := by
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [q, norm_neg, PiLp.neg_apply, ← sub_eq_add_neg]
    ring
  rw [h1, h3, integral_div, integral_add hq hq.comp_neg, h2]
  ring

private lemma mac_phi_continuousAt {M a : ℝ} (hM : 0 < M) (ha : 0 < a) (ξ : E2) :
    ContinuousAt (fun z : ℝ => diskPhi M a (overPoint ξ z)) 0 := by
  have h0 : ∀ z : ℝ, diskPhi M a (overPoint ξ z) = ∫ w : E2, diskSurface M a (ξ + w) * (√(‖w‖ ^ 2 + z ^ 2))⁻¹ := by
    intro z
    unfold diskPhi
    rw [← integral_add_left_eq_self _ ξ]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [disk_norm]
    rw [sub_add_cancel_left, norm_neg]
  simp only [h0]
  have hς := diskSurface_continuous M a
  refine continuousAt_of_dominated (bound := (Metric.ball (0 : E2) (a + ‖ξ‖)).indicator fun w : E2 => 3 * M / (2 * Real.pi * a ^ 2) * ‖w‖⁻¹) ?_ ?_ (mac_bound_integrable _ _) ?_
  · refine Eventually.of_forall fun p => Measurable.aestronglyMeasurable ?_
    refine Measurable.mul ?_ (by fun_prop)
    exact Continuous.measurable (by fun_prop)
  · refine Eventually.of_forall fun z => ?_
    filter_upwards [mac_ae_ne] with w hw0
    by_cases hw : w ∈ Metric.ball (0 : E2) (a + ‖ξ‖)
    · rw [indicator_of_mem hw]
      have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have h5 : ‖w‖ ≤ √(‖w‖ ^ 2 + z ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg z])
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h6 := diskSurface_le (a := a) hM (ξ + w)
      gcongr
    · have h2 : a + ‖ξ‖ ≤ ‖w‖ := not_lt.1 fun h => hw (mem_ball_zero_iff.2 h)
      have h3 : a ≤ ‖ξ + w‖ := by
        have := norm_sub_le (ξ + w) ξ
        rw [add_sub_cancel_left] at this
        linarith
      rw [indicator_of_notMem hw, diskSurface_eq_zero ha h3]
      simp
  · filter_upwards [mac_ae_ne] with w hw
    have h4 : 0 < ‖w‖ := norm_pos_iff.2 hw
    have h6 : Continuous fun z : ℝ => √(‖w‖ ^ 2 + z ^ 2) := by fun_prop
    exact continuousAt_const.mul (h6.continuousAt.inv₀ (by positivity))

private lemma mac_line_deriv {M a : ℝ} (ha : 0 < a) (i : Fin 2) (ξ : E2) {z : ℝ} (hz : z ≠ 0) (t : ℝ) :
    HasDerivAt (fun t : ℝ => diskPhi M a (overPoint (ξ + t • EuclideanSpace.single i 1) z)) (macField M a i (ξ + t • EuclideanSpace.single i 1, z)) t := by
  have h1 : ∀ s : ℝ, overPoint (ξ + s • EuclideanSpace.single i 1) z = overPoint ξ z + s • (EuclideanSpace.single (Fin.castSucc i) 1 : E3) := by
    intro s
    ext j
    fin_cases i <;> fin_cases j <;> simp [overPoint]
  have h2 : HasDerivAt (fun s : ℝ => overPoint (ξ + s • EuclideanSpace.single i 1) z) (EuclideanSpace.single (Fin.castSucc i) 1 : E3) t := by
    simp only [h1]
    simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single (Fin.castSucc i) 1 : E3)).const_add (overPoint ξ z)
  have hx : (overPoint (ξ + t • EuclideanSpace.single i 1) z) 2 ≠ 0 := hz
  have h3 := (hasFDerivAt_diskPhi (M := M) ha hx).comp_hasDerivAt t h2
  convert! h3 using 1
  rw [← macField_eq ha i _ hz, innerSL_apply_apply, EuclideanSpace.inner_single_right]
  simp

/-- The field in the plane of the disk is proportional to the distance from the centre. -/
theorem prove_maclaurin_disk_field : MaclaurinDiskField := by
  intro M a hM ha ξ hξ i
  let e : E2 := EuclideanSpace.single i 1
  let g : ℝ := macField M a i (ξ, 0)
  have hcont := macField_continuousAt hM ha i hξ
  -- the derivative of the potential in the plane is the limit of the field
  have hder : HasDerivAt (fun t : ℝ => diskPhi M a (overPoint (ξ + t • e) 0)) g 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have h1 : ContinuousAt (fun p : ℝ × ℝ => macField M a i (ξ + p.1 • e, p.2)) (0, 0) := by
      have h2 : ContinuousAt (fun p : ℝ × ℝ => (ξ + p.1 • e, p.2)) (0, 0) := by fun_prop
      refine ContinuousAt.comp (g := macField M a i) (f := fun p : ℝ × ℝ => (ξ + p.1 • e, p.2)) ?_ h2
      simpa using hcont
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ‖macField M a i (ξ + p.1 • e, p.2) - g‖ ≤ ε := by
      have h4 := Metric.tendsto_nhds.1 h1 ε hε
      filter_upwards [h4] with p hp
      rw [dist_eq_norm] at hp
      simpa [g] using hp.le
    obtain ⟨δ, hδ, h5⟩ := Metric.eventually_nhds_iff_ball.1 h3
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    have h6 : ∀ᶠ z : ℝ in 𝓝[≠] 0, ‖diskPhi M a (overPoint (ξ + h • e) z) - diskPhi M a (overPoint ξ z) - h * g‖ ≤ ε * ‖h‖ := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with z hz hzδ
      have h7 : ∀ t ∈ Metric.ball (0 : ℝ) δ, HasDerivWithinAt (fun t : ℝ => diskPhi M a (overPoint (ξ + t • e) z) - t * g) (macField M a i (ξ + t • e, z) - g) (Metric.ball 0 δ) t := by
        intro t _
        have h8 := (mac_line_deriv (M := M) ha i ξ hz t).sub ((hasDerivAt_id t).mul_const g)
        rw [one_mul] at h8
        exact h8.hasDerivWithinAt
      have h9 := (convex_ball (0 : ℝ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le h7 (C := ε) (fun t ht => h5 (t, z) (by
        rw [← ball_prod_same]
        exact ⟨ht, hzδ⟩)) (Metric.mem_ball_self hδ) hh
      simp only [zero_smul, add_zero, zero_mul, sub_zero] at h9
      convert! h9 using 2
      ring
    have h10 : Tendsto (fun z : ℝ => ‖diskPhi M a (overPoint (ξ + h • e) z) - diskPhi M a (overPoint ξ z) - h * g‖) (𝓝[≠] 0)
        (𝓝 ‖diskPhi M a (overPoint (ξ + h • e) 0) - diskPhi M a (overPoint ξ 0) - h * g‖) :=
      (((mac_phi_continuousAt hM ha (ξ + h • e)).sub (mac_phi_continuousAt hM ha ξ)).sub continuousAt_const).norm.mono_left nhdsWithin_le_nhds
    have h11 := le_of_tendsto h10 h6
    simpa using h11
  -- the derivative of the quadratic polynomial
  have hquad : HasDerivAt (fun t : ℝ => diskPhi M a (overPoint (ξ + t • e) 0)) (3 * M * Real.pi / (8 * a ^ 3) * (-(2 * ξ i))) 0 := by
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, diskPhi M a (overPoint (ξ + t • e) 0) = 3 * M * Real.pi / (8 * a ^ 3) * (2 * a ^ 2 - (‖ξ‖ ^ 2 + 2 * (t * ξ i) + t ^ 2)) := by
      have h2 : ContinuousAt (fun t : ℝ => ‖ξ + t • e‖) 0 := by fun_prop
      filter_upwards [h2.eventually_lt continuousAt_const (show ‖ξ + (0 : ℝ) • e‖ < a by simpa using hξ)] with t ht
      rw [diskPhi_plane ha ht, norm_add_sq_real, norm_smul, real_inner_smul_right, EuclideanSpace.inner_single_right, PiLp.norm_single]
      simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ h1
    have h3 := ((((((hasDerivAt_id (0 : ℝ)).mul_const (ξ i)).const_mul 2).const_add (‖ξ‖ ^ 2)).add ((hasDerivAt_id (0 : ℝ)).pow 2)).const_sub (2 * a ^ 2)).const_mul (3 * M * Real.pi / (8 * a ^ 3))
    convert! h3 using 1
    simp
  have hg : g = -(3 * Real.pi / 4) * M * ξ i / a ^ 3 := by
    rw [hder.unique hquad]
    field_simp
    ring
  rw [← hg]
  have h1 : Tendsto (fun z : ℝ => macField M a i (ξ, z)) (𝓝[≠] 0) (𝓝 g) := by
    have h2 : ContinuousAt (fun z : ℝ => (ξ, z)) (0 : ℝ) := by fun_prop
    exact (ContinuousAt.comp (g := macField M a i) (f := fun z : ℝ => (ξ, z)) hcont h2).tendsto.mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (macField_eq ha i ξ hz).symm

end MagneticThreshold

end
