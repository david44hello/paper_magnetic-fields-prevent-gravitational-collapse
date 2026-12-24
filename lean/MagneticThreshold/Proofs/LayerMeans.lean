/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerFub
public import MagneticThreshold.Proofs.LayerSign

/-! # The means of the fields of a layer over the planes -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- A locally integrable function on the line whose weak derivative is zero is constant. -/
theorem line_ae_const {f : ℝ → ℝ} (hf : LocallyIntegrable f)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, deriv φ x * f x = 0) : ∃ c : ℝ, f =ᵐ[volume] fun _ => c := by
  obtain ⟨φ₀, h1⟩ : ∃ φ₀ : ContDiffBump (0 : ℝ), φ₀.rIn = 1 := ⟨⟨1, 2, one_pos, one_lt_two⟩, rfl⟩
  set η : ℝ → ℝ := φ₀.normed volume
  have hη : ContDiff ℝ ∞ η := φ₀.contDiff_normed
  have hηc : HasCompactSupport η := φ₀.hasCompactSupport_normed
  have hη1 : ∫ x, η x = 1 := φ₀.integral_normed
  refine ⟨∫ x, η x * f x, ?_⟩
  have key : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∫ x, ψ x • (f x - ∫ x, η x * f x) = 0 := by
    intro ψ hψ hψc
    set I : ℝ := ∫ x, ψ x
    set q : ℝ → ℝ := fun x => ψ x - I * η x with hq
    have hqd : ContDiff ℝ ∞ q := hψ.sub (contDiff_const.mul hη)
    have hqc : HasCompactSupport q := hψc.sub (hηc.mul_left)
    have iψ : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have iη : Integrable η := hη.continuous.integrable_of_hasCompactSupport hηc
    have iq : Integrable q := hqd.continuous.integrable_of_hasCompactSupport hqc
    have hq0 : ∫ x, q x = 0 := by
      rw [hq, integral_sub iψ (iη.const_mul I), integral_const_mul, hη1, mul_one, sub_self]
    obtain ⟨R, hR0, hR⟩ := hqc.exists_norm_le
    set P : ℝ → ℝ := fun x => ∫ t in (-(R + 1))..x, q t with hP
    have hPd : ∀ x, HasDerivAt P (q x) x := fun x =>
      intervalIntegral.integral_hasDerivAt_right (hqd.continuous.intervalIntegrable _ _) (hqd.continuous.stronglyMeasurableAtFilter _ _)
        hqd.continuous.continuousAt
    have hP' : deriv P = q := funext fun x => (hPd x).deriv
    have hPs : ContDiff ℝ ∞ P := by
      rw [contDiff_infty_iff_deriv, hP']
      exact ⟨fun x => (hPd x).differentiableAt, hqd⟩
    have hq' : ∀ x, R < |x| → q x = 0 := fun x hx => by
      by_contra h; exact absurd (hR x h) (not_le.mpr hx)
    have hPc : HasCompactSupport P := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) (R + 1)) fun x hx => ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      by_contra hlt
      rw [not_le] at hlt
      apply hx
      rcases le_total 0 x with h0 | h0
      · rw [abs_of_nonneg h0] at hlt
        show ∫ t in (-(R + 1))..x, q t = 0
        rw [intervalIntegral.integral_eq_integral_of_support_subset, hq0]
        intro t ht
        have h3 : |t| ≤ R := hR t ht
        have h4 := abs_le.mp h3
        exact ⟨by linarith, by linarith⟩
      · rw [abs_of_nonpos h0] at hlt
        show ∫ t in (-(R + 1))..x, q t = 0
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun t ht => ?_, intervalIntegral.integral_zero]
        rw [uIcc_of_ge (by linarith)] at ht
        exact hq' t (by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2])
    have h2 := hw P hPs hPc
    rw [hP'] at h2
    have i1 : Integrable fun x => ψ x * f x := hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have i2 : Integrable fun x => η x * f x := hf.integrable_smul_left_of_hasCompactSupport hη.continuous hηc
    have e1 : ∫ x, q x * f x = (∫ x, ψ x * f x) - I * ∫ x, η x * f x := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul I)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [hq]; ring)
    have e2 : ∫ x, ψ x • (f x - ∫ x, η x * f x) = (∫ x, ψ x * f x) - I * ∫ x, η x * f x := by
      rw [← integral_mul_const, ← integral_sub i1 (iψ.mul_const _)]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [smul_eq_mul]; ring)
    rw [e2, ← e1, h2]
  have h3 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := fun x => f x - ∫ x, η x * f x)
    (hf.sub (locallyIntegrable_const _)) key
  filter_upwards [h3] with x hx
  linarith

/-- A locally integrable function on the line that is orthogonal to all test functions is zero. -/
theorem line_ae_zero {f : ℝ → ℝ} (hf : LocallyIntegrable f) (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ x, φ x * f x = 0) :
    f =ᵐ[volume] 0 :=
  ae_eq_zero_of_integral_contDiff_smul_eq_zero hf hw

/-- A constant that is bounded by an integrable function on a set of infinite measure is not positive. -/
theorem const_nonpos_of_le {g : ℝ → ℝ} (hg : Integrable g) {s : Set ℝ} (hs : MeasurableSet s) (hi : volume s = ⊤) {c : ℝ}
    (h : ∀ᵐ z, z ∈ s → c ≤ g z) : c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  have h1 : IntegrableOn (fun _ : ℝ => c) s := by
    refine Integrable.mono' hg.integrableOn aestronglyMeasurable_const ?_
    rw [ae_restrict_iff' hs]
    filter_upwards [h] with z hz hzs
    rw [Real.norm_eq_abs, abs_of_pos hc]; exact hz hzs
  rw [integrableOn_const_iff, hi] at h1
  rcases h1 with h1 | h1
  · exact hc.ne' (by simpa using h1)
  · exact lt_irrefl _ h1

variable {G L B₀ S Z₀ lam : ℝ} {ρ : E3 → ℝ} {B : E3 → E3}

theorem coord_locallyIntegrable {F : E3 → E3} (hF : LocallyIntegrable F) (i : Fin 3) : LocallyIntegrable fun x => F x i := fun x => by
  obtain ⟨s, hs, hi⟩ := hF x
  exact ⟨s, hs, (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).integrable_comp hi⟩

theorem coord_memLp {μ : Measure E3} {F : E3 → E3} {p : ENNReal} (hF : MemLp F p μ) (i : Fin 3) : MemLp (fun x => F x i) p μ :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp_memLp' hF

theorem ez_apply (i : Fin 3) : ez i = if i = 2 then 1 else 0 := by
  fin_cases i <;> simp [ez]

theorem norm_ez : ‖ez‖ = 1 := by simp [ez]

theorem inner_ez (x : E3) : ⟪x, ez⟫ = x 2 := by
  rw [ez, EuclideanSpace.inner_single_right]; simp

theorem planeMean_nonneg (hL : 0 < L) (hρ : ∀ x, 0 ≤ ρ x) (z : ℝ) : 0 ≤ planeMean L ρ z :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => hρ _)

theorem IsLayer.mean_support (h : IsLayer L B₀ S Z₀ ρ B) (z : ℝ) (hz : Z₀ ≤ |z|) : planeMean L ρ z = 0 := by
  unfold planeMean
  rw [integral_congr_ae (ae_of_all _ fun ξ => h.support (overPoint ξ z) (by simpa using hz))]; simp

theorem IsLayer.integral_mean (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) : ∫ z, planeMean L ρ z = S := by
  have h1 := integral_planeMean hL h.integrable
  rw [h.mass, mul_comm] at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

/-- The square of the mean of a function is at most the mean of the square. -/
theorem planeMean_sq_le (hL : 0 < L) {f : E3 → ℝ} {z : ℝ} (h1 : IntegrableOn (fun ξ => f (overPoint ξ z)) (planeCell L))
    (h2 : IntegrableOn (fun ξ => f (overPoint ξ z) ^ 2) (planeCell L)) : planeMean L f z ^ 2 ≤ planeMean L (fun x => f x ^ 2) z := by
  set m := planeMean L f z with hm
  have hv : volume.real (planeCell L) = L ^ 2 := volume_planeCell hL
  have hp : (0 : ℝ) < L ^ 2 := by positivity
  have e1 : ∫ ξ in planeCell L, f (overPoint ξ z) = L ^ 2 * m := by rw [hm, planeMean, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
  have h3 : 0 ≤ ∫ ξ in planeCell L, (f (overPoint ξ z) - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have e2 : ∫ ξ in planeCell L, (f (overPoint ξ z) - m) ^ 2 = (∫ ξ in planeCell L, f (overPoint ξ z) ^ 2) - L ^ 2 * m ^ 2 := by
    have : ∀ ξ, (f (overPoint ξ z) - m) ^ 2 = f (overPoint ξ z) ^ 2 - 2 * m * f (overPoint ξ z) + m ^ 2 := fun ξ => by ring
    simp_rw [this]
    have i1 : IntegrableOn (fun ξ => 2 * m * f (overPoint ξ z)) (planeCell L) := h1.const_mul (2 * m)
    have i2 : IntegrableOn (fun ξ => f (overPoint ξ z) ^ 2 - 2 * m * f (overPoint ξ z)) (planeCell L) := Integrable.sub h2 i1
    have i3 : IntegrableOn (fun _ : E2 => m ^ 2) (planeCell L) := integrable_const _
    rw [integral_add i2 i3, integral_sub h2 i1, integral_const_mul, e1, setIntegral_const, hv, smul_eq_mul]
    ring
  rw [e2] at h3
  unfold planeMean
  rw [← div_eq_inv_mul, le_div_iff₀ hp]
  linarith

/-- The mean of the vertical field is `B₀` on almost every plane. -/
theorem IsLayer.mean_field (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) : ∀ᵐ z, planeMean L (fun x => B x 2) z = B₀ := by
  have hB2 := coord_locallyIntegrable h.field_div.1 2
  obtain ⟨hl, hs⟩ := planeMean_locallyIntegrable (L := L) hB2
  obtain ⟨c, hc⟩ := line_ae_const hl fun φ hφ hφc => by
    rw [h.field_div.planeMean_deriv hL h.field_periodic (fun x => ⟨rfl, rfl⟩) hφ hφc]
    simp [planeMean]
  have e : (fun x => (B x - B₀ • ez) 2) = fun x => B x 2 - B₀ := funext fun x => by simp [ez_apply]
  have hb : MemLp (fun x => B x 2 - B₀) 2 (volume.restrict (layerCell L)) := by
    have := coord_memLp h.field_sq 2
    rwa [e] at this
  have hbs : IntegrableOn (fun x => (B x 2 - B₀) ^ 2) (layerCell L) := hb.integrable_sq
  have hbs' := IntegrableOn.plane_ae hbs
  have hcB : c = B₀ := by
    have h1 : (c - B₀) ^ 2 ≤ 0 := by
      refine const_nonpos_of_le (planeMean_integrable hbs) MeasurableSet.univ Real.volume_univ ?_
      filter_upwards [hc, hs, hbs'] with z hz hz1 hz2 _
      have i0 : IntegrableOn (fun _ : E2 => B₀) (planeCell L) := integrable_const _
      have i1 : IntegrableOn (fun ξ => B (overPoint ξ z) 2 - B₀) (planeCell L) := Integrable.sub hz1 i0
      have h2 := planeMean_sq_le hL (f := fun x => B x 2 - B₀) i1 hz2
      have h3 : planeMean L (fun x => B x 2 - B₀) z = c - B₀ := by
        rw [← hz]
        unfold planeMean
        rw [integral_sub hz1 i0, setIntegral_const, volume_planeCell hL, smul_eq_mul, mul_sub, ← mul_assoc _ _ B₀,
          inv_mul_cancel₀ (by positivity), one_mul]
      rwa [h3] at h2
    nlinarith [sq_nonneg (c - B₀)]
  filter_upwards [hc] with z hz
  rw [hz, hcB]

/-- The mean of the vertical part of the gradient is zero on almost every plane. -/
theorem IsLayerPotential.mean_grad (hL : 0 < L) {u : E3 → ℝ} {V : E3 → E3} (hV : LocallyIntegrable V) (hu : IsLayerPotential G L ρ u V) :
    ∀ᵐ z, planeMean L (fun x => V x 2) z = 0 := by
  have hdiv : HasWeakDiv (fun x => u x • ez) (fun x => V x 2) := by
    refine ⟨fun x => ?_, coord_locallyIntegrable hV 2, fun φ hφ => ?_⟩
    · obtain ⟨s, hs, hi⟩ := hu.weak_grad.1 x
      exact ⟨s, hs, hi.smul_const ez⟩
    · have := hu.weak_grad.2 φ hφ ez
      simpa only [map_smul, smul_eq_mul, inner_ez] using this
  have hl := (planeMean_locallyIntegrable (L := L) (coord_locallyIntegrable hV 2)).1
  refine line_ae_zero hl fun φ hφ hφc => ?_
  have h1 := hdiv.planeMean_deriv hL (hu.periodic.comp fun t => t • ez) (hu.grad_periodic.comp fun v => v 2) hφ hφc
  have h2 : ∫ z, deriv φ z * planeMean L (fun x => (u x • ez) 2) z = 0 := by
    rw [← integral_zero ℝ ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hu.mean_zero] with z hz
    simp only [PiLp.smul_apply, ez_apply, ite_true, smul_eq_mul, mul_one]
    rw [show planeMean L (fun x => u x) z = 0 from hz, mul_zero]
  rw [h2] at h1
  linarith

/-- The vertical part of the mean field of the gas, up to the sign. -/
def layerK (G L : ℝ) (ρ : E3 → ℝ) (z : ℝ) : ℝ := 2 * Real.pi * G * signMass (planeMean L ρ) z

theorem layerField_eq (G L : ℝ) (ρ : E3 → ℝ) (V : E3 → E3) (x : E3) : layerField G L ρ V x = V x - layerK G L ρ (x 2) • ez := rfl

theorem layerK_facts (hG : 0 < G) (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) :
    Measurable (layerK G L ρ) ∧ (∀ z, |layerK G L ρ z| ≤ 2 * Real.pi * G * S) ∧ (∀ z, Z₀ ≤ z → layerK G L ρ z = 2 * Real.pi * G * S) ∧
      ∀ z, z ≤ -Z₀ → layerK G L ρ z = -(2 * Real.pi * G * S) := by
  obtain ⟨h1, h2, h3, h4⟩ := signMass_facts (planeMean_nonneg hL h.nonneg) (planeMean_integrable h.integrable) h.mean_support
  rw [h.integral_mean hL] at h2 h3 h4
  have hp : 0 < 2 * Real.pi * G := by positivity
  refine ⟨h1.const_mul _, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [layerK, abs_mul, abs_of_pos hp]; exact mul_le_mul_of_nonneg_left (h2 z) hp.le
  · rw [layerK, h3 z hz]
  · rw [layerK, h4 z hz]; ring

theorem layerK_deriv (h : IsLayer L B₀ S Z₀ ρ B) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, deriv φ z * layerK G L ρ z = -∫ z, φ z * (4 * Real.pi * G * planeMean L ρ z) := by
  have h1 := signMass_weak_deriv (planeMean_integrable h.integrable) hφ hc
  have e1 : ∫ z, deriv φ z * layerK G L ρ z = 2 * Real.pi * G * ∫ z, signMass (planeMean L ρ) z * deriv φ z := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z => by simp only [layerK]; ring)
  have e2 : ∫ z, φ z * (4 * Real.pi * G * planeMean L ρ z) = 2 * Real.pi * G * ∫ z, 2 * planeMean L ρ z * φ z := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun z => by ring)
  rw [e1, e2, h1]; ring

theorem layerK_locallyIntegrable (hG : 0 < G) (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) : LocallyIntegrable (layerK G L ρ) := by
  obtain ⟨h1, h2, -, -⟩ := layerK_facts hG hL h
  exact (locallyIntegrable_const (2 * Real.pi * G * S)).mono h1.aestronglyMeasurable (ae_of_all _ fun z => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (h2 z).trans (le_abs_self _))

/-- The mean of `h B_z` is the mean field of the gas on almost every plane: the end values are `± H B₀`. -/
theorem IsLayer.mean_load (hG : 0 < G) (hL : 0 < L) (hB₀ : 0 < B₀) (hl : IsLayer L B₀ S Z₀ ρ B) {H : ℝ} (hH : H * B₀ = 2 * Real.pi * G * S)
    {h : E3 → ℝ} (hh : IsLoading G ρ B h) (hper : IsLayerPeriodic L h) (hbound : ∀ᵐ x, |h x| ≤ H) :
    ∀ᵐ z, planeMean L (fun x => h x * B x 2) z = layerK G L ρ z := by
  have hdiv := hh.div_eq
  have hload : LocallyIntegrable (fun x => h x * B x 2) := by simpa using coord_locallyIntegrable hdiv.1 2
  obtain ⟨hm, hs⟩ := planeMean_locallyIntegrable (L := L) hload
  have hB2 := coord_locallyIntegrable hl.field_div.1 2
  have hBs := (planeMean_locallyIntegrable (L := L) hB2).2
  obtain ⟨c, hc⟩ := line_ae_const (hm.sub (layerK_locallyIntegrable hG hL hl)) fun φ hφ hφc => by
    have h1 := hdiv.planeMean_deriv hL (hper.comp₂ hl.field_periodic fun a b => a • b) (hl.periodic.comp fun t => 4 * Real.pi * G * t) hφ hφc
    have h2 := layerK_deriv (G := G) hl (hφ.of_le (by simp)) hφc
    have e : planeMean L (fun x => 4 * Real.pi * G * ρ x) = fun z => 4 * Real.pi * G * planeMean L ρ z := by
      funext z; unfold planeMean; rw [integral_const_mul]; ring
    have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
    simp only [e, PiLp.smul_apply, smul_eq_mul] at h1
    simp only [Pi.sub_apply, mul_sub]
    have i1 : Integrable fun z => deriv φ z * planeMean L (fun x => h x * B x 2) z := hm.integrable_smul_left_of_hasCompactSupport hφ' hφc.deriv
    have i2 : Integrable fun z => deriv φ z * layerK G L ρ z :=
      (layerK_locallyIntegrable hG hL hl).integrable_smul_left_of_hasCompactSupport hφ' hφc.deriv
    rw [integral_sub i1 i2, h1, h2, sub_self]
  obtain ⟨-, -, hK1, hK2⟩ := layerK_facts hG hL hl
  have hbn : IntegrableOn (fun x => ‖B x - B₀ • ez‖ ^ 2) (layerCell L) :=
    (memLp_two_iff_integrable_sq_norm hl.field_sq.aestronglyMeasurable).mp hl.field_sq
  have hbz := IntegrableOn.plane_ae hbn
  have hmb : Integrable (fun z => 2 * H * planeMean L (fun x => ‖B x - B₀ • ez‖ ^ 2) z) := (planeMean_integrable hbn).const_mul _
  have hbd := ae_cell_iff (L := L) (ae_restrict_of_ae hbound)
  have hp : (0 : ℝ) < L ^ 2 := by positivity
  -- the pointwise bound
  have key : ∀ (t : ℝ) (v : E3), |t| ≤ H → -(2 * H * ‖v - B₀ • ez‖ ^ 2) ≤ B₀ * ((H - t) * v 2) := by
    intro t v ht
    have h1 := abs_le.mp ht
    have hH0 : 0 ≤ H := (abs_nonneg t).trans ht
    rcases le_or_gt 0 (v 2) with h2 | h2
    · have h3 : 0 ≤ B₀ * ((H - t) * v 2) := mul_nonneg hB₀.le (mul_nonneg (by linarith) h2)
      have h4 : 0 ≤ 2 * H * ‖v - B₀ • ez‖ ^ 2 := by positivity
      linarith
    · have h3 : |v 2 - B₀| ≤ ‖v - B₀ • ez‖ := by
        have := PiLp.norm_apply_le (v - B₀ • ez) 2
        simpa [ez_apply] using this
      have h4 : (v 2 - B₀) ^ 2 ≤ ‖v - B₀ • ez‖ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      have h5 : B₀ * (-v 2) ≤ ‖v - B₀ • ez‖ ^ 2 := by nlinarith
      have h6 : (H - t) * (B₀ * (-v 2)) ≤ 2 * H * ‖v - B₀ • ez‖ ^ 2 :=
        mul_le_mul (by linarith) h5 (mul_nonneg hB₀.le (by linarith)) (by linarith)
      linarith
  have plane : ∀ᵐ z, ∀ σ : ℝ, |σ| = 1 → σ * planeMean L (fun x => h x * B x 2) z ≤
      H * B₀ + B₀⁻¹ * (2 * H * planeMean L (fun x => ‖B x - B₀ • ez‖ ^ 2) z) := by
    filter_upwards [hs, hBs, hbz, hbd, hl.mean_field hL] with z h1 h2 h3 h4 h5 σ hσ
    have h6 : ∫ ξ in planeCell L, -(2 * H * ‖B (overPoint ξ z) - B₀ • ez‖ ^ 2) ≤
        ∫ ξ in planeCell L, B₀ * (H * B (overPoint ξ z) 2 - σ * (h (overPoint ξ z) * B (overPoint ξ z) 2)) := by
      refine integral_mono_ae (h3.const_mul _).neg (((h2.const_mul H).sub (h1.const_mul σ)).const_mul _) ?_
      filter_upwards [h4] with ξ hξ
      have := key (σ * h (overPoint ξ z)) (B (overPoint ξ z)) (by rw [abs_mul, hσ, one_mul]; exact hξ)
      calc _ ≤ _ := this
        _ = _ := by ring
    rw [integral_neg, integral_const_mul, integral_const_mul, integral_sub (h2.const_mul H) (h1.const_mul σ), integral_const_mul, integral_const_mul] at h6
    unfold planeMean at h5 ⊢
    have h7 : ∫ ξ in planeCell L, B (overPoint ξ z) 2 = L ^ 2 * B₀ := by
      rw [← h5, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]
    rw [h7] at h6
    set I := ∫ ξ in planeCell L, h (overPoint ξ z) * B (overPoint ξ z) 2
    set J := ∫ ξ in planeCell L, ‖B (overPoint ξ z) - B₀ • ez‖ ^ 2
    have h8 : B₀ * (σ * I) ≤ B₀ * (H * (L ^ 2 * B₀)) + 2 * H * J := by linarith
    have h9 : σ * ((L ^ 2)⁻¹ * I) = (L ^ 2)⁻¹ * B₀⁻¹ * (B₀ * (σ * I)) := by field_simp
    have h10 : H * B₀ + B₀⁻¹ * (2 * H * ((L ^ 2)⁻¹ * J)) = (L ^ 2)⁻¹ * B₀⁻¹ * (B₀ * (H * (L ^ 2 * B₀)) + 2 * H * J) := by field_simp
    rw [h9, h10]
    exact mul_le_mul_of_nonneg_left h8 (by positivity)
  have c1 : c ≤ 0 := by
    refine const_nonpos_of_le (hmb.const_mul B₀⁻¹) (measurableSet_Ici (a := Z₀)) Real.volume_Ici ?_
    filter_upwards [hc, plane] with z h1 h2 hz
    have h3 := h2 1 (by simp)
    have h4 : planeMean L (fun x => h x * B x 2) z - layerK G L ρ z = c := h1
    rw [hK1 z hz, ← hH] at h4
    linarith
  have c2 : -c ≤ 0 := by
    refine const_nonpos_of_le (hmb.const_mul B₀⁻¹) (measurableSet_Iic (a := -Z₀)) Real.volume_Iic ?_
    filter_upwards [hc, plane] with z h1 h2 hz
    have h3 := h2 (-1) (by simp)
    have h4 : planeMean L (fun x => h x * B x 2) z - layerK G L ρ z = c := h1
    rw [hK2 z hz, ← hH] at h4
    linarith
  have c0 : c = 0 := by linarith
  filter_upwards [hc] with z h1
  have h4 : planeMean L (fun x => h x * B x 2) z - layerK G L ρ z = c := h1
  linarith

end MagneticThreshold

end
