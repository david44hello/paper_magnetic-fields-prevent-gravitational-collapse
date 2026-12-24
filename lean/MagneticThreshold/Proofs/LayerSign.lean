/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The field of a stack of sheets, and its energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The mass below minus the mass above the height `z`. -/
def signMass (r : ℝ → ℝ) (z : ℝ) : ℝ := ∫ z', r z' * Real.sign (z - z')

theorem measurable_sign' : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem abs_sign_le (t : ℝ) : |Real.sign t| ≤ 1 := by
  rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> simp

theorem integrable_mul_sign {r : ℝ → ℝ} (hr : Integrable r) (z : ℝ) : Integrable fun z' => r z' * Real.sign (z - z') :=
  hr.mul_bdd (c := 1) (measurable_sign'.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ => abs_sign_le _)

/-- Bounds of `signMass`. -/
theorem signMass_facts {r : ℝ → ℝ} (hr₀ : ∀ z, 0 ≤ r z) (hr : Integrable r) {Z₀ : ℝ} (hs : ∀ z, Z₀ ≤ |z| → r z = 0) :
    Measurable (signMass r) ∧ (∀ z, |signMass r z| ≤ ∫ z', r z') ∧ (∀ z, Z₀ ≤ z → signMass r z = ∫ z', r z') ∧
      ∀ z, z ≤ -Z₀ → signMass r z = -∫ z', r z' := by
  refine ⟨?_, fun z => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have e : signMass r = fun z => ∫ z', hr.1.mk r z' * Real.sign (z - z') := by
      funext z
      refine integral_congr_ae ?_
      filter_upwards [hr.1.ae_eq_mk] with t ht
      rw [ht]
    rw [e]
    refine (StronglyMeasurable.integral_prod_right (f := fun z z' => hr.1.mk r z' * Real.sign (z - z')) ?_).measurable
    exact ((hr.1.stronglyMeasurable_mk.measurable.comp measurable_snd).mul (measurable_sign'.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  · rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (integrable_mul_sign hr z).norm hr (ae_of_all _ fun t => ?_))
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr₀ t)]
    exact mul_le_of_le_one_right (hr₀ t) (abs_sign_le _)
  · refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h : r t = 0
    · simp [h]
    · have h1 : |t| < Z₀ := by by_contra h2; exact h (hs t (not_lt.mp h2))
      have h2 := abs_lt.mp h1
      simp only [Real.sign_of_pos (show 0 < z - t by linarith), mul_one]
  · rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    by_cases h : r t = 0
    · simp [h]
    · have h1 : |t| < Z₀ := by by_contra h2; exact h (hs t (not_lt.mp h2))
      have h2 := abs_lt.mp h1
      simp only [Real.sign_of_neg (show z - t < 0 by linarith), mul_neg, mul_one]

theorem integral_sign_deriv {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (a : ℝ) :
    ∫ z, Real.sign (z - a) * deriv φ z = -(2 * φ a) := by
  have hi : Integrable (deriv φ) := (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have h1 := hc.integral_Ioi_deriv_eq hφ a
  have h2 := hc.integral_Iic_deriv_eq hφ a
  have e : (fun z => Real.sign (z - a) * deriv φ z) =ᵐ[volume] fun z => (Ioi a).indicator (deriv φ) z - (Iic a).indicator (deriv φ) z := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) a)] with z hz
    rcases lt_or_gt_of_ne (show z ≠ a from hz) with h | h
    · rw [Real.sign_of_neg (by linarith), indicator_of_notMem (by simpa using h.le), indicator_of_mem (by simpa using h.le)]; ring
    · rw [Real.sign_of_pos (by linarith), indicator_of_mem (by simpa using h), indicator_of_notMem (by simpa using h)]; ring
  rw [integral_congr_ae e, integral_sub (hi.indicator measurableSet_Ioi) (hi.indicator measurableSet_Iic), integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iic, h1, h2]
  ring

/-- The weak derivative of `signMass r` is `2 r`. -/
theorem signMass_weak_deriv {r : ℝ → ℝ} (hr : Integrable r) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ z, signMass r z * deriv φ z = -∫ z, 2 * r z * φ z := by
  have hi : Integrable (deriv φ) := (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hc.deriv
  have hF : Integrable (Function.uncurry fun z z' => deriv φ z * r z' * Real.sign (z - z')) (volume.prod volume) :=
    (hi.mul_prod hr).mul_bdd (c := 1) (measurable_sign'.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable (ae_of_all _ fun _ => abs_sign_le _)
  have h1 : ∫ z, signMass r z * deriv φ z = ∫ z, ∫ z', deriv φ z * r z' * Real.sign (z - z') := by
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [signMass]
    rw [mul_comm, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z' => by ring)
  rw [h1, integral_integral_swap hF, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h2 := integral_sign_deriv hφ hc a
  calc ∫ z, deriv φ z * r a * Real.sign (z - a) = ∫ z, r a * (Real.sign (z - a) * deriv φ z) := integral_congr_ae (ae_of_all _ fun z => by ring)
    _ = -(2 * r a * φ a) := by rw [integral_const_mul, h2]; ring

theorem integral_sign_sign (a b : ℝ) : ∫ z, (1 - Real.sign (z - a) * Real.sign (z - b)) = 2 * |a - b| := by
  have e : (fun z => 1 - Real.sign (z - a) * Real.sign (z - b)) =ᵐ[volume] (uIoc a b).indicator fun _ => 2 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) a),
      compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure ℝ)) b)] with z h1 h2
    have h1' : z ≠ a := h1
    have h2' : z ≠ b := h2
    rcases lt_or_gt_of_ne h1' with h3 | h3 <;> rcases lt_or_gt_of_ne h2' with h4 | h4
    · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith), indicator_of_notMem]
      · ring
      · rw [mem_uIoc]; rintro (⟨h5, -⟩ | ⟨h5, -⟩) <;> linarith
    · rw [Real.sign_of_neg (by linarith), Real.sign_of_pos (by linarith), indicator_of_mem]
      · ring
      · rw [mem_uIoc]; exact Or.inr ⟨h4, h3.le⟩
    · rw [Real.sign_of_pos (by linarith), Real.sign_of_neg (by linarith), indicator_of_mem]
      · ring
      · rw [mem_uIoc]; exact Or.inl ⟨h3, h4.le⟩
    · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith), indicator_of_notMem]
      · ring
      · rw [mem_uIoc]; rintro (⟨-, h5⟩ | ⟨-, h5⟩) <;> linarith
  rw [integral_congr_ae e, integral_indicator measurableSet_uIoc, setIntegral_const, measureReal_def, Real.volume_uIoc,
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, abs_sub_comm, mul_comm]

/-- The energy of a stack of sheets. -/
theorem signMass_energy {r : ℝ → ℝ} (hr₀ : ∀ z, 0 ≤ r z) (hr : Integrable r) {Z₀ : ℝ} (hs : ∀ z, Z₀ ≤ |z| → r z = 0) :
    Integrable (fun z => (∫ z', r z') ^ 2 - signMass r z ^ 2) ∧
      ∫ z, ((∫ z', r z') ^ 2 - signMass r z ^ 2) = 2 * ∫ z, ∫ z', r z * r z' * |z - z'| := by
  let T : ℝ → ℝ × ℝ → ℝ := fun z p => r p.1 * r p.2 * (1 - Real.sign (z - p.1) * Real.sign (z - p.2))
  have hrr : Integrable (fun p : ℝ × ℝ => r p.1 * r p.2) (volume.prod volume) := hr.mul_prod hr
  have hsm : Measurable fun q : ℝ × (ℝ × ℝ) => 1 - Real.sign (q.1 - q.2.1) * Real.sign (q.1 - q.2.2) :=
    measurable_const.sub ((measurable_sign'.comp (by fun_prop)).mul (measurable_sign'.comp (by fun_prop)))
  have hb : ∀ s t : ℝ, |s| ≤ 1 → |t| ≤ 1 → |1 - s * t| ≤ 2 := by
    intro s t h1 h2
    have h3 : |s * t| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ h1 (abs_nonneg _) h2
    have h4 := abs_le.mp h3
    rw [abs_le]; constructor <;> linarith
  have hT : Integrable (Function.uncurry T) (volume.prod (volume.prod volume)) := by
    have h1 : Integrable (fun z : ℝ => (Icc (-Z₀) Z₀).indicator (fun _ => (2 : ℝ)) z) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp) (by simp))
    refine (h1.mul_prod hrr).mono' ?_ (ae_of_all _ fun q => ?_)
    · exact (hrr.aestronglyMeasurable.comp_snd).mul hsm.aestronglyMeasurable
    · obtain ⟨z, a, b⟩ := q
      simp only [Function.uncurry, T, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hr₀ _)]
      by_cases ha : r a = 0
      · simp [ha]
      by_cases hb' : r b = 0
      · simp [hb']
      have h2 : |a| < Z₀ := by by_contra h; exact ha (hs a (not_lt.mp h))
      have h3 : |b| < Z₀ := by by_contra h; exact hb' (hs b (not_lt.mp h))
      have h2' := abs_lt.mp h2
      have h3' := abs_lt.mp h3
      by_cases hz : z ∈ Icc (-Z₀) Z₀
      · rw [indicator_of_mem hz, mul_comm]
        exact mul_le_mul_of_nonneg_right (hb _ _ (abs_sign_le _) (abs_sign_le _)) (mul_nonneg (hr₀ _) (hr₀ _))
      · rw [indicator_of_notMem hz, zero_mul]
        rw [mem_Icc, not_and_or, not_le, not_le] at hz
        rcases hz with hz | hz
        · rw [Real.sign_of_neg (by linarith), Real.sign_of_neg (by linarith)]; simp
        · rw [Real.sign_of_pos (by linarith), Real.sign_of_pos (by linarith)]; simp
  have e1 : ∀ z, ∫ p, T z p ∂(volume.prod volume) = (∫ z', r z') ^ 2 - signMass r z ^ 2 := by
    intro z
    have i1 := integrable_mul_sign hr z
    have : ∀ p : ℝ × ℝ, T z p = r p.1 * r p.2 - (r p.1 * Real.sign (z - p.1)) * (r p.2 * Real.sign (z - p.2)) := fun p => by simp only [T]; ring
    simp_rw [this]
    rw [integral_sub hrr (i1.mul_prod i1), integral_prod_mul (fun a => r a) (fun a => r a),
      integral_prod_mul (fun a => r a * Real.sign (z - a)) (fun a => r a * Real.sign (z - a)), sq, sq]
    rfl
  have e2 : ∀ p : ℝ × ℝ, ∫ z, T z p = 2 * (r p.1 * r p.2 * |p.1 - p.2|) := by
    intro p
    simp only [T]
    rw [integral_const_mul, integral_sign_sign]; ring
  constructor
  · have := hT.integral_prod_left
    simp only [Function.uncurry, e1] at this
    exact this
  · have h1 := integral_integral_swap hT
    simp only [e1, e2] at h1
    have h2 := hT.integral_prod_right
    simp only [Function.uncurry, e2] at h2
    have h3 : Integrable (fun p : ℝ × ℝ => r p.1 * r p.2 * |p.1 - p.2|) (volume.prod volume) := by
      have := h2.const_mul (1 / 2)
      refine this.congr (ae_of_all _ fun p => ?_)
      simp only; ring
    rw [h1, integral_const_mul, integral_prod _ h3]

end MagneticThreshold

end
