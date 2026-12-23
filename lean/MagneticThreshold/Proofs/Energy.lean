/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.DirichletCut
public import MagneticThreshold.Proofs.GravDirichlet

/-! # Pairings and the gravitational energy -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private theorem ofReal_norm_eq_enorm_aux {E : Type*} [NormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  first
  | simp
  | (rw [← coe_nnnorm, ENNReal.ofReal_coe_nnreal]; simp)

private theorem eLpNorm_eq_ofReal_rpow {E : Type*} [NormedAddCommGroup E] {f : E3 → E} {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hpT : p ≠ ⊤) (hf : MemLp f p volume) :
    eLpNorm f p volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ p.toReal) ^ (1 / p.toReal)) := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hpT
  have hint : Integrable (fun x => ‖f x‖ ^ p.toReal) volume := hf.integrable_norm_rpow hp0 hpT
  have h1 : eLpNorm f p volume = (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
    simp [eLpNorm, eLpNorm', hp0, hpT, hf.aestronglyMeasurable, one_div]
  have h2 : (∫⁻ x, ‖f x‖ₑ ^ p.toReal) = ENNReal.ofReal (∫ x, ‖f x‖ ^ p.toReal) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (norm_nonneg _) _)]
    refine lintegral_congr fun x => ?_
    rw [← ofReal_norm_eq_enorm_aux]
    exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le
  rw [h1, h2, ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

theorem gravField_memLp (G : ℝ) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) : MemLp (gravField G ρ) 2 volume := by
  exact ((grav_dirichlet G hρ₁ hρ).memLp
    (grav_integrable G hρ₁).2.2.1.aestronglyMeasurable.neg
    (grav_integrable G hρ₁).2.2.2.aestronglyMeasurable).2

/-- The field against the gradient of a limit of test functions. -/
theorem grav_pairing (G : ℝ) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) {v : E3 → ℝ} {V : E3 → E3}
    (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume) (h₂ : AEStronglyMeasurable V volume) :
    Integrable (fun x => ρ x * v x) ∧ ∫ x, ⟪gravField G ρ x, V x⟫ = 4 * Real.pi * G * ∫ x, ρ x * v x := by
  have hint1 : Integrable (fun x => -(4 * Real.pi * 1) * ρ x * v x) :=
    (hv.integral_eq h₁ h₂ (gravField_memLp 1 hρ₁ hρ) (hρ.const_mul _) (gravField_weakDiv 1 hρ₁)).2.1
  have hint : Integrable (fun x => ρ x * v x) := by
    have hc : -(4 * Real.pi * 1 : ℝ) ≠ 0 := neg_ne_zero.mpr (ne_of_gt (by positivity))
    refine (hint1.const_mul (-(4 * Real.pi * 1))⁻¹).congr (Filter.Eventually.of_forall fun x => ?_)
    calc (-(4 * Real.pi * 1))⁻¹ * (-(4 * Real.pi * 1) * ρ x * v x)
        = ((-(4 * Real.pi * 1))⁻¹ * -(4 * Real.pi * 1)) * (ρ x * v x) := by ring
      _ = ρ x * v x := by rw [inv_mul_cancel₀ hc, one_mul]
  refine ⟨hint, ?_⟩
  have heq := (hv.integral_eq h₁ h₂ (gravField_memLp G hρ₁ hρ) (hρ.const_mul _) (gravField_weakDiv G hρ₁)).2.2
  have hrew : (fun x => -(4 * Real.pi * G) * ρ x * v x) = fun x => -(4 * Real.pi * G) * (ρ x * v x) := by
    ext x; ring
  rw [heq, hrew, integral_const_mul]
  ring

/-- The energy of the field is `4 π G` times the integral of the density against minus the potential. -/
theorem grav_energy_pairing (G : ℝ) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) :
    Integrable (fun x => ρ x * gravPotential G ρ x) ∧
      ∫ x, ‖gravField G ρ x‖ ^ 2 = 4 * Real.pi * G * ∫ x, ρ x * -gravPotential G ρ x := by
  have h := grav_pairing G hρ₁ hρ (grav_dirichlet G hρ₁ hρ)
    (grav_integrable G hρ₁).2.2.1.aestronglyMeasurable.neg
    (grav_integrable G hρ₁).2.2.2.aestronglyMeasurable
  refine ⟨h.1.neg.congr (Filter.Eventually.of_forall fun x => by simp only [Pi.neg_apply]; ring), ?_⟩
  have hnorm : (fun x => ‖gravField G ρ x‖ ^ 2) = fun x => ⟪gravField G ρ x, gravField G ρ x⟫ := by
    ext x; exact (real_inner_self_eq_norm_sq _).symm
  rw [hnorm]
  exact h.2

/-- The field of a density is orthogonal to every square integrable field without divergence. -/
theorem grav_orthogonal (G : ℝ) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) {F : E3 → E3} (hF : MemLp F 2 volume)
    (hdiv : HasWeakDiv F 0) : ∫ x, ⟪gravField G ρ x, F x⟫ = 0 := by
  have h := ((grav_dirichlet G hρ₁ hρ).integral_eq
    (grav_integrable G hρ₁).2.2.1.aestronglyMeasurable.neg
    (grav_integrable G hρ₁).2.2.2.aestronglyMeasurable hF MemLp.zero hdiv).2.2
  have hcomm : (fun x => ⟪gravField G ρ x, F x⟫) = fun x => ⟪F x, gravField G ρ x⟫ := by
    ext x; exact real_inner_comm _ _
  rw [hcomm, h]
  simp

theorem abs_gravEnergy {G : ℝ} (hG : 0 < G) (ρ : E3 → ℝ) : |gravEnergy G ρ| = 1 / (8 * Real.pi * G) * ∫ x, ‖gravField G ρ x‖ ^ 2 := by
  unfold gravEnergy
  rw [neg_mul, abs_neg]
  exact abs_of_nonneg (mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg _))

/-- A lower bound for the energy by a trial potential. -/
theorem gravEnergy_trial {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ₁ : Integrable ρ) (hρ : MemLp ρ (6 / 5) volume) {v : E3 → ℝ} {V : E3 → E3}
    (hv : HasDirichletGrad v V) (h₁ : AEStronglyMeasurable v volume) (h₂ : AEStronglyMeasurable V volume) :
    (∫ x, ρ x * v x) - 1 / (8 * Real.pi * G) * (∫ x, ‖V x‖ ^ 2) ≤ |gravEnergy G ρ| := by
  have hg : MemLp (gravField G ρ) 2 volume := gravField_memLp G hρ₁ hρ
  have hV : MemLp V 2 volume := (hv.memLp h₁ h₂).2
  have hpair : ∫ x, ⟪gravField G ρ x, V x⟫ = 4 * Real.pi * G * ∫ x, ρ x * v x := (grav_pairing G hρ₁ hρ hv h₁ h₂).2
  have hgi : Integrable fun x => ‖gravField G ρ x‖ ^ 2 := hg.norm.integrable_sq
  have hVi : Integrable fun x => ‖V x‖ ^ 2 := hV.norm.integrable_sq
  have hin : Integrable fun x => ⟪gravField G ρ x, V x⟫ := by
    have h2 : Integrable fun x => ‖gravField G ρ x‖ * ‖V x‖ := hg.norm.integrable_mul hV.norm
    exact h2.mono' (hg.aestronglyMeasurable.inner hV.aestronglyMeasurable) (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have h0 : 0 ≤ ∫ x, ‖gravField G ρ x - V x‖ ^ 2 := integral_nonneg fun x => by positivity
  have h1 : ∫ x, ‖gravField G ρ x - V x‖ ^ 2 = (∫ x, ‖gravField G ρ x‖ ^ 2) - 2 * (∫ x, ⟪gravField G ρ x, V x⟫) + ∫ x, ‖V x‖ ^ 2 := by
    have h2 : ∀ x, ‖gravField G ρ x - V x‖ ^ 2 = (‖gravField G ρ x‖ ^ 2 - 2 * ⟪gravField G ρ x, V x⟫) + ‖V x‖ ^ 2 := fun x => norm_sub_sq_real _ _
    simp_rw [h2]
    have h3 : Integrable fun x => ‖gravField G ρ x‖ ^ 2 - 2 * ⟪gravField G ρ x, V x⟫ := hgi.sub (hin.const_mul 2)
    rw [integral_add h3 hVi, integral_sub hgi (hin.const_mul 2), integral_const_mul]
  rw [abs_gravEnergy hG]
  rw [h1, hpair] at h0
  have hc : 0 < 1 / (8 * Real.pi * G) := by positivity
  have h3 := mul_nonneg hc.le h0
  have h4 : 1 / (8 * Real.pi * G) * ((∫ x, ‖gravField G ρ x‖ ^ 2) - 2 * (4 * Real.pi * G * ∫ x, ρ x * v x) + ∫ x, ‖V x‖ ^ 2) =
      1 / (8 * Real.pi * G) * (∫ x, ‖gravField G ρ x‖ ^ 2) - (∫ x, ρ x * v x) + 1 / (8 * Real.pi * G) * ∫ x, ‖V x‖ ^ 2 := by
    have := Real.pi_pos
    field_simp
    ring
  rw [h4] at h3
  linarith

/-- The square root of the energy is subadditive. -/
theorem sqrt_gravEnergy_add {G : ℝ} (hG : 0 < G) {ρ₁ ρ₂ : E3 → ℝ} (h₁ : Integrable ρ₁) (h₁' : MemLp ρ₁ (6 / 5) volume)
    (h₂ : Integrable ρ₂) (h₂' : MemLp ρ₂ (6 / 5) volume) :
    √|gravEnergy G fun x => ρ₁ x + ρ₂ x| ≤ √|gravEnergy G ρ₁| + √|gravEnergy G ρ₂| := by
  rw [abs_gravEnergy hG, abs_gravEnergy hG, abs_gravEnergy hG]
  have hc0 : 0 ≤ 1 / (8 * Real.pi * G) := by positivity
  rw [Real.sqrt_mul hc0, Real.sqrt_mul hc0, Real.sqrt_mul hc0, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  set g₁ : E3 → E3 := gravField G ρ₁
  set g₂ : E3 → E3 := gravField G ρ₂
  set g₁₂ : E3 → E3 := gravField G fun x => ρ₁ x + ρ₂ x
  have hg₁ : MemLp g₁ 2 volume := gravField_memLp G h₁ h₁'
  have hg₂ : MemLp g₂ 2 volume := gravField_memLp G h₂ h₂'
  have hg₁2 : Integrable (fun x => ‖g₁ x‖ ^ 2) := hg₁.norm.integrable_sq
  have hg₂2 : Integrable (fun x => ‖g₂ x‖ ^ 2) := hg₂.norm.integrable_sq
  have hg₁g₂ : Integrable (fun x => ⟪g₁ x, g₂ x⟫) :=
    ((grav_dirichlet G h₂ h₂').integral_eq
      (grav_integrable G h₂).2.2.1.aestronglyMeasurable.neg
      (grav_integrable G h₂).2.2.2.aestronglyMeasurable
      hg₁ (h₁'.const_mul _) (gravField_weakDiv G h₁)).1
  set a : ℝ := ∫ x, ‖g₁ x‖ ^ 2
  set b : ℝ := ∫ x, ⟪g₁ x, g₂ x⟫
  set c : ℝ := ∫ x, ‖g₂ x‖ ^ 2
  have ha : 0 ≤ a := integral_nonneg fun x => sq_nonneg _
  have hc : 0 ≤ c := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    intro t
    have h0 : 0 ≤ ∫ x, ‖t • g₁ x - g₂ x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
    have hpt : (fun x => ‖t • g₁ x - g₂ x‖ ^ 2) = fun x => t ^ 2 * ‖g₁ x‖ ^ 2 - (2 * t) * ⟪g₁ x, g₂ x⟫ + ‖g₂ x‖ ^ 2 := by
      ext x
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
      ring
    have hsub : Integrable (fun x => t ^ 2 * ‖g₁ x‖ ^ 2 - (2 * t) * ⟪g₁ x, g₂ x⟫) :=
      (hg₁2.const_mul (t ^ 2)).sub (hg₁g₂.const_mul (2 * t))
    rw [hpt, integral_add hsub hg₂2,
      integral_sub (hg₁2.const_mul (t ^ 2)) (hg₁g₂.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hcs_sq : b ^ 2 ≤ a * c := by
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        by_contra hb
        have h := hquad ((|c| + 1) / (2 * b))
        rw [ha0, mul_zero, zero_sub] at h
        have hmul : 2 * ((|c| + 1) / (2 * b)) * b = |c| + 1 := by
          calc 2 * ((|c| + 1) / (2 * b)) * b = ((|c| + 1) / (2 * b)) * (2 * b) := by ring
            _ = |c| + 1 := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hb)
        rw [hmul] at h
        linarith [le_abs_self c]
      rw [ha0, hb0]
      norm_num
    · have h := hquad (b / a)
      have h1 : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
        have hba : (b / a) * a = b := div_mul_cancel₀ b ha0
        calc a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c)
            = ((b / a) * a) ^ 2 - 2 * ((b / a) * a) * b + a * c := by ring
          _ = b ^ 2 - 2 * b * b + a * c := by rw [hba]
          _ = a * c - b ^ 2 := by ring
      have h2 : 0 ≤ a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) := mul_nonneg ha h
      linarith
  have hcs : b ≤ √a * √c := by
    rw [← Real.sqrt_mul ha]
    calc b ≤ |b| := le_abs_self b
      _ = √(b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ ≤ √(a * c) := Real.sqrt_le_sqrt hcs_sq
  have hadd_int : ∫ x, ‖g₁₂ x‖ ^ 2 = ∫ x, ‖g₁ x + g₂ x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [gravField_add G h₁ h₂] with x hx
    dsimp only [g₁₂, g₁, g₂]
    rw [hx]
  have hsum_int : ∫ x, ‖g₁ x + g₂ x‖ ^ 2 = a + 2 * b + c := by
    have hpt : (fun x => ‖g₁ x + g₂ x‖ ^ 2) = fun x => ‖g₁ x‖ ^ 2 + 2 * ⟪g₁ x, g₂ x⟫ + ‖g₂ x‖ ^ 2 := by
      ext x; exact norm_add_sq_real (g₁ x) (g₂ x)
    have hadd : Integrable (fun x => ‖g₁ x‖ ^ 2 + 2 * ⟪g₁ x, g₂ x⟫) := hg₁2.add (hg₁g₂.const_mul 2)
    rw [hpt, integral_add hadd hg₂2, integral_add hg₁2 (hg₁g₂.const_mul 2), integral_const_mul]
  have hle : ∫ x, ‖g₁₂ x‖ ^ 2 ≤ (√a + √c) ^ 2 := by
    have hsq : (√a + √c) ^ 2 = a + 2 * (√a * √c) + c := by
      calc (√a + √c) ^ 2 = √a ^ 2 + 2 * (√a * √c) + √c ^ 2 := by ring
        _ = a + 2 * (√a * √c) + c := by rw [Real.sq_sqrt ha, Real.sq_sqrt hc]
    linarith
  calc √(∫ x, ‖g₁₂ x‖ ^ 2) ≤ √((√a + √c) ^ 2) := Real.sqrt_le_sqrt hle
    _ = √a + √c := Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- A bound of Hardy, Littlewood and Sobolev for the energy, with some constant. -/
theorem gravEnergy_le_const : ∃ C : ℝ, 0 < C ∧ ∀ (G : ℝ) (ρ : E3 → ℝ), 0 < G → Integrable ρ → MemLp ρ (6 / 5) volume →
    |gravEnergy G ρ| ≤ C * G * (∫ x, |ρ x| ^ (6 / 5 : ℝ)) ^ (5 / 3 : ℝ) := by
  obtain ⟨Cs, hCs⟩ := dirichlet_sobolev
  refine ⟨2 * Real.pi * ((Cs : ℝ) + 1) ^ 2, by positivity, ?_⟩
  intro G ρ hG hρ₁ hρ
  set u : E3 → ℝ := fun x => -gravPotential G ρ x
  set g : E3 → E3 := gravField G ρ
  have hu_dir : HasDirichletGrad u g := grav_dirichlet G hρ₁ hρ
  have hu_meas : AEStronglyMeasurable u volume := (grav_integrable G hρ₁).2.2.1.aestronglyMeasurable.neg
  have hg_meas : AEStronglyMeasurable g volume := (grav_integrable G hρ₁).2.2.2.aestronglyMeasurable
  have hu_lp : MemLp u 6 volume := (hu_dir.memLp hu_meas hg_meas).1
  have hg_lp : MemLp g 2 volume := (hu_dir.memLp hu_meas hg_meas).2
  have hp0 : (6 / 5 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.mpr ⟨by simp, by simp⟩
  have hpT : (6 / 5 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by simp) (by simp)
  have hp_toReal : (6 / 5 : ℝ≥0∞).toReal = 6 / 5 := by rw [ENNReal.toReal_div]; simp
  have h6_toReal : (6 : ℝ≥0∞).toReal = 6 := by simp
  have h2_toReal : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hρ_int : Integrable (fun x => |ρ x| ^ (6 / 5 : ℝ)) volume := by
    simpa [Real.norm_eq_abs, hp_toReal] using hρ.integrable_norm_rpow hp0 hpT
  have hu_int : Integrable (fun x => |u x| ^ (6 : ℝ)) volume := by
    simpa [Real.norm_eq_abs, h6_toReal] using hu_lp.integrable_norm_rpow (by simp) (by simp)
  have hρu_int : Integrable (fun x => ρ x * u x) volume :=
    (grav_pairing G hρ₁ hρ hu_dir hu_meas hg_meas).1
  set Iρ : ℝ := ∫ x, |ρ x| ^ (6 / 5 : ℝ)
  set Iu : ℝ := ∫ x, |u x| ^ (6 : ℝ)
  set Ig : ℝ := ∫ x, ‖g x‖ ^ 2
  have hIρ_nn : 0 ≤ Iρ := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun x => sq_nonneg _
  set A : ℝ := Iρ ^ (5 / 6 : ℝ)
  set B : ℝ := Iu ^ (1 / 6 : ℝ)
  set D : ℝ := √Ig
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hIρ_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hIu_nn _
  have hD_nn : 0 ≤ D := Real.sqrt_nonneg _
  have hBD : B ≤ (Cs : ℝ) * D := by
    have hsob : eLpNorm u 6 volume ≤ (Cs : ℝ≥0∞) * eLpNorm g 2 volume := hCs u g hu_dir hu_meas hg_meas
    have heu : eLpNorm u 6 volume = ENNReal.ofReal B := by
      have h := eLpNorm_eq_ofReal_rpow (by simp) (by simp) hu_lp
      rw [h6_toReal] at h
      simp_rw [Real.norm_eq_abs] at h
      exact h
    have heg : eLpNorm g 2 volume = ENNReal.ofReal D := by
      have h := eLpNorm_eq_ofReal_rpow (by simp) (by simp) hg_lp
      rw [h2_toReal] at h
      simp_rw [Real.rpow_two] at h
      rw [← Real.sqrt_eq_rpow] at h
      exact h
    rw [heu, heg, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul Cs.coe_nonneg] at hsob
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg Cs.coe_nonneg hD_nn)).mp hsob
  have hholder : ∫ x, ρ x * u x ≤ A * B := by
    by_cases hIρ0 : Iρ = 0
    · have hae : (fun x => |ρ x| ^ (6 / 5 : ℝ)) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae
          (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hρ_int).mp hIρ0
      have hzero : ∫ x, ρ x * u x = 0 := by
        have hcongr : (fun x => ρ x * u x) =ᵐ[volume] fun _ => (0 : ℝ) := by
          filter_upwards [hae] with x hx
          have hax : |ρ x| = 0 := (Real.rpow_eq_zero (abs_nonneg _) (by norm_num)).mp hx
          simp [abs_eq_zero.mp hax]
        rw [integral_congr_ae hcongr, integral_zero]
      rw [hzero]
      exact mul_nonneg hA_nn hB_nn
    · by_cases hIu0 : Iu = 0
      · have hae : (fun x => |u x| ^ (6 : ℝ)) =ᵐ[volume] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (Filter.Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg _) _) hu_int).mp hIu0
        have hzero : ∫ x, ρ x * u x = 0 := by
          have hcongr : (fun x => ρ x * u x) =ᵐ[volume] fun _ => (0 : ℝ) := by
            filter_upwards [hae] with x hx
            have hax : |u x| = 0 := (Real.rpow_eq_zero (abs_nonneg _) (by norm_num)).mp hx
            simp [abs_eq_zero.mp hax]
          rw [integral_congr_ae hcongr, integral_zero]
        rw [hzero]
        exact mul_nonneg hA_nn hB_nn
      · have hIρ : 0 < Iρ := lt_of_le_of_ne hIρ_nn (Ne.symm hIρ0)
        have hIu : 0 < Iu := lt_of_le_of_ne hIu_nn (Ne.symm hIu0)
        have hA : 0 < A := Real.rpow_pos_of_pos hIρ _
        have hB : 0 < B := Real.rpow_pos_of_pos hIu _
        have h65 : (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 := by norm_num
        have h61 : (6 : ℝ) * (1 / 6 : ℝ) = 1 := by norm_num
        have h56 : (5 / 6 : ℝ) * (6 / 5 : ℝ) = 1 := by norm_num
        have h16 : (1 / 6 : ℝ) * (6 : ℝ) = 1 := by norm_num
        have hpt : ∀ x, ρ x * u x / (A * B) ≤ 5 / 6 * (|ρ x| ^ (6 / 5 : ℝ) / Iρ) + 1 / 6 * (|u x| ^ (6 : ℝ) / Iu) := by
          intro x
          have h1 : ρ x * u x / (A * B) ≤ (|ρ x| / A) * (|u x| / B) := by
            calc ρ x * u x / (A * B) ≤ |ρ x * u x / (A * B)| := le_abs_self _
              _ = |ρ x| * |u x| / (A * B) := by rw [abs_div, abs_mul, abs_of_pos (mul_pos hA hB)]
              _ = (|ρ x| / A) * (|u x| / B) := by ring
          have ha_nn : 0 ≤ |ρ x| / A := div_nonneg (abs_nonneg _) hA.le
          have hb_nn : 0 ≤ |u x| / B := div_nonneg (abs_nonneg _) hB.le
          have h2 : (|ρ x| / A) * (|u x| / B) ≤ 5 / 6 * (|ρ x| / A) ^ (6 / 5 : ℝ) + 1 / 6 * (|u x| / B) ^ (6 : ℝ) := by
            have hgm := Real.geom_mean_le_arith_mean2_weighted (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num : (0 : ℝ) ≤ 1 / 6)
              (Real.rpow_nonneg ha_nn (6 / 5)) (Real.rpow_nonneg hb_nn 6) (by norm_num)
            rw [← Real.rpow_mul ha_nn, ← Real.rpow_mul hb_nn, h65, h61, Real.rpow_one, Real.rpow_one] at hgm
            exact hgm
          have h3 : (|ρ x| / A) ^ (6 / 5 : ℝ) = |ρ x| ^ (6 / 5 : ℝ) / Iρ := by
            rw [Real.div_rpow (abs_nonneg _) hA.le]
            dsimp only [A]
            rw [← Real.rpow_mul hIρ.le, h56, Real.rpow_one]
          have h4 : (|u x| / B) ^ (6 : ℝ) = |u x| ^ (6 : ℝ) / Iu := by
            rw [Real.div_rpow (abs_nonneg _) hB.le]
            dsimp only [B]
            rw [← Real.rpow_mul hIu.le, h16, Real.rpow_one]
          linarith
        have hint_rhs : Integrable (fun x => 5 / 6 * (|ρ x| ^ (6 / 5 : ℝ) / Iρ) + 1 / 6 * (|u x| ^ (6 : ℝ) / Iu)) volume :=
          ((hρ_int.div_const Iρ).const_mul (5 / 6)).add ((hu_int.div_const Iu).const_mul (1 / 6))
        have hmono := integral_mono (hρu_int.div_const (A * B)) hint_rhs hpt
        have hIρ_div : (∫ x, |ρ x| ^ (6 / 5 : ℝ)) / Iρ = 1 := div_self hIρ0
        have hIu_div : (∫ x, |u x| ^ (6 : ℝ)) / Iu = 1 := div_self hIu0
        rw [integral_div, integral_add ((hρ_int.div_const Iρ).const_mul (5 / 6)) ((hu_int.div_const Iu).const_mul (1 / 6)),
          integral_const_mul, integral_const_mul, integral_div, integral_div, hIρ_div, hIu_div] at hmono
        have hdiv1 : (∫ x, ρ x * u x) / (A * B) ≤ 1 := by linarith
        exact (div_le_one (mul_pos hA hB)).mp hdiv1
  have henergy : Ig = 4 * Real.pi * G * ∫ x, ρ x * u x := (grav_energy_pairing G hρ₁ hρ).2
  have hD_sq : D ^ 2 = Ig := Real.sq_sqrt hIg_nn
  have hD_le : D ≤ 4 * Real.pi * G * (Cs : ℝ) * A := by
    have hD2 : D * D ≤ (4 * Real.pi * G * (Cs : ℝ) * A) * D := by
      have h1 : Ig ≤ 4 * Real.pi * G * (A * B) := by
        rw [henergy]
        exact mul_le_mul_of_nonneg_left hholder (by positivity)
      have h2 : A * B ≤ A * ((Cs : ℝ) * D) := mul_le_mul_of_nonneg_left hBD hA_nn
      have h3 : 4 * Real.pi * G * (A * B) ≤ 4 * Real.pi * G * (A * ((Cs : ℝ) * D)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : D * D = Ig := by rw [← sq, hD_sq]
      linarith [show 4 * Real.pi * G * (A * ((Cs : ℝ) * D)) = (4 * Real.pi * G * (Cs : ℝ) * A) * D by ring]
    by_cases hD0 : D = 0
    · rw [hD0]; positivity
    · exact le_of_mul_le_mul_right hD2 (lt_of_le_of_ne hD_nn (Ne.symm hD0))
  have hA_sq : A ^ 2 = Iρ ^ (5 / 3 : ℝ) := by
    dsimp only [A]
    rw [← Real.rpow_two, ← Real.rpow_mul hIρ_nn]
    norm_num
  have hIg_le : Ig ≤ (4 * Real.pi * G * (Cs : ℝ) * A) ^ 2 := by
    rw [← hD_sq]
    nlinarith
  rw [abs_gravEnergy hG ρ]
  have hpos : 0 < 8 * Real.pi * G := by positivity
  have hpiG : (8 * Real.pi * G) ≠ 0 := hpos.ne'
  have hstep1 : 1 / (8 * Real.pi * G) * Ig ≤ 1 / (8 * Real.pi * G) * (4 * Real.pi * G * (Cs : ℝ) * A) ^ 2 :=
    mul_le_mul_of_nonneg_left hIg_le (by positivity)
  have hstep2 : 1 / (8 * Real.pi * G) * (4 * Real.pi * G * (Cs : ℝ) * A) ^ 2 =
      2 * Real.pi * (Cs : ℝ) ^ 2 * G * Iρ ^ (5 / 3 : ℝ) := by
    rw [← hA_sq]
    have h4 : (4 * Real.pi * G * (Cs : ℝ) * A) ^ 2 = (8 * Real.pi * G) * (2 * Real.pi * (Cs : ℝ) ^ 2 * G * A ^ 2) := by ring
    rw [h4, ← mul_assoc, one_div_mul_cancel hpiG, one_mul]
  have hstep3 : 2 * Real.pi * (Cs : ℝ) ^ 2 * G * Iρ ^ (5 / 3 : ℝ) ≤
      2 * Real.pi * ((Cs : ℝ) + 1) ^ 2 * G * Iρ ^ (5 / 3 : ℝ) := by
    have hcs_sq : (Cs : ℝ) ^ 2 ≤ ((Cs : ℝ) + 1) ^ 2 := by
      have hnn : (0 : ℝ) ≤ Cs := Cs.coe_nonneg
      nlinarith
    have hcoeff : 2 * Real.pi * (Cs : ℝ) ^ 2 * G ≤ 2 * Real.pi * ((Cs : ℝ) + 1) ^ 2 * G := by
      have h2piG : 0 ≤ 2 * Real.pi * G := by positivity
      calc 2 * Real.pi * (Cs : ℝ) ^ 2 * G = (2 * Real.pi * G) * (Cs : ℝ) ^ 2 := by ring
        _ ≤ (2 * Real.pi * G) * ((Cs : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hcs_sq h2piG
        _ = 2 * Real.pi * ((Cs : ℝ) + 1) ^ 2 * G := by ring
    exact mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hIρ_nn _)
  exact (hstep1.trans_eq hstep2).trans hstep3

private theorem gravEnergy_double_aux {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    ENNReal.ofReal |gravEnergy G ρ| = ENNReal.ofReal (G / 2) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖) := by
  have habs : |gravEnergy G ρ| = G / 2 * ∫ x, ρ x * ∫ y, ρ y / ‖x - y‖ := by
    rw [abs_gravEnergy hG ρ, (grav_energy_pairing G hρ.integrable hρ.memLp).2]
    have hrew : (fun x => ρ x * -gravPotential G ρ x) = fun x => G * (ρ x * ∫ y, ρ y / ‖x - y‖) := by
      ext x; unfold gravPotential; ring
    rw [hrew, integral_const_mul]
    have hne : 4 * Real.pi * G ≠ 0 := ne_of_gt (by positivity)
    have hcoeff : 1 / (8 * Real.pi * G) * (4 * Real.pi * G * G) = G / 2 := by
      calc 1 / (8 * Real.pi * G) * (4 * Real.pi * G * G)
          = (G * (4 * Real.pi * G)) / (2 * (4 * Real.pi * G)) := by ring
        _ = G / 2 := mul_div_mul_right G 2 hne
    rw [← mul_assoc, ← mul_assoc]
    have h2 : 1 / (8 * Real.pi * G) * (4 * Real.pi * G) * G = G / 2 := by
      rw [mul_assoc, hcoeff]
    rw [h2]
  have hint_outer : Integrable (fun x => ρ x * ∫ y, ρ y / ‖x - y‖) := by
    have h := ((grav_energy_pairing G hρ.integrable hρ.memLp).1).const_mul (-G)⁻¹
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    unfold gravPotential
    have hne : -G ≠ 0 := neg_ne_zero.mpr hG.ne'
    calc (-G)⁻¹ * (ρ x * (-G * ∫ y, ρ y / ‖x - y‖))
        = ((-G)⁻¹ * -G) * (ρ x * ∫ y, ρ y / ‖x - y‖) := by ring
      _ = ρ x * ∫ y, ρ y / ‖x - y‖ := by rw [inv_mul_cancel₀ hne, one_mul]
  rw [habs, ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hint_outer
    (Filter.Eventually.of_forall fun x => mul_nonneg (hρ.nonneg x)
      (integral_nonneg fun y => div_nonneg (hρ.nonneg y) (norm_nonneg _)))]
  refine lintegral_congr_ae ?_
  filter_upwards [(grav_integrable G hρ.integrable).1] with x hx
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hx.const_mul (ρ x))
    (Filter.Eventually.of_forall fun y => mul_nonneg (hρ.nonneg x) (div_nonneg (hρ.nonneg y) (norm_nonneg _)))]
  refine lintegral_congr fun y => ?_
  rw [← mul_div_assoc]

/-- A larger density has a larger energy. -/
theorem gravEnergy_mono {G : ℝ} (hG : 0 < G) {ρ₁ ρ₂ : E3 → ℝ} (h₁ : IsDensity ρ₁) (h₂ : IsDensity ρ₂) (hle : ∀ x, ρ₁ x ≤ ρ₂ x) :
    |gravEnergy G ρ₁| ≤ |gravEnergy G ρ₂| := by
  rw [← ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [gravEnergy_double_aux hG h₁, gravEnergy_double_aux hG h₂]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  refine lintegral_mono fun x => lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
  exact div_le_div_of_nonneg_right (mul_le_mul (hle x) (hle y) (h₁.nonneg y) (h₂.nonneg x)) (norm_nonneg _)

/-- The energy as a double integral. -/
theorem gravEnergy_double {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    ENNReal.ofReal |gravEnergy G ρ| = ENNReal.ofReal (G / 2) * ∫⁻ x, ∫⁻ y, ENNReal.ofReal (ρ x * ρ y / ‖x - y‖) :=
  gravEnergy_double_aux hG hρ

end MagneticThreshold

end
