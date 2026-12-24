/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Isothermal gas under an outer pressure -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem prove_isothermal {c Pe : ℝ} (hc : 0 < c) (hPe : 0 < Pe) {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ)
    (hlog : Integrable fun x => ρ x * Real.log (ρ x / (Pe / c ^ 2))) (hV : volume {x | 0 < ρ x} < ⊤) :
    c ^ 2 * (∫ x, ρ x) * Real.log ((∫ x, ρ x) / (Pe / c ^ 2 * volume.real {x | 0 < ρ x})) + Pe * volume.real {x | 0 < ρ x} ≤
        c ^ 2 * (∫ x, ρ x * Real.log (ρ x / (Pe / c ^ 2))) + Pe * volume.real {x | 0 < ρ x} ∧
      c ^ 2 * (∫ x, ρ x) ≤
        c ^ 2 * (∫ x, ρ x) * Real.log ((∫ x, ρ x) / (Pe / c ^ 2 * volume.real {x | 0 < ρ x})) + Pe * volume.real {x | 0 < ρ x} := by
  set ρe : ℝ := Pe / c ^ 2
  set A : Set E3 := {x | 0 < ρ x}
  set V : ℝ := volume.real A
  set M : ℝ := ∫ x, ρ x
  have hM_nonneg : 0 ≤ M := integral_nonneg hρ₀
  rcases eq_or_lt_of_le hM_nonneg with hM0 | hM_pos
  · have hM_eq : M = 0 := hM0.symm
    have hρ_ae0 : ρ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hρ₀ hρ).mp hM_eq
    have hlog_eq : ∫ x, ρ x * Real.log (ρ x / ρe) = 0 := by
      have hae : (fun x => ρ x * Real.log (ρ x / ρe)) =ᵐ[volume] fun _ => (0 : ℝ) :=
        hρ_ae0.mono fun x hx => by
          change ρ x * Real.log (ρ x / ρe) = 0
          simp [hx]
      exact (integral_congr_ae hae).trans (integral_zero E3 ℝ)
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    rw [hM_eq, hlog_eq]
    constructor
    · simp only [mul_zero, zero_mul, zero_add]
      exact le_rfl
    · simp only [mul_zero, zero_mul, zero_add]
      exact mul_nonneg hPe.le hV_nonneg
  · have hρe_pos : 0 < ρe := div_pos hPe (sq_pos_of_pos hc)
    have hA_ne0 : volume A ≠ 0 := by
      intro hA0
      have hae : ∀ᵐ x, ¬ (0 < ρ x) := by
        rw [ae_iff]
        simpa only [not_not] using hA0
      have hρ_ae0 : ρ =ᵐ[volume] fun _ => (0 : ℝ) :=
        hae.mono fun x hx => le_antisymm (not_lt.mp hx) (hρ₀ x)
      have hM0 : M = 0 := by
        change ∫ x, ρ x = 0
        exact (integral_congr_ae hρ_ae0).trans (integral_zero E3 ℝ)
      linarith
    have hV_pos : 0 < V := by
      change 0 < (volume A).toReal
      exact ENNReal.toReal_pos hA_ne0 hV.ne
    have hρeV_pos : 0 < ρe * V := mul_pos hρe_pos hV_pos
    constructor
    · set a : ℝ := M / (ρe * V)
      have ha_pos : 0 < a := div_pos hM_pos hρeV_pos
      have hρea : ρe * a = M / V := by
        dsimp only [a]
        field_simp <;> ring
      have htangent : ∀ {t : ℝ}, 0 ≤ t → t * Real.log a + t - a ≤ t * Real.log t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · simp only [zero_mul, zero_add, zero_sub]
          linarith
        · have h1 : Real.log (a / t) ≤ a / t - 1 :=
            Real.log_le_sub_one_of_pos (div_pos ha_pos ht_pos)
          rw [Real.log_div ha_pos.ne' ht_pos.ne'] at h1
          have h2 : t * (Real.log a - Real.log t) ≤ t * (a / t - 1) :=
            mul_le_mul_of_nonneg_left h1 ht_pos.le
          have h3 : t * (a / t - 1) = a - t := by
            field_simp <;> ring
          linarith
      have hptwise : ∀ x, ρ x * Real.log a + ρ x - M / V ≤ ρ x * Real.log (ρ x / ρe) := by
        intro x
        have ht := htangent (div_nonneg (hρ₀ x) hρe_pos.le)
        have hmul := mul_le_mul_of_nonneg_left ht hρe_pos.le
        have hcanc : ρe * (ρ x / ρe) = ρ x := by
          field_simp <;> ring
        have hL : ρe * (ρ x / ρe * Real.log a + ρ x / ρe - a) = ρ x * Real.log a + ρ x - M / V := by
          rw [mul_sub, mul_add, ← mul_assoc, hcanc, hρea]
        have hR : ρe * (ρ x / ρe * Real.log (ρ x / ρe)) = ρ x * Real.log (ρ x / ρe) := by
          rw [← mul_assoc, hcanc]
        linarith
      have hρ_am : AEMeasurable ρ volume := hρ.aestronglyMeasurable.aemeasurable
      let ρ' : E3 → ℝ := hρ_am.mk ρ
      have hρ'_meas : Measurable ρ' := hρ_am.measurable_mk
      have hρ_ae : ρ =ᵐ[volume] ρ' := hρ_am.ae_eq_mk
      let A' : Set E3 := {x | 0 < ρ' x}
      have hA'_meas : MeasurableSet A' := hρ'_meas measurableSet_Ioi
      have hAA' : A =ᵐ[volume] A' :=
        hρ_ae.mono fun x hx => by
          change (0 < ρ x) = (0 < ρ' x)
          rw [hx]
      have h_int_ρ : ∫ x in A, ρ x = M := by
        rw [Measure.restrict_congr_set hAA', ← integral_indicator hA'_meas]
        change ∫ x, A'.indicator ρ x = ∫ x, ρ x
        apply integral_congr_ae
        filter_upwards [hρ_ae] with x hx
        by_cases hmem : x ∈ A'
        · simp [Set.indicator_apply, hmem]
        · have hle : ρ' x ≤ 0 := not_lt.mp (show ¬ (0 < ρ' x) from hmem)
          have h0 : ρ x = 0 := by linarith [hρ₀ x]
          simp [Set.indicator_apply, hmem, h0]
      have h_int_log : ∫ x in A, ρ x * Real.log (ρ x / ρe) = ∫ x, ρ x * Real.log (ρ x / ρe) := by
        rw [Measure.restrict_congr_set hAA', ← integral_indicator hA'_meas]
        apply integral_congr_ae
        filter_upwards [hρ_ae] with x hx
        by_cases hmem : x ∈ A'
        · simp [Set.indicator_apply, hmem]
        · have hle : ρ' x ≤ 0 := not_lt.mp (show ¬ (0 < ρ' x) from hmem)
          have h0 : ρ x = 0 := by linarith [hρ₀ x]
          simp [Set.indicator_apply, hmem, h0]
      haveI : IsFiniteMeasure (volume.restrict A) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hV⟩
      have h_int_const : ∫ _ in A, (M / V) = M := by
        rw [setIntegral_const, smul_eq_mul]
        change V * (M / V) = M
        field_simp <;> ring
      have hρA : IntegrableOn ρ A volume := hρ.integrableOn
      have hρlogA : IntegrableOn (fun x => ρ x * Real.log a) A volume :=
        hρA.mul_const (Real.log a)
      have hsumA : IntegrableOn (fun x => ρ x * Real.log a + ρ x) A volume :=
        hρlogA.add hρA
      have hconstA : IntegrableOn (fun _ : E3 => M / V) A volume :=
        integrable_const (M / V)
      have hLHS_int : IntegrableOn (fun x => ρ x * Real.log a + ρ x - M / V) A volume :=
        hsumA.sub hconstA
      have h_step : M * Real.log a ≤ ∫ x, ρ x * Real.log (ρ x / ρe) := by
        calc M * Real.log a
            = M * Real.log a + M - M := by ring
          _ = (∫ x in A, ρ x) * Real.log a + (∫ x in A, ρ x) - ∫ _ in A, (M / V) := by
              rw [h_int_ρ, h_int_const]
          _ = (∫ x in A, ρ x * Real.log a) + (∫ x in A, ρ x) - ∫ _ in A, (M / V) := by
              rw [integral_mul_const]
          _ = (∫ x in A, (ρ x * Real.log a + ρ x)) - ∫ _ in A, (M / V) := by
              rw [integral_add hρlogA hρA]
          _ = ∫ x in A, (ρ x * Real.log a + ρ x - M / V) :=
              (integral_sub hsumA hconstA).symm
          _ ≤ ∫ x in A, ρ x * Real.log (ρ x / ρe) :=
              integral_mono hLHS_int hlog.integrableOn hptwise
          _ = ∫ x, ρ x * Real.log (ρ x / ρe) := h_int_log
      have hmul : c ^ 2 * (M * Real.log a) ≤ c ^ 2 * (∫ x, ρ x * Real.log (ρ x / ρe)) :=
        mul_le_mul_of_nonneg_left h_step (sq_nonneg c)
      linarith [mul_assoc (c ^ 2) M (Real.log a)]
    · have hv : 0 < ρe * V / M := div_pos hρeV_pos hM_pos
      have hlog_v : Real.log (ρe * V / M) ≤ ρe * V / M - 1 :=
        Real.log_le_sub_one_of_pos hv
      have hlog_inv : Real.log (ρe * V / M) = -Real.log (M / (ρe * V)) := by
        rw [Real.log_div hρeV_pos.ne' hM_pos.ne', Real.log_div hM_pos.ne' hρeV_pos.ne']
        ring
      have h1 : 1 ≤ Real.log (M / (ρe * V)) + ρe * V / M := by linarith
      have h2 : c ^ 2 * M * 1 ≤ c ^ 2 * M * (Real.log (M / (ρe * V)) + ρe * V / M) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg c) hM_pos.le)
      have h3 : c ^ 2 * M * (ρe * V / M) = Pe * V := by
        dsimp only [ρe]
        field_simp <;> ring
      rw [mul_one, mul_add, h3] at h2
      exact h2

/-- The constant of Theorem 2. -/
theorem prove_outerConst_eq {G lam B₀ M : ℝ} (hG : 0 < G) (hlam : 0 < lam) (hB₀ : 0 < B₀) (hM : 0 < M) :
    outerConst G lam B₀ M = 2 * G * M ^ 2 / √(2 * √G * M / (lam * B₀)) ∧
      Real.pi * √(2 * √G * M / (lam * B₀)) ^ 2 * B₀ = M / (lam * muCrit G) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrtG : 0 < √G := Real.sqrt_pos.mpr hG
  have hq : 0 < 2 * √G * M / (lam * B₀) :=
    div_pos (mul_pos (mul_pos (by norm_num) hsqrtG) hM) (mul_pos hlam hB₀)
  constructor
  · unfold outerConst
    have hLHS : 0 ≤ √(2 * lam) * G ^ (3 / 4 : ℝ) * √B₀ * M ^ (3 / 2 : ℝ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hG.le _))
        (Real.sqrt_nonneg _)) (Real.rpow_nonneg hM.le _)
    have hRHS : 0 ≤ 2 * G * M ^ 2 / √(2 * √G * M / (lam * B₀)) :=
      div_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq hLHS, ← Real.sqrt_sq hRHS]
    congr 1
    have hG_half : G ^ (1 / 2 : ℝ) = √G := by
      rw [← Real.sqrt_sq (Real.rpow_nonneg hG.le _), sq, ← Real.rpow_add hG,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
    have hG_pow : (G ^ (3 / 4 : ℝ)) ^ 2 = G * √G := by
      calc (G ^ (3 / 4 : ℝ)) ^ 2
          = G ^ (3 / 4 : ℝ) * G ^ (3 / 4 : ℝ) := sq _
        _ = G ^ ((3 / 4 : ℝ) + 3 / 4) := (Real.rpow_add hG _ _).symm
        _ = G ^ ((1 : ℝ) + 1 / 2) := by congr 1; norm_num
        _ = G ^ (1 : ℝ) * G ^ (1 / 2 : ℝ) := Real.rpow_add hG _ _
        _ = G * √G := by rw [Real.rpow_one, hG_half]
    have hM_pow : (M ^ (3 / 2 : ℝ)) ^ 2 = M ^ 3 := by
      calc (M ^ (3 / 2 : ℝ)) ^ 2
          = M ^ (3 / 2 : ℝ) * M ^ (3 / 2 : ℝ) := sq _
        _ = M ^ ((3 / 2 : ℝ) + 3 / 2) := (Real.rpow_add hM _ _).symm
        _ = M ^ ((1 : ℝ) + (1 + 1)) := by congr 1; norm_num
        _ = M ^ (1 : ℝ) * (M ^ (1 : ℝ) * M ^ (1 : ℝ)) := by
            rw [Real.rpow_add hM, Real.rpow_add hM]
        _ = M ^ 3 := by rw [Real.rpow_one]; ring
    have hGG : √G ^ 2 = G := Real.sq_sqrt hG.le
    rw [mul_pow, mul_pow, mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt hB₀.le, Real.sq_sqrt hq.le,
      hG_pow, hM_pow]
    calc 2 * lam * (G * √G) * B₀ * M ^ 3
        = 4 * G * √G ^ 2 * M ^ 4 * lam * B₀ / (2 * √G * M) := by
            field_simp <;> ring
      _ = 4 * G * G * M ^ 4 * lam * B₀ / (2 * √G * M) := by rw [hGG]
      _ = (2 * G * M ^ 2) ^ 2 / (2 * √G * M / (lam * B₀)) := by
            field_simp <;> ring
  · unfold muCrit
    rw [Real.sq_sqrt hq.le]
    field_simp <;> ring

/-- The condition of Theorem 7 on a bundle, solved for the mass per length. -/
theorem prove_bundle_condition_iff {G cs l m : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hm : 0 < m) :
    G * m ^ 2 < l ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * m ↔
      m < cs ^ 2 / G * (1 + √(1 + G * l ^ 2 / (4 * Real.pi ^ 2 * cs ^ 4))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set D : ℝ := 1 + G * l ^ 2 / (4 * Real.pi ^ 2 * cs ^ 4)
  have hD_ge : 1 ≤ D := by
    dsimp only [D]
    exact le_add_of_nonneg_right (by positivity)
  have hr1 : 1 ≤ √D := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hD_ge
  have hr_sq : √D ^ 2 = D := Real.sq_sqrt (by linarith)
  have ha_pos : 0 < cs ^ 2 / G := div_pos (sq_pos_of_pos hcs) hG
  have hpos2 : 0 < m - cs ^ 2 / G * (1 - √D) := by
    have hle : cs ^ 2 / G * (1 - √D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ha_pos.le (by linarith)
    linarith
  have hident : G * m ^ 2 - (l ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * m) =
      G * (m - cs ^ 2 / G * (1 + √D)) * (m - cs ^ 2 / G * (1 - √D)) := by
    have h1 : G * (m - cs ^ 2 / G * (1 + √D)) * (m - cs ^ 2 / G * (1 - √D)) =
        G * m ^ 2 - 2 * cs ^ 2 * m + cs ^ 4 / G * (1 - √D ^ 2) := by
      field_simp <;> ring
    rw [h1, hr_sq]
    dsimp only [D]
    field_simp <;> ring
  constructor
  · intro h
    by_contra hle
    have h0 : 0 ≤ m - cs ^ 2 / G * (1 + √D) := sub_nonneg.mpr (not_lt.mp hle)
    have hnonneg : 0 ≤ G * (m - cs ^ 2 / G * (1 + √D)) * (m - cs ^ 2 / G * (1 - √D)) :=
      mul_nonneg (mul_nonneg hG.le h0) hpos2.le
    linarith [hident]
  · intro h
    have h0 : m - cs ^ 2 / G * (1 + √D) < 0 := sub_neg.mpr h
    have hneg : G * (m - cs ^ 2 / G * (1 + √D)) * (m - cs ^ 2 / G * (1 - √D)) < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hG h0) hpos2
    linarith [hident]

end MagneticThreshold

end
