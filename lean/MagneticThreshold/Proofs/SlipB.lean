/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Slip
public import MagneticThreshold.Proofs.ExcessFormula

/-! # Theorem 10 (b), complete -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The gas that has moved. If the gas `ρA` of a star consists of a part `ρs` that loads no line above `λ₁ μ_c` (the gas that is still on its first line)
and the rest `ρm`, the mass of the rest is at least the excess mass. -/
theorem prove_excessMass_le_moved {G lam₁ : ℝ} (hG : 0 < G) (hlam : 0 < lam₁) {B : E3 → E3} (hB : IsRegularField B) {Ψ : ℝ → E3 → E3} (hΨ : IsFlow B Ψ)
    {ρs ρm : E3 → ℝ} (hs : IsDensity ρs) (hm : IsDensity ρm) (hload : ∀ᵐ x, massPerFlux ρs Ψ x ≤ ENNReal.ofReal (lam₁ * muCrit G)) :
    excessMass G lam₁ (fun x => ρs x + ρm x) B ≤ ∫ x, ρm x := by
  have hmu : 0 < muCrit G := by
    unfold muCrit
    positivity
  have hess : essSup (massPerFlux ρs Ψ) volume ≤ ENNReal.ofReal (lam₁ * muCrit G) := essSup_le_of_ae_le _ hload
  obtain ⟨h, hh, -, hb, -⟩ := (prove_lemma_loading hG hB hΨ hs.nonneg hs.integrable).2.2 (hess.trans_lt ENNReal.ofReal_lt_top)
  have hlight : IsLightPart G lam₁ (fun x => ρs x + ρm x) B ρs := by
    refine ⟨hs.integrable.aestronglyMeasurable, fun x => ⟨hs.nonneg x, le_add_of_nonneg_right (hm.nonneg x)⟩, h, hh, ?_⟩
    filter_upwards [hb, hload] with x h1 h2
    have h3 : ENNReal.ofReal |h x| ≤ ENNReal.ofReal (2 * Real.pi * G * (lam₁ * muCrit G)) := by
      rw [ENNReal.ofReal_mul (by positivity)]
      exact h1.trans (mul_le_mul_right h2 _)
    have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
    refine h4.trans (le_of_eq ?_)
    have h5 : √G ≠ 0 := (Real.sqrt_pos.2 hG).ne'
    have h6 := Real.mul_self_sqrt hG.le
    unfold muCrit
    field_simp
    nlinarith
  refine csInf_le ⟨0, ?_⟩ ⟨ρs, hlight, ?_⟩
  · rintro m ⟨ρ₁, hl, rfl⟩
    exact integral_nonneg fun x => sub_nonneg.2 (hl.2.1 x).2
  · exact integral_congr_ae (ae_of_all _ fun x => by simp)

/-- Every density has a rearrangement around a centre, and for every mass `m` up to the whole there is a ball around the centre, or the whole space, that holds
the innermost mass `m` of it. -/
theorem prove_exists_innermost {ρ : E3 → ℝ} (hρ : IsDensity ρ) :
    ∃ σ, IsRearrangement ρ σ ∧ ∀ m : ℝ, 0 ≤ m → m ≤ ∫ x, ρ x →
      ∃ S : Set E3, (S = univ ∨ ∃ R₂ : ℝ, 0 ≤ R₂ ∧ S = Metric.closedBall 0 R₂) ∧ ∫ x in S, σ x = m := by
  obtain ⟨σ, hσ⟩ := exists_rearrangement hρ.nonneg hρ.integrable
  refine ⟨σ, hσ, fun m hm₀ hm => ?_⟩
  have hσi : Integrable σ := (hσ.isDensity hρ).integrable
  have htot : ∫ x, σ x = ∫ x, ρ x := hσ.integral_eq hρ
  rcases hm.eq_or_lt with rfl | hlt
  · exact ⟨univ, Or.inl rfl, by rw [setIntegral_univ, htot]⟩
  let f : ℝ → ℝ := fun r => ∫ x in Metric.closedBall (0 : E3) r, σ x
  have hind : ∀ r, f r = ∫ x, (Metric.closedBall (0 : E3) r).indicator σ x := fun r => (integral_indicator Metric.isClosed_closedBall.measurableSet).symm
  have hcont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro r₀
    have h1 : f = fun r => ∫ x, (Metric.closedBall (0 : E3) r).indicator σ x := funext hind
    rw [h1]
    change Tendsto (fun r => ∫ x, (Metric.closedBall (0 : E3) r).indicator σ x) (𝓝 r₀) (𝓝 (∫ x, (Metric.closedBall (0 : E3) r₀).indicator σ x))
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖σ x‖)
      (Eventually.of_forall fun r => (hσi.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet))
      (Eventually.of_forall fun r => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) hσi.norm ?_
    have hsph : ∀ᵐ x : E3, x ∉ Metric.sphere (0 : E3) r₀ := measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 r₀)
    filter_upwards [hsph] with x hx
    rw [mem_sphere_zero_iff_norm] at hx
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [lt_mem_nhds h] with r hr
      rw [indicator_of_mem (by simpa using h.le), indicator_of_mem (by simpa using hr.le)]
    · filter_upwards [gt_mem_nhds h] with r hr
      rw [indicator_of_notMem (by simpa using h), indicator_of_notMem (by simpa using hr)]
  have h0 : f 0 = 0 := by
    simp only [f, Metric.closedBall_zero]
    simp
  have hlim : Tendsto f atTop (𝓝 (∫ x, σ x)) := by
    have h1 : f = fun r => ∫ x, (Metric.closedBall (0 : E3) r).indicator σ x := funext hind
    rw [h1]
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun x => ‖σ x‖)
      (Eventually.of_forall fun r => (hσi.aestronglyMeasurable.indicator Metric.isClosed_closedBall.measurableSet))
      (Eventually.of_forall fun r => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) hσi.norm (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖x‖] with r hr
    rw [indicator_of_mem (by simpa using hr)]
  rw [htot] at hlim
  obtain ⟨r₁, hr₁, hr₁'⟩ := ((hlim.eventually (lt_mem_nhds hlt)).and (eventually_ge_atTop 0)).exists
  obtain ⟨R, hR, hfR⟩ := intermediate_value_Icc hr₁' hcont.continuousOn ⟨h0.le.trans hm₀, hr₁.le⟩
  exact ⟨Metric.closedBall 0 R, Or.inr ⟨R, hR.1, rfl⟩, hfR⟩


theorem prove_theorem_slip_b {G E₀ B₀ lam₁ w K U Q : ℝ} (hG : 0 < G) (hB₀ : 0 ≤ B₀) (hlam₁ : 0 < lam₁) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1)
    {ρ ρA σ : E3 → ℝ} {Bext b : E3 → E3} (hρ : IsDensity ρ) (hρA : IsDensity ρA) (hle : ∀ x, ρA x ≤ ρ x)
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hE : K + U + magEnergy b + gravEnergy G ρ ≤ E₀ + Q) (hw : w * |gravEnergy G ρA| ≤ K + U - Q)
    (hσ : IsRearrangement ρA σ) {S : Set E3}
    (hS : S = univ ∨ ∃ R₂ : ℝ, 0 ≤ R₂ ∧ S = Metric.closedBall 0 R₂) (hM₂ : ∫ x in S, σ x = excessMass G lam₁ ρA fun x => Bext x + b x) :
    (1 - lam₁ * √(1 - w)) * √|gravEnergy G ρA| ≤
      √|gravEnergy G (S.indicator σ)| +
        √(lam₁ ^ 2 * max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 + outerConst G lam₁ B₀ (∫ x, ρA x)) := by
  rcases hS with rfl | ⟨R₂, hR₂, rfl⟩
  · rw [indicator_univ]
    have h1 : √|gravEnergy G ρA| ≤ √|gravEnergy G σ| := Real.sqrt_le_sqrt (gravEnergy_le_of_rearrangement hG hρA hσ)
    have h2 : 0 ≤ lam₁ * √(1 - w) * √|gravEnergy G ρA| := by positivity
    have h3 : 0 ≤ √(lam₁ ^ 2 * max (E₀ + (|gravEnergy G ρ| - |gravEnergy G ρA|)) 0 + outerConst G lam₁ B₀ (∫ x, ρA x)) := Real.sqrt_nonneg _
    linarith [h1, h2, h3, sub_mul 1 (lam₁ * √(1 - w)) √|gravEnergy G ρA|]
  · exact prove_slip_b hG hB₀ hlam₁ hw₀ hw₁ hρA hmeas hext hb hE hw hσ hR₂ hM₂


end MagneticThreshold

end
