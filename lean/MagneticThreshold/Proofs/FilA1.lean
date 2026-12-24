/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.FilACore

/-! # Theorem 7 (a) -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem diagonal_null : ∀ᵐ p : E2 × E2 ∂(volume.prod volume), p.1 ≠ p.2 := by
  have h : MeasurableSet {p : E2 × E2 | p.1 ≠ p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
  rw [Measure.ae_prod_iff_ae_ae h]
  refine ae_of_all _ fun x => ?_
  have : ∀ᵐ y : E2, y ≠ x := by simp [ae_iff]
  filter_upwards [this] with y hy using hy.symm

/-- Other units change the energy only by a constant. -/
theorem energy_units {G cs Pe ρs ls B₀ : ℝ} (hρs : 0 < ρs) (hls : 0 < ls) {μ : ℝ → ℝ} (hμ : Integrable μ)
    {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) :
    filamentEnergy G cs Pe ρs ls B₀ ρ B = filamentEnergy G cs Pe 1 1 B₀ ρ B -
      (cs ^ 2 * ((∫ s, μ s) * Real.log ρs) + G * ((∫ s, μ s) ^ 2 * Real.log ls)) := by
  have hM := total_mass hμ h
  have h1 : ∫ x, ρ x * Real.log (ρ x / ρs) = (∫ x, ρ x * Real.log (ρ x)) - (∫ s, μ s) * Real.log ρs := by
    rw [← hM, ← integral_mul_const, ← integral_sub h.thermal (h.integrable.mul_const _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show ρ x * Real.log (ρ x / ρs) = ρ x * Real.log (ρ x) - ρ x * Real.log ρs
    rcases (h.nonneg x).eq_or_lt with h0 | h0
    · simp [← h0]
    · rw [Real.log_div h0.ne' hρs.ne']; ring
  have h2 : ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log (‖p.1 - p.2‖ / ls) ∂(volume.prod volume) =
      (∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) - (∫ s, μ s) ^ 2 * Real.log ls := by
    have h3 : ∫ p : E2 × E2, ρ p.1 * ρ p.2 ∂(volume.prod volume) = (∫ s, μ s) ^ 2 := by
      rw [integral_prod_mul, hM]; ring
    rw [← h3, ← integral_mul_const, ← integral_sub h.gravity ((h.integrable.mul_prod h.integrable).mul_const _)]
    refine integral_congr_ae ?_
    filter_upwards [diagonal_null] with p hp
    rw [Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hp)) hls.ne']; ring
  simp only [filamentEnergy, div_one]
  rw [h1, h2]
  ring

end FilA

/-- Theorem 7 (a). If every bundle that carries mass lies strictly below the critical mass per length, the energy is bounded below. If
the kinetic energy plus `F` stays below a constant, then for every `η > 0` there is a radius `r` such that at no time a disk of the radius `r`
holds the mass `η c_s² / G` per length. -/
theorem prove_filament_a {G cs Pe ρs ls B₀ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 < Pe) (hρs : 0 < ρs) (hls : 0 < ls)
    (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) (hadm : IsAdmissibleLoad μ)
    (hbundle : ∀ p q : ℝ, p < q → 0 < bundleMass μ p q →
      G * bundleMass μ p q ^ 2 < (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q) :
    (∃ C : ℝ, ∀ ρ B X Y, IsFilament B₀ μ ρ B X Y → C ≤ filamentEnergy G cs Pe ρs ls B₀ ρ B) ∧
    ∀ (I : Set ℝ) (ρ : ℝ → E2 → ℝ) (B X Y : ℝ → E2 → E2) (K : ℝ → ℝ) (E : ℝ), (∀ t ∈ I, 0 ≤ K t) →
      (∀ t ∈ I, IsFilament B₀ μ (ρ t) (B t) (X t) (Y t)) → (∀ t ∈ I, K t + filamentEnergy G cs Pe ρs ls B₀ (ρ t) (B t) ≤ E) →
      ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧ ∀ t ∈ I, ∀ x : E2, ∫ y in Metric.closedBall x r, ρ t y < η * cs ^ 2 / G := by
  constructor
  · obtain ⟨κ, C, hκ, hcore⟩ := FilA.filament_core (B₀ := B₀) hG hcs hPe hμ₀ hμ hbundle one_pos le_rfl
    refine ⟨-C - (cs ^ 2 * ((∫ s, μ s) * Real.log ρs) + G * ((∫ s, μ s) ^ 2 * Real.log ls)), fun ρ B X Y h => ?_⟩
    obtain ⟨Λ, hΛ, hE, -⟩ := hcore ρ B X Y h
    rw [FilA.energy_units hρs hls hμ h]
    have : 0 ≤ κ * Λ := by positivity
    linarith
  · intro I ρ B X Y K E hK h hE η hη
    have hη' : 0 < min η 1 / 2 := by have := lt_min hη one_pos; linarith
    have hη1 : min η 1 / 2 ≤ 1 := by have := min_le_right η 1; linarith
    have hη2 : min η 1 / 2 < η := by have := min_le_left η 1; linarith
    obtain ⟨κ, C, hκ, hcore⟩ := FilA.filament_core (B₀ := B₀) hG hcs hPe hμ₀ hμ hbundle hη' hη1
    set c := cs ^ 2 * ((∫ s, μ s) * Real.log ρs) + G * ((∫ s, μ s) ^ 2 * Real.log ls) with hc
    refine ⟨Real.exp (-((E + c + C) / κ)) / 2, by positivity, fun t ht x => ?_⟩
    obtain ⟨Λ, hΛ, hF, hb⟩ := hcore _ _ _ _ (h t ht)
    have h1 := hE t ht
    rw [FilA.energy_units hρs hls hμ (h t ht)] at h1
    have h2 := hK t ht
    have h3 : Λ ≤ (E + c + C) / κ := by rw [le_div_iff₀ hκ]; linarith
    have h4 : Real.exp (-((E + c + C) / κ)) ≤ Real.exp (-Λ) := Real.exp_le_exp.2 (by linarith)
    have h5 := Real.exp_pos (-((E + c + C) / κ))
    set r := Real.exp (-((E + c + C) / κ)) / 2 with hr
    have h6 : ∫ y in Metric.closedBall x r, ρ t y ≤ ∫ y in Metric.ball x (3 / 2 * r), ρ t y := by
      refine setIntegral_mono_set (h t ht).integrable.integrableOn (ae_of_all _ (h t ht).nonneg) ?_
      exact (Metric.closedBall_subset_ball (by linarith)).eventuallyLE
    refine (h6.trans (hb x _ (by linarith))).trans_lt ?_
    gcongr

end MagneticThreshold

end
