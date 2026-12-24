/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilAPolar
public import MagneticThreshold.Proofs.FilAOmega

/-! # Steps 7 to 9: the field energy of all isolated scales -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

namespace FilA

theorem field_energy_bound (ν : Measure E2) [IsFiniteMeasure ν] {m₀ sm d B₀ : ℝ} (hm₀ : 0 < m₀) (hd : 0 < d) (hd' : d < 1 / 2)
    {s₀ : E2 → ℝ} (h : IsScale ν m₀ sm s₀) {B : E2 → E2} (hB : MemLp (fun x => B x - B₀ • ey) 2 volume) :
    ∫⁻ x, (∫⁻ s in {s | Iso ν m₀ d s₀ x s}, ENNReal.ofReal (1 / dm ν x (s / 4)) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s)) ∂ν ≤
      ENNReal.ofReal ((1 + d) / (1 - d) * (∫ x, ‖B x - B₀ • ey‖ ^ 2) +
        (1 + 1 / d) * B₀ ^ 2 * (Real.pi * ν.real univ / ((1 - d) * m₀))) := by
  have h1d : 0 < 1 - d := by linarith
  have hs0 := h.lip.continuous.measurable
  have hpos : ∀ x, 0 < s₀ x := fun x => h.sm_pos.trans_le (h.sm_le x)
  -- a measurable version of the energy density
  have hbm : AEStronglyMeasurable (fun x => B x - B₀ • ey) volume := hB.aestronglyMeasurable
  have hBm : AEStronglyMeasurable B volume := by
    have := hbm.add (aestronglyMeasurable_const (b := B₀ • ey))
    refine this.congr (ae_of_all _ fun x => ?_)
    simp
  have hae : AEMeasurable (fun y => ENNReal.ofReal (‖B y‖ ^ 2)) volume := (hBm.norm.aemeasurable.pow_const 2).ennreal_ofReal
  obtain ⟨β, hβm, hβ⟩ := hae
  -- the weight
  have hisoP := measurableSet_iso_prod ν m₀ d hs0
  let w : E2 × ℝ → ℝ≥0∞ := {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2}.indicator fun p => ENNReal.ofReal (1 / dm ν p.1 (p.2 / 4))
  have hw : Measurable w := by
    refine Measurable.indicator ?_ hisoP
    exact (((measurable_dm ν).comp (measurable_fst.prodMk (measurable_snd.div_const 4))).const_div 1).ennreal_ofReal
  let Φ : E2 × E2 → ℝ≥0∞ := fun p => w (p.1, ‖p.1 - p.2‖)
  have hΦ : Measurable Φ := hw.comp (measurable_fst.prodMk (by fun_prop))
  have hinner : ∀ x, ∫⁻ s in {s | Iso ν m₀ d s₀ x s}, ENNReal.ofReal (1 / dm ν x (s / 4)) *
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s) = ∫⁻ y, Φ (x, y) * β y := by
    intro x
    have hfm : Measurable fun y => Φ (x, y) * β y := (hΦ.comp measurable_prodMk_left).mul hβm
    rw [lintegral_pol_iterated x hfm, ← lintegral_indicator (measurableSet_iso ν m₀ d s₀ x), ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    have hp := ae_pol x hβ
    rw [ae_restrict_iff' measurableSet_Ioi] at hp
    filter_upwards [hp] with s hs
    by_cases hsp : s ∈ Ioi (0 : ℝ)
    swap
    · rw [indicator_of_notMem hsp, indicator_of_notMem]
      intro hi
      exact hsp ((hpos x).trans hi.1)
    have hsp' : 0 < s := hsp
    rw [indicator_of_mem hsp]
    have hPhi : ∀ θ, Φ (x, x + pol s θ) = w (x, s) := by
      intro θ
      simp only [Φ]
      rw [sub_add_cancel_left, norm_neg, norm_pol hsp'.le]
    have hint : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal s * (Φ (x, x + pol s θ) * β (x + pol s θ)) =
        w (x, s) * ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (‖B (x + pol s θ)‖ ^ 2 * s) := by
      have hmp : Measurable fun θ : ℝ => β (x + pol s θ) := by
        refine hβm.comp (Continuous.measurable ?_)
        unfold pol; fun_prop
      rw [← lintegral_const_mul'']
      · refine lintegral_congr_ae ?_
        filter_upwards [hs hsp] with θ hθ
        rw [hPhi, ← hθ, ENNReal.ofReal_mul (by positivity)]
        ring
      · refine AEMeasurable.congr (hmp.mul_const (ENNReal.ofReal s)).aemeasurable ?_
        filter_upwards [hs hsp] with θ hθ
        rw [← hθ, ENNReal.ofReal_mul (by positivity)]
    rw [hint]
    by_cases hi : Iso ν m₀ d s₀ x s
    · have hi' : s ∈ {s | Iso ν m₀ d s₀ x s} := hi
      have hi2 : (x, s) ∈ {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2} := hi
      rw [indicator_of_mem hi']
      simp only [w]
      rw [indicator_of_mem hi2]
    · have hi' : s ∉ {s | Iso ν m₀ d s₀ x s} := hi
      have hi2 : (x, s) ∉ {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2} := hi
      rw [indicator_of_notMem hi']
      simp only [w]
      rw [indicator_of_notMem hi2, zero_mul]
  simp_rw [hinner]
  have hswap : ∫⁻ x, (∫⁻ y, Φ (x, y) * β y) ∂ν = ∫⁻ y, (∫⁻ x, Φ (x, y) ∂ν) * β y := by
    have hm2 : Measurable (Function.uncurry fun x y => Φ (x, y) * β y) := hΦ.mul (hβm.comp measurable_snd)
    rw [lintegral_lintegral_swap (f := fun x y => Φ (x, y) * β y) hm2.aemeasurable]
    refine lintegral_congr fun y => ?_
    exact lintegral_mul_const _ (hΦ.comp measurable_prodMk_right)
  have hω : ∀ y, ∫⁻ x, Φ (x, y) ∂ν ≤ ENNReal.ofReal (1 / (1 - d)) := by
    intro y
    refine le_trans (le_of_eq ?_) (omega_bound ν hm₀ hd hd' h y)
    rw [← lintegral_indicator (measurableSet_centres ν m₀ d hs0 y)]
    rfl
  have hωint : ∫⁻ y, ∫⁻ x, Φ (x, y) ∂ν ≤ ENNReal.ofReal (Real.pi * ν.real univ / ((1 - d) * m₀)) := by
    have hm2 : Measurable (Function.uncurry fun (y x : E2) => Φ (x, y)) := hΦ.comp measurable_swap
    rw [lintegral_lintegral_swap (f := fun (y x : E2) => Φ (x, y)) hm2.aemeasurable]
    have hx : ∀ x, ∫⁻ y, Φ (x, y) ≤ ENNReal.ofReal (1 / ((1 - d) * m₀)) * ENNReal.ofReal Real.pi := by
      intro x
      have hle : ∀ y, Φ (x, y) ≤ (Metric.ball x 1).indicator (fun _ => ENNReal.ofReal (1 / ((1 - d) * m₀))) y := by
        intro y
        simp only [Φ, w]
        by_cases hi : Iso ν m₀ d s₀ x ‖x - y‖
        · have hi2 : (x, ‖x - y‖) ∈ {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2} := hi
          have hy : y ∈ Metric.ball x 1 := by
            rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact hi.2.1
          rw [indicator_of_mem hi2, indicator_of_mem hy]
          exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) (Iso.mass_small h hi).le)
        · have hi2 : (x, ‖x - y‖) ∉ {p : E2 × ℝ | Iso ν m₀ d s₀ p.1 p.2} := hi
          rw [indicator_of_notMem hi2]; exact zero_le
      refine (lintegral_mono hle).trans ?_
      rw [lintegral_indicator_const Metric.isOpen_ball.measurableSet, EuclideanSpace.volume_ball_fin_two]
      simp [ENNReal.ofReal]
    refine (lintegral_mono hx).trans (le_of_eq ?_)
    rw [lintegral_const, ← ofReal_measureReal (μ := ν) (s := univ), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by have := Real.pi_pos; positivity)]
    congr 1
    field_simp
  rw [hswap]
  -- `|B|² ≤ (1 + d) |b|² + (1 + 1/d) B₀²`
  have hey : ‖ey‖ = 1 := by simp [ey]
  have hptw : ∀ᵐ y, (∫⁻ x, Φ (x, y) ∂ν) * β y ≤ ENNReal.ofReal ((1 + d) / (1 - d)) * ENNReal.ofReal (‖B y - B₀ • ey‖ ^ 2) +
      ENNReal.ofReal ((1 + 1 / d) * B₀ ^ 2) * ∫⁻ x, Φ (x, y) ∂ν := by
    filter_upwards [hβ] with y hy
    rw [← hy]
    have h1 : ‖B y‖ ^ 2 ≤ (1 + d) * ‖B y - B₀ • ey‖ ^ 2 + (1 + 1 / d) * B₀ ^ 2 := by
      have h2 : ‖B y‖ ≤ ‖B y - B₀ • ey‖ + |B₀| := by
        have h3 := norm_add_le (B y - B₀ • ey) (B₀ • ey)
        rwa [sub_add_cancel, norm_smul, hey, mul_one, Real.norm_eq_abs] at h3
      have h4 := norm_nonneg (B y)
      set u := ‖B y - B₀ • ey‖
      have h5 : ‖B y‖ ^ 2 ≤ (u + |B₀|) ^ 2 := by gcongr
      have h6 : 2 * (u * |B₀|) ≤ d * u ^ 2 + 1 / d * |B₀| ^ 2 := by
        have h7 := sq_nonneg (d * u - |B₀|)
        have h8 : d * u ^ 2 + 1 / d * |B₀| ^ 2 - 2 * (u * |B₀|) = (d * u - |B₀|) ^ 2 / d := by field_simp; ring
        have h9 : 0 ≤ (d * u - |B₀|) ^ 2 / d := by positivity
        linarith
      have h10 : |B₀| ^ 2 = B₀ ^ 2 := sq_abs _
      have h11 : (u + |B₀|) ^ 2 = u ^ 2 + 2 * (u * |B₀|) + B₀ ^ 2 := by rw [← h10]; ring
      have h12 : (1 + d) * u ^ 2 + (1 + 1 / d) * B₀ ^ 2 = u ^ 2 + d * u ^ 2 + B₀ ^ 2 + 1 / d * B₀ ^ 2 := by ring
      rw [h10] at h6
      rw [h11] at h5
      rw [h12]
      linarith
    calc (∫⁻ x, Φ (x, y) ∂ν) * ENNReal.ofReal (‖B y‖ ^ 2)
        ≤ (∫⁻ x, Φ (x, y) ∂ν) * (ENNReal.ofReal (1 + d) * ENNReal.ofReal (‖B y - B₀ • ey‖ ^ 2) + ENNReal.ofReal ((1 + 1 / d) * B₀ ^ 2)) := by
          gcongr
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal h1
      _ = (∫⁻ x, Φ (x, y) ∂ν) * (ENNReal.ofReal (1 + d) * ENNReal.ofReal (‖B y - B₀ • ey‖ ^ 2)) +
          ENNReal.ofReal ((1 + 1 / d) * B₀ ^ 2) * ∫⁻ x, Φ (x, y) ∂ν := by ring
      _ ≤ ENNReal.ofReal (1 / (1 - d)) * (ENNReal.ofReal (1 + d) * ENNReal.ofReal (‖B y - B₀ • ey‖ ^ 2)) +
          ENNReal.ofReal ((1 + 1 / d) * B₀ ^ 2) * ∫⁻ x, Φ (x, y) ∂ν := by gcongr; exact hω y
      _ = _ := by
          have h13 : 1 / (1 - d) * (1 + d) = (1 + d) / (1 - d) := by ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), h13]
  refine (lintegral_mono_ae hptw).trans ?_
  have hωm : Measurable fun y => ∫⁻ x, Φ (x, y) ∂ν := (hΦ.comp measurable_swap).lintegral_prod_right'
  rw [lintegral_add_right _ (hωm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hb2 : Integrable fun x => ‖B x - B₀ • ey‖ ^ 2 := by
    have := hB.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa using this
  rw [← ofReal_integral_eq_lintegral_ofReal hb2 (ae_of_all _ fun x => by positivity)]
  have hI0 : 0 ≤ ∫ x, ‖B x - B₀ • ey‖ ^ 2 := integral_nonneg fun x => by positivity
  have hpi := Real.pi_pos
  have hM : 0 ≤ ν.real univ := measureReal_nonneg
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (p := (1 + d) / (1 - d)) (by positivity),
    ENNReal.ofReal_mul (p := (1 + 1 / d) * B₀ ^ 2) (q := Real.pi * ν.real univ / ((1 - d) * m₀)) (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_right hωint _)

end FilA

end MagneticThreshold

end
