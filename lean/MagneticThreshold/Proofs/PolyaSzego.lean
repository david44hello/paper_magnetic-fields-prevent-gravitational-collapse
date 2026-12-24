/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.PolarVol
public import MagneticThreshold.Proofs.PolarEnergy
public import MagneticThreshold.Proofs.ClassMin

/-! # The theorem of Pólya and Szegő -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The theorem of Pólya and Szegő for Lipschitz functions with compact support. -/
theorem polyaSzego : PolyaSzego := by
  rintro f ⟨K, hK⟩ hc hf₀
  obtain ⟨r₀, hr₀⟩ := hc.isCompact.isBounded.subset_closedBall (0 : E3)
  let r : ℝ := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hs : ∀ x, r < ‖x‖ → f x = 0 := by
    intro x hx
    by_contra hne
    have h1 := hr₀ (subset_tsupport f hne)
    rw [mem_closedBall_zero_iff] at h1
    exact absurd hx (not_lt.2 (h1.trans (le_max_left _ _)))
  obtain ⟨g, hg, hmin⟩ := exists_closest (D := ∫ x, ‖fderiv ℝ f x‖ ^ 2) hr ⟨hK, hf₀, hs, fun _ _ => rfl, le_rfl⟩
  have hdec : ∀ x y, ‖x‖ < ‖y‖ → g y ≤ g x := by
    intro x y hxy
    by_contra hcon
    push Not at hcon
    obtain ⟨n, c, hn, hc₀, hx, hswap⟩ := exists_planeRefl_swap hxy
    have hcl : InClass f K r (∫ x, ‖fderiv ℝ f x‖ ^ 2) (polarize n c g) :=
      ⟨polarize_lipschitz hn c hg.lip, polarize_nonneg hg.nonneg, polarize_supp hn hc₀.le hg.nonneg hr hg.supp,
        fun s hs₀ => (volume_polarize hn c hg.lip.continuous s).trans (hg.vol s hs₀), (energy_polarize hn c hg.lip hg.supp).trans hg.energy⟩
    exact absurd (hmin _ hcl) (not_le.2 (moment_polarize hn hc₀ hg.lip hg.nonneg hr hg.supp hx (by rwa [hswap])))
  refine ⟨g, ⟨hg.lip.continuous.measurable, hg.nonneg, ?_, hg.vol⟩, ⟨K, hg.lip⟩, hg.energy⟩
  intro x y hx hxy
  rcases hxy.lt_or_eq with h | h
  · exact hdec x y h
  · have hlim : Tendsto (fun s : ℝ => g (s • x)) (𝓝[<] 1) (𝓝 (g x)) := by
      have h1 : Continuous fun s : ℝ => g (s • x) := hg.lip.continuous.comp (by fun_prop)
      have h2 := (h1.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using h2
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs₁
    refine hdec _ _ ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₁.1, ← h]
    exact mul_lt_of_lt_one_left hx hs₁.2

end MagneticThreshold

end
