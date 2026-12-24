/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.WeakLimit

/-! # Weak limits -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- If there is a loading function, one of them has the least possible supremum. -/
theorem prove_bestLoad_attained {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : LocallyIntegrable ρ) {B : E3 → E3} (hB : LocallyIntegrable B)
    (h : ∃ h, IsLoading G ρ B h) : ∃ h, IsLoading G ρ B h ∧ eLpNorm h ∞ volume = ENNReal.ofReal (√G) * bestLoad G ρ B := by
  let N : ℝ≥0∞ := ⨅ h : {h : E3 → ℝ // IsLoading G ρ B h}, eLpNorm h.1 ∞ volume
  obtain ⟨h₀, hh₀⟩ := h
  have hNle : ∀ h, IsLoading G ρ B h → N ≤ eLpNorm h ∞ volume := fun h hh => iInf_le (fun h : {h : E3 → ℝ // IsLoading G ρ B h} => eLpNorm h.1 ∞ volume) ⟨h, hh⟩
  have hNtop : N ≠ ⊤ := ((hNle h₀ hh₀).trans_lt hh₀.bounded.eLpNorm_lt_top).ne
  let K : ℕ → Set (E3 → ℝ) := fun n => {h | IsLoading G ρ B h ∧ ∀ᵐ x, |h x| ≤ N.toReal + 1 / ((n : ℝ) + 1)}
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hne : ∀ n, (K n).Nonempty := by
    intro n
    have hlt : N < ENNReal.ofReal (N.toReal + 1 / ((n : ℝ) + 1)) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt hNtop]
      linarith [hpos n]
    obtain ⟨⟨h, hh⟩, hlt'⟩ := iInf_lt_iff.1 hlt
    refine ⟨h, hh, ?_⟩
    rw [eLpNorm_exponent_top hh.bounded.aestronglyMeasurable] at hlt'
    filter_upwards [ae_le_eLpNormEssSup (f := h) (μ := volume)] with x hx
    have h1 := hx.trans hlt'.le
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff (by have := hpos n; positivity)] at h1
    exact h1
  have hanti : Antitone K := by
    intro n m hnm h hh
    refine ⟨hh.1, hh.2.mono fun x hx => hx.trans ?_⟩
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hmid : ∀ n, ∀ f ∈ K n, ∀ g ∈ K n, (fun x => (1 / 2 : ℝ) • (f x + g x)) ∈ K n := by
    intro n f hf g hg
    refine ⟨⟨(hf.1.bounded.add hg.1.bounded).const_smul (1 / 2 : ℝ), ?_⟩, ?_⟩
    · have h1 := hf.1.div_eq.mid hg.1.div_eq
      convert h1 using 2 with x x
      · simp only [smul_eq_mul]
        module
      · ring
    · filter_upwards [hf.2, hg.2] with x h1 h2
      rw [smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have := abs_add_le (f x) (g x)
      linarith
  have hK : ∀ n, ∀ f ∈ K n, AEStronglyMeasurable f volume ∧ ∀ᵐ x, ‖f x‖ ≤ N.toReal + 1 := by
    intro n f hf
    refine ⟨hf.1.bounded.aestronglyMeasurable, hf.2.mono fun x hx => hx.trans ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    linarith
  obtain ⟨f, g, hfK, hgm, hlim⟩ := exists_ae_limit_of_midpoint hne hanti hmid hK
  have hgb : ∀ᵐ x, |g x| ≤ N.toReal := by
    filter_upwards [hlim, ae_all_iff.2 fun n => (hfK n).2] with x hx hx'
    refine le_of_tendsto_of_tendsto hx.abs ?_ (Eventually.of_forall hx')
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hgL : IsLoading G ρ B g := by
    refine ⟨memLp_top_of_bound hgm N.toReal hgb, ?_⟩
    have hρ4 : LocallyIntegrable fun x => 4 * Real.pi * G * ρ x := hρ.smul (4 * Real.pi * G)
    refine HasWeakDiv.of_ae_tendsto (F := fun n x => f n x • B x) (f := fun _ x => 4 * Real.pi * G * ρ x) (b := fun x => (N.toReal + 1) * ‖B x‖)
      (c := fun x => ‖4 * Real.pi * G * ρ x‖) (fun n => (hfK n).1.div_eq) ((hB.mono hB.aestronglyMeasurable.norm (ae_of_all _ fun x => by simp)).smul (N.toReal + 1)) (hρ4.mono hρ4.aestronglyMeasurable.norm (ae_of_all _ fun x => by simp)) (fun n => ?_)
      (fun n => ae_of_all _ fun x => le_rfl) ?_ (ae_of_all _ fun x => tendsto_const_nhds)
    · filter_upwards [(hK n _ (hfK n)).2] with x hx
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    · filter_upwards [hlim] with x hx
      exact hx.smul_const _
  refine ⟨g, hgL, ?_⟩
  have hG' : ENNReal.ofReal √G ≠ 0 := by simpa using hG
  have h1 : ENNReal.ofReal √G * bestLoad G ρ B = N := ENNReal.mul_div_cancel hG' ENNReal.ofReal_ne_top
  rw [h1]
  refine le_antisymm ?_ (hNle g hgL)
  rw [eLpNorm_exponent_top hgm, ← ENNReal.ofReal_toReal hNtop]
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [hgb] with x hx
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal hx

/-- Section 4, irregular motions. If densities keep a bound for the mass in every ball and converge weakly to a measure, the measure has the same bound. -/
theorem prove_mass_bound_weak_limit {C : ℝ} {ρ : ℕ → E3 → ℝ} (hρ : ∀ n, IsDensity (ρ n))
    (hC : ∀ n, ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ n y ≤ C * √R) {ν : Measure E3} [IsLocallyFiniteMeasure ν]
    (hlim : ∀ φ : E3 → ℝ, Continuous φ → HasCompactSupport φ → Tendsto (fun n => ∫ x, ρ n x * φ x) atTop (𝓝 (∫ x, φ x ∂ν))) :
    ∀ (x : E3) (R : ℝ), 0 < R → ν.real (Metric.closedBall x R) ≤ C * √R := by
  intro x R hR
  have hstep : ∀ δ : ℝ, 0 < δ → ν.real (Metric.closedBall x R) ≤ C * √(R + δ) := by
    intro δ hδ
    let φ : E3 → ℝ := fun y => max 0 (min 1 ((R + δ - dist y x) / δ))
    have hφc : Continuous φ := by fun_prop
    have hφ₀ : ∀ y, 0 ≤ φ y := fun y => le_max_left _ _
    have hφ₁ : ∀ y, φ y ≤ 1 := fun y => max_le zero_le_one (min_le_left _ _)
    have hφout : ∀ y, y ∉ Metric.closedBall x (R + δ) → φ y = 0 := by
      intro y hy
      rw [Metric.mem_closedBall, not_le] at hy
      refine max_eq_left ((min_le_right _ _).trans ?_)
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hφin : ∀ y ∈ Metric.closedBall x R, φ y = 1 := by
      intro y hy
      rw [Metric.mem_closedBall] at hy
      have h1 : 1 ≤ (R + δ - dist y x) / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      simp [φ, h1]
    have hφs : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall x (R + δ)) hφout
    have hφi : Integrable φ ν := hφc.integrable_of_hasCompactSupport hφs
    have h1 : ν.real (Metric.closedBall x R) ≤ ∫ y, φ y ∂ν := by
      rw [← integral_indicator_one Metric.isClosed_closedBall.measurableSet]
      refine integral_mono_of_nonneg (ae_of_all _ fun y => indicator_nonneg (fun _ _ => zero_le_one) y) hφi (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ Metric.closedBall x R
      · simp [hy, hφin y hy]
      · simpa [hy] using hφ₀ y
    refine h1.trans (le_of_tendsto (hlim φ hφc hφs) (Eventually.of_forall fun n => ?_))
    refine le_trans ?_ (hC n x (R + δ) (by linarith))
    rw [← integral_indicator Metric.isClosed_closedBall.measurableSet]
    refine integral_mono_of_nonneg (ae_of_all _ fun y => mul_nonneg ((hρ n).nonneg y) (hφ₀ y)) ((hρ n).integrable.indicator Metric.isClosed_closedBall.measurableSet)
      (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ Metric.closedBall x (R + δ)
    · simp only [indicator_of_mem hy]
      exact mul_le_of_le_one_right ((hρ n).nonneg y) (hφ₁ y)
    · simp [hy, hφout y hy]
  have hlim' : Tendsto (fun δ : ℝ => C * √(R + δ)) (𝓝[>] 0) (𝓝 (C * √(R + 0))) :=
    ((by fun_prop : Continuous fun δ : ℝ => C * √(R + δ)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at hlim'
  exact ge_of_tendsto hlim' (eventually_nhdsWithin_of_forall hstep)


end MagneticThreshold

end
