/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LipTest
public import MagneticThreshold.Proofs.WeakLimit

/-! # The Dirichlet integral of a uniform limit -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

theorem norm_gradient' (φ : E3 → ℝ) (x : E3) : ‖gradient φ x‖ = ‖fderiv ℝ φ x‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

theorem inner_gradient' (φ : E3 → ℝ) (x v : E3) : ⟪gradient φ x, v⟫ = fderiv ℝ φ x v := by
  unfold gradient
  exact InnerProductSpace.toDual_symm_apply

/-- The gradient of a Lipschitz function with compact support is square integrable. -/
theorem memLp_fderiv_lipschitz {v : E3 → ℝ} {K : ℝ≥0} (hv : LipschitzWith K v) (hs : HasCompactSupport v) : MemLp (fderiv ℝ v) 2 volume := by
  have hm : Measurable (fderiv ℝ v) := measurable_fderiv ℝ v
  have h1 : MemLp (fderiv ℝ v) ∞ volume := memLp_top_of_bound hm.aestronglyMeasurable K (ae_of_all _ fun x => norm_fderiv_le_of_lipschitz ℝ hv)
  have hsub : Function.support (fderiv ℝ v) ⊆ tsupport v := support_fderiv_subset ℝ
  haveI : IsFiniteMeasure (volume.restrict (tsupport v)) := ⟨by rw [Measure.restrict_apply_univ]; exact hs.isCompact.measure_lt_top⟩
  have h2 : MemLp ((tsupport v).indicator (fderiv ℝ v)) 2 volume :=
    (memLp_indicator_iff_restrict (isClosed_tsupport v).measurableSet.nullMeasurableSet).2 ((h1.restrict (tsupport v)).mono_exponent le_top)
  rwa [indicator_eq_self.2 hsub] at h2

/-- Integration by parts for a Lipschitz function and a test function. -/
theorem integral_fderiv_lipschitz_mul {h φ : E3 → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) (hφ : IsTest φ) (v : E3) :
    ∫ x, fderiv ℝ h x v * φ x = -∫ x, fderiv ℝ φ x v * h x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  obtain ⟨L, hL⟩ := hφ1.lipschitzWith_of_hasCompactSupport hφ.2 one_ne_zero
  have h1 := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure E3)) hh hL hφ.2 v
  have h2 : ∫ x, lineDeriv ℝ h x v * φ x = ∫ x, fderiv ℝ h x v * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hh.ae_differentiableAt (μ := (volume : Measure E3))] with x hx
    rw [hx.lineDeriv_eq_fderiv]
  have h3 : ∫ x, lineDeriv ℝ φ x (-v) * h x = -∫ x, fderiv ℝ φ x v * h x := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [(hφ1.differentiable one_ne_zero x).lineDeriv_eq_fderiv, map_neg]
    ring
  rw [← h2, h1, h3]

/-- An integral against a fixed function converges along a uniform limit. -/
theorem tendsto_integral_uniform {U : Filter ℕ} {g : ℕ → E3 → ℝ} {g' ψ : E3 → ℝ} (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hg : ∀ m, Continuous (g m)) (hg' : Continuous g') (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in U, ∀ x, |g m x - g' x| ≤ ε) :
    Tendsto (fun m => ∫ x, ψ x * g m x) U (𝓝 (∫ x, ψ x * g' x)) := by
  have hi : ∀ {k : E3 → ℝ}, Continuous k → Integrable fun x => ψ x * k x := fun hk =>
    (hψ.mul hk).integrable_of_hasCompactSupport hψs.mul_right
  have hia : Integrable fun x => |ψ x| := (hψ.integrable_of_hasCompactSupport hψs).abs
  have hI : 0 ≤ ∫ x, |ψ x| := integral_nonneg fun x => abs_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / (2 * ((∫ x, |ψ x|) + 1)) := by positivity
  filter_upwards [hlim _ hδ] with m hm
  rw [Real.dist_eq, ← integral_sub (hi (hg m)) (hi hg')]
  have h1 : |∫ x, (ψ x * g m x - ψ x * g' x)| ≤ ∫ x, |ψ x| * (ε / (2 * ((∫ x, |ψ x|) + 1))) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (hia.mul_const _) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hm x) (abs_nonneg _)
  refine h1.trans_lt ?_
  rw [integral_mul_const, mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

theorem integral_fderiv_field {h : E3 → ℝ} {K : ℝ≥0} (hh : LipschitzWith K h) {Φ : E3 → E3} (hΦ : ContDiff ℝ ∞ Φ) (hΦs : HasCompactSupport Φ) :
    ∫ x, fderiv ℝ h x (Φ x) = -∑ i : Fin 3, ∫ x, fderiv ℝ (fun y => Φ y i) x (EuclideanSpace.single i 1) * h x := by
  have hc : ∀ i : Fin 3, IsTest fun y => Φ y i := fun i =>
    ⟨(contDiff_euclidean.1 hΦ) i, hΦs.comp_left (g := fun w : E3 => w i) rfl⟩
  have h1 : ∀ x, fderiv ℝ h x (Φ x) = ∑ i : Fin 3, fderiv ℝ h x (EuclideanSpace.single i 1) * Φ x i := by
    intro x
    have h2 : Φ x = ∑ i : Fin 3, Φ x i • (EuclideanSpace.single i (1 : ℝ) : E3) := by
      ext j
      fin_cases j <;> simp [Fin.sum_univ_three]
    conv_lhs => rw [h2]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hm : Measurable (fderiv ℝ h) := measurable_fderiv ℝ h
  have hi : ∀ i : Fin 3, Integrable fun x => fderiv ℝ h x (EuclideanSpace.single i 1) * Φ x i := by
    intro i
    have h3 : Integrable fun x => Φ x i := (hc i).1.continuous.integrable_of_hasCompactSupport (hc i).2
    refine h3.bdd_mul (c := K * 1) (hm.apply_continuousLinearMap _).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    have h4 := (fderiv ℝ h x).le_opNorm (EuclideanSpace.single i 1)
    have h5 : ‖(EuclideanSpace.single i 1 : E3)‖ = 1 := by simp
    rw [h5] at h4
    exact h4.trans (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hh) zero_le_one)
  rw [integral_congr_ae (ae_of_all _ h1), integral_finset_sum _ fun i _ => hi i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => integral_fderiv_lipschitz_mul hh (hc i) _

theorem energy_le_of_uniform_limit {U : Filter ℕ} [U.NeBot] {g : ℕ → E3 → ℝ} {g' : E3 → ℝ} {K : ℝ≥0} {r D : ℝ} (hg : ∀ m, LipschitzWith K (g m))
    (hs : ∀ m x, r < ‖x‖ → g m x = 0) (hD : ∀ m, ∫ x, ‖fderiv ℝ (g m) x‖ ^ 2 ≤ D) (hg' : LipschitzWith K g')
    (hlim : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in U, ∀ x, |g m x - g' x| ≤ ε) : ∫ x, ‖fderiv ℝ g' x‖ ^ 2 ≤ D := by
  have hcs : ∀ m, HasCompactSupport (g m) := fun m => HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact hs m x hx
  have hs' : HasCompactSupport g' := HasCompactSupport.intro (isCompact_closedBall (0 : E3) r) fun x hx => by
    rw [mem_closedBall_zero_iff, not_le] at hx
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨m, hm⟩ := (hlim ε hε).exists
    have := hm x
    rwa [hs m x hx, zero_sub, abs_neg, ← zero_add ε] at this
  have hgrad : ∀ {h : E3 → ℝ}, MemLp (fderiv ℝ h) 2 volume → MemLp (fun x => gradient h x) 2 volume := by
    intro h hh
    refine hh.of_le ?_ (ae_of_all _ fun x => (norm_gradient' _ x).le)
    unfold gradient
    exact (LinearIsometryEquiv.continuous _).comp_aestronglyMeasurable hh.aestronglyMeasurable
  have ha := hgrad (memLp_fderiv_lipschitz hg' hs')
  have hsq : ∀ {F : E3 → E3}, MemLp F 2 volume → Integrable fun x => ‖F x‖ ^ 2 := fun hF => hF.integrable_norm_pow two_ne_zero
  -- the square of the difference of a gradient and a field
  have hexp : ∀ {h : E3 → ℝ} {Φ : E3 → E3}, MemLp (fun x => gradient h x) 2 volume → MemLp Φ 2 volume →
      2 * ∫ x, fderiv ℝ h x (Φ x) = (∫ x, ‖fderiv ℝ h x‖ ^ 2) + (∫ x, ‖Φ x‖ ^ 2) - ∫ x, ‖gradient h x - Φ x‖ ^ 2 := by
    intro h Φ hh hΦ
    have h0 : ∫ x, ‖fderiv ℝ h x‖ ^ 2 = ∫ x, ‖gradient h x‖ ^ 2 := by simp only [norm_gradient']
    have hsum : Integrable fun x => ‖gradient h x‖ ^ 2 + ‖Φ x‖ ^ 2 := (hsq hh).add (hsq hΦ)
    have hdiff : Integrable fun x => ‖gradient h x - Φ x‖ ^ 2 := hsq (hh.sub hΦ)
    rw [h0, ← integral_add (hsq hh) (hsq hΦ), ← integral_sub hsum hdiff, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    beta_reduce
    rw [norm_sub_sq_real, inner_gradient']
    ring
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Φ, hΦs, hΦ, hΦε⟩ := ha.exist_eLpNorm_sub_le (by norm_num) (by norm_num) (Real.sqrt_pos.2 hε)
  have hΦ2 : MemLp Φ 2 volume := hΦ.continuous.memLp_of_hasCompactSupport hΦs
  have h1 : ∀ m, 2 * ∫ x, fderiv ℝ (g m) x (Φ x) ≤ D + ∫ x, ‖Φ x‖ ^ 2 := by
    intro m
    rw [hexp (hgrad (memLp_fderiv_lipschitz (hg m) (hcs m))) hΦ2]
    have h2 : 0 ≤ ∫ x, ‖gradient (g m) x - Φ x‖ ^ 2 := integral_nonneg fun x => by positivity
    linarith [hD m]
  have h3 : Tendsto (fun m => 2 * ∫ x, fderiv ℝ (g m) x (Φ x)) U (𝓝 (2 * ∫ x, fderiv ℝ g' x (Φ x))) := by
    simp only [integral_fderiv_field (hg _) hΦ hΦs, integral_fderiv_field hg' hΦ hΦs]
    refine (tendsto_finsetSum _ fun i _ => ?_).neg.const_mul 2
    have hc : IsTest fun y => Φ y i := ⟨(contDiff_euclidean.1 hΦ) i, hΦs.comp_left (g := fun w : E3 => w i) rfl⟩
    have hc1 : ContDiff ℝ 1 fun y => Φ y i := hc.1.of_le (by simp)
    exact tendsto_integral_uniform ((hc1.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hc.2.fderiv_apply (𝕜 := ℝ) _)
      (fun m => (hg m).continuous) hg'.continuous hlim
  have h4 := le_of_tendsto' h3 h1
  rw [hexp ha hΦ2] at h4
  have h5 : ∫ x, ‖gradient g' x - Φ x‖ ^ 2 ≤ ε := by
    have h6 : (eLpNorm (fun x => gradient g' x - Φ x) 2 volume).toReal ^ 2 = ∫ x, ‖gradient g' x - Φ x‖ ^ 2 := by
      have h8 : MemLp (fun x => gradient g' x - Φ x) 2 volume := ha.sub hΦ2
      rw [← norm_toLp_sq h8, Lp.norm_toLp]
    rw [← h6]
    have h7 : (eLpNorm (fun x => gradient g' x - Φ x) 2 volume).toReal ≤ √ε := ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) hΦε
    calc _ ≤ √ε ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h7 2
      _ = ε := Real.sq_sqrt hε.le
  linarith

end MagneticThreshold

end
