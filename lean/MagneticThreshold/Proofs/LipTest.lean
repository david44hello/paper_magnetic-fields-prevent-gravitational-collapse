/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Testing against Lipschitz functions -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- The mean of `g` around `x` with the weight of a normed bump function. -/
private def mollify {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → W)
    (x : EuclideanSpace ℝ (Fin n)) : W :=
  ∫ t, η.normed volume t • g (x - t)

private lemma mollify_eq_convolution {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → W)
    (x : EuclideanSpace ℝ (Fin n)) :
    mollify η g x =
      convolution (η.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  rfl

private lemma norm_mollify_le {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) {g : EuclideanSpace ℝ (Fin n) → W}
    {C : ℝ} (hC : ∀ y, ‖g y‖ ≤ C) (x : EuclideanSpace ℝ (Fin n)) :
    ‖mollify η g x‖ ≤ C := by
  have hηi : Integrable (η.normed volume) volume := η.integrable_normed
  have hbound : ∀ t, ‖η.normed volume t • g (x - t)‖ ≤ C * η.normed volume t := by
    intro t
    have h0 : 0 ≤ η.normed volume t := η.nonneg_normed t
    calc ‖η.normed volume t • g (x - t)‖ = η.normed volume t * ‖g (x - t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg h0]
      _ ≤ η.normed volume t * C := mul_le_mul_of_nonneg_left (hC _) h0
      _ = C * η.normed volume t := mul_comm _ _
  have h1 : ‖∫ t, η.normed volume t • g (x - t)‖ ≤ ∫ t, C * η.normed volume t :=
    norm_integral_le_of_norm_le (hηi.const_mul C) (ae_of_all _ hbound)
  have h2 : ∫ t, C * η.normed volume t = C := by
    rw [integral_const_mul, η.integral_normed (μ := volume), mul_one]
  rw [h2] at h1
  exact h1

private lemma mollify_eq_zero {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n))) (hη : η.rOut ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) → W} {R : ℝ} (hg : ∀ y, R < ‖y‖ → g y = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R + 1 < ‖x‖) :
    mollify η g x = 0 := by
  have hzero : ∀ t, η.normed volume t • g (x - t) = 0 := by
    intro t
    by_cases ht : ‖t‖ < η.rOut
    · have h1 : ‖x‖ - ‖t‖ ≤ ‖x - t‖ := norm_sub_norm_le x t
      have h2 : R < ‖x - t‖ := by linarith
      rw [hg _ h2, smul_zero]
    · have h0 : η.normed volume t = 0 := by
        by_contra hne
        have hm : t ∈ Function.support (η.normed volume) := Function.mem_support.2 hne
        rw [η.support_normed_eq, mem_ball_zero_iff] at hm
        exact ht hm
      rw [h0, zero_smul]
  unfold mollify
  simp only [hzero, integral_zero]

private lemma contDiff_mollify {n : ℕ} (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : Continuous φ) :
    ContDiff ℝ ∞ (mollify η φ) := by
  have he : mollify η φ =
      convolution (η.normed volume) φ (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    funext fun x => mollify_eq_convolution η φ x
  have hloc : LocallyIntegrable φ volume := hφ.locallyIntegrable
  rw [he]
  exact (η.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
    (η.contDiff_normed (n := ⊤)) hloc

private lemma hasFDerivAt_mollify {n : ℕ} (η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)))
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    (hs : HasCompactSupport φ) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (mollify η φ) (mollify η (fderiv ℝ φ) x) x := by
  have hηc : Continuous (η.normed volume) := η.continuous_normed
  have hηi : Integrable (η.normed volume) volume := η.integrable_normed
  have hη0 : ∀ t, 0 ≤ η.normed volume t := fun t => η.nonneg_normed t
  have hφc : Continuous φ := hφ.continuous
  have hq := (MeasureTheory.Measure.measurePreserving_sub_left
    (volume : Measure (EuclideanSpace ℝ (Fin n))) x).quasiMeasurePreserving
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hs
  have hcont : ∀ z : EuclideanSpace ℝ (Fin n),
      Continuous fun t => η.normed volume t • φ (z - t) := fun z =>
    hηc.smul (hφc.comp (continuous_const.sub continuous_id))
  have hint : Integrable (fun t => η.normed volume t • φ (x - t)) volume := by
    refine Integrable.mono' (hηi.const_mul C) (hcont x).aestronglyMeasurable
      (ae_of_all _ fun t => ?_)
    calc ‖η.normed volume t • φ (x - t)‖ = η.normed volume t * ‖φ (x - t)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη0 t)]
      _ ≤ η.normed volume t * C := mul_le_mul_of_nonneg_left (hC _) (hη0 t)
      _ = C * η.normed volume t := mul_comm _ _
  have hmeas' : AEStronglyMeasurable
      (fun t => η.normed volume t • fderiv ℝ φ (x - t)) volume := by
    have h1 : AEStronglyMeasurable (fun t => fderiv ℝ φ (x - t)) volume :=
      ((measurable_fderiv ℝ φ).comp hq.measurable).aestronglyMeasurable
    exact hηc.aestronglyMeasurable.smul h1
  have hlip : ∀ t, LipschitzOnWith (Real.nnabs ((K : ℝ) * η.normed volume t))
      (fun z => η.normed volume t • φ (z - t)) univ := by
    intro t
    refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    have h1 : dist (φ (a - t)) (φ (b - t)) ≤ K * dist a b := by
      have h2 := hφ.dist_le_mul (a - t) (b - t)
      rwa [dist_sub_right] at h2
    have h3 : ((Real.nnabs ((K : ℝ) * η.normed volume t) : ℝ≥0) : ℝ) =
        (K : ℝ) * η.normed volume t := by
      rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg K.coe_nonneg (hη0 t))]
    calc dist (η.normed volume t • φ (a - t)) (η.normed volume t • φ (b - t))
        = η.normed volume t * dist (φ (a - t)) (φ (b - t)) := by
          rw [Real.dist_eq, Real.dist_eq, ← smul_sub, smul_eq_mul, abs_mul,
            abs_of_nonneg (hη0 t)]
      _ ≤ η.normed volume t * (K * dist a b) := mul_le_mul_of_nonneg_left h1 (hη0 t)
      _ = ((Real.nnabs ((K : ℝ) * η.normed volume t) : ℝ≥0) : ℝ) * dist a b := by
          rw [h3]; ring
  have hdiff : ∀ᵐ t ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      HasFDerivAt (fun z => η.normed volume t • φ (z - t))
        (η.normed volume t • fderiv ℝ φ (x - t)) x := by
    have hae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        DifferentiableAt ℝ φ y := hφ.ae_differentiableAt
    filter_upwards [hq.ae hae] with t ht
    have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => z - t)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) x := hasFDerivAt_sub_const t
    have h1 : HasFDerivAt φ (fderiv ℝ φ (x - t))
        ((fun z : EuclideanSpace ℝ (Fin n) => z - t) x) := ht.hasFDerivAt
    have h2 := HasFDerivAt.comp x h1 h0
    rw [ContinuousLinearMap.comp_id] at h2
    exact h2.const_smul (η.normed volume t)
  exact (hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := volume)
    (F := fun z t => η.normed volume t • φ (z - t))
    (F' := fun t => η.normed volume t • fderiv ℝ φ (x - t))
    (bound := fun t => (K : ℝ) * η.normed volume t) (s := univ) (x₀ := x)
    univ_mem (Eventually.of_forall fun z => (hcont z).aestronglyMeasurable) hint hmeas'
    (ae_of_all _ hlip) (hηi.const_mul (K : ℝ)) hdiff).2

private lemma exists_bumps (n : ℕ) :
    ∃ η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)),
      Tendsto (fun k => (η k).rOut) atTop (𝓝 0) ∧
      (∀ k, (η k).rOut ≤ 2 * (η k).rIn) ∧ ∀ k, (η k).rOut ≤ 1 := by
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  have hlim : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun k => ⟨1 / ((k : ℝ) + 1) / 2, 1 / ((k : ℝ) + 1), half_pos (hpos k),
    half_lt_self (hpos k)⟩, hlim, fun k => ?_, fun k => ?_⟩
  · change 1 / ((k : ℝ) + 1) ≤ 2 * (1 / ((k : ℝ) + 1) / 2)
    exact le_of_eq (by ring)
  · change 1 / ((k : ℝ) + 1) ≤ 1
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [div_le_one (by linarith)]
    linarith

private lemma ae_tendsto_mollify {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (h1 : Tendsto (fun k => (η k).rOut) atTop (𝓝 0))
    (h2 : ∀ k, (η k).rOut ≤ 2 * (η k).rIn)
    {g : EuclideanSpace ℝ (Fin n) → W} (hg : LocallyIntegrable g volume) :
    ∀ᵐ x, Tendsto (fun k => mollify (η k) g x) atTop (𝓝 (g x)) := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    h1 (Eventually.of_forall h2) hg] with x hx
  exact hx.congr fun k => (mollify_eq_convolution (η k) g x).symm

/-- A weak divergence can be tested against Lipschitz functions with compact support. -/
theorem HasWeakDiv.lipschitz_test {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : HasWeakDiv F f) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ∃ K : ℝ≥0, LipschitzWith K φ) (hs : HasCompactSupport φ) :
    ∫ x, fderiv ℝ φ x (F x) = -∫ x, f x * φ x := by
  obtain ⟨hF, hf, hw⟩ := h
  obtain ⟨K, hK⟩ := hφ
  obtain ⟨η, hη1, hη2, hη3⟩ := exists_bumps n
  have hφc : Continuous φ := hK.continuous
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hs
  -- the support of `φ` lies in a ball
  obtain ⟨R, hR⟩ : ∃ R : ℝ, tsupport φ ⊆ Metric.closedBall 0 R :=
    (IsCompact.isBounded hs).subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ tsupport φ := by
    intro y hy hmem
    have h1 := hR hmem
    rw [mem_closedBall_zero_iff] at h1
    linarith
  have hφ0 : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (hout y hy)
  have hD0 : ∀ y, R < ‖y‖ → fderiv ℝ φ y = 0 := fun y hy =>
    (HasFDerivAt.of_notMem_tsupport (𝕜 := ℝ) (hout y hy)).fderiv
  obtain ⟨S, hSc, hSm, hSout⟩ : ∃ S : Set (EuclideanSpace ℝ (Fin n)),
      IsCompact S ∧ MeasurableSet S ∧ ∀ x, x ∉ S → R + 1 < ‖x‖ := by
    refine ⟨Metric.closedBall 0 (R + 1), isCompact_closedBall _ _, measurableSet_closedBall,
      fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff] at hx
    exact not_le.1 hx
  -- the derivative of `φ` is bounded and locally integrable
  have hDb : ∀ y, ‖fderiv ℝ φ y‖ ≤ (K : ℝ) := fun y => norm_fderiv_le_of_lipschitz ℝ hK
  have hDm : AEStronglyMeasurable (fderiv ℝ φ) volume :=
    (measurable_fderiv ℝ φ).aestronglyMeasurable
  have hDloc : LocallyIntegrable (fderiv ℝ φ) volume :=
    (memLp_top_of_bound hDm (K : ℝ) (ae_of_all _ hDb)).locallyIntegrable le_top
  have hφloc : LocallyIntegrable φ volume := hφc.locallyIntegrable
  -- the smooth functions and their derivatives
  have hsm : ∀ k, ContDiff ℝ ∞ (mollify (η k) φ) := fun k => contDiff_mollify (η k) hφc
  have hfd : ∀ k x, fderiv ℝ (mollify (η k) φ) x = mollify (η k) (fderiv ℝ φ) x := fun k x =>
    (hasFDerivAt_mollify (η k) hK hs x).fderiv
  have hsupp : ∀ k, HasCompactSupport (mollify (η k) φ) := fun k =>
    HasCompactSupport.intro hSc fun x hx =>
      mollify_eq_zero (η k) (hη3 k) hφ0 (hSout x hx)
  have heq : ∀ k, ∫ x, fderiv ℝ (mollify (η k) φ) x (F x) = -∫ x, f x * mollify (η k) φ x :=
    fun k => hw _ ⟨hsm k, hsupp k⟩
  -- the limit on the left
  have hT1 : Tendsto (fun k => ∫ x, fderiv ℝ (mollify (η k) φ) x (F x)) atTop
      (𝓝 (∫ x, fderiv ℝ φ x (F x))) := by
    refine tendsto_integral_of_dominated_convergence
      (S.indicator fun x => (K : ℝ) * ‖F x‖) (fun k => ?_) ?_ (fun k => ?_) ?_
    · have hA : AEStronglyMeasurable (fderiv ℝ (mollify (η k) φ)) volume :=
        (measurable_fderiv ℝ (mollify (η k) φ)).aestronglyMeasurable
      exact (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := ℝ)).continuous.comp_aestronglyMeasurable (hA.prodMk hF.aestronglyMeasurable)
    · rw [integrable_indicator_iff hSm]
      exact (hF.integrableOn_isCompact hSc).norm.const_mul _
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, hfd k x]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mollify_le (η k) hDb x) (norm_nonneg _))
      · have h0 : fderiv ℝ (mollify (η k) φ) x = 0 :=
          (hfd k x).trans (mollify_eq_zero (η k) (hη3 k) hD0 (hSout x hx))
        rw [Set.indicator_of_notMem hx, h0]
        simp
    · filter_upwards [ae_tendsto_mollify hη1 hη2 hDloc] with x hx
      have hx' : Tendsto (fun k => fderiv ℝ (mollify (η k) φ) x) atTop
          (𝓝 (fderiv ℝ φ x)) := hx.congr fun k => (hfd k x).symm
      have hc := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := ℝ)).continuous.tendsto (fderiv ℝ φ x, F x)
      exact hc.comp (hx'.prodMk_nhds tendsto_const_nhds)
  -- the limit on the right
  have hT2 : Tendsto (fun k => ∫ x, f x * mollify (η k) φ x) atTop
      (𝓝 (∫ x, f x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence
      (S.indicator fun x => C * ‖f x‖) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact hf.aestronglyMeasurable.mul (hsm k).continuous.aestronglyMeasurable
    · rw [integrable_indicator_iff hSm]
      exact (hf.integrableOn_isCompact hSc).norm.const_mul _
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        calc ‖f x * mollify (η k) φ x‖ = ‖f x‖ * ‖mollify (η k) φ x‖ := norm_mul _ _
          _ ≤ ‖f x‖ * C :=
            mul_le_mul_of_nonneg_left (norm_mollify_le (η k) hC x) (norm_nonneg _)
          _ = C * ‖f x‖ := mul_comm _ _
      · have h0 : mollify (η k) φ x = 0 :=
          mollify_eq_zero (η k) (hη3 k) hφ0 (hSout x hx)
        rw [Set.indicator_of_notMem hx, h0]
        simp
    · filter_upwards [ae_tendsto_mollify hη1 hη2 hφloc] with x hx
      exact hx.const_mul (f x)
  exact tendsto_nhds_unique hT1 (hT2.neg.congr fun k => (heq k).symm)

end MagneticThreshold

end
