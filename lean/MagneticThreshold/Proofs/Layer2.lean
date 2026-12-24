/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.LayerExt
public import MagneticThreshold.Proofs.LayerCut

/-! # The potential of a layer exists and is unique -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {G L B₀ S Z₀ : ℝ} {ρ : E3 → ℝ} {B : E3 → E3}

/-- A smooth test function, summed over the lattice, minus its mean over the planes. -/
theorem sum_sub_mean_mem (hL : 0 < L) {ψ : E3 → ℝ} (hψ : IsTest ψ) :
    (fun x : E3 => layerSum L ψ x - planeMean L (layerSum L ψ) (x 2)) ∈ cellTests L ∧ ContDiff ℝ 1 (planeMean L (layerSum L ψ)) ∧
      HasCompactSupport (planeMean L (layerSum L ψ)) := by
  have h1 : ContDiff ℝ 1 (layerSum L ψ) := contDiff_layerSum hL hψ.2.planeBdd (hψ.1.of_le (by simp))
  have h2 : HeightBdd (layerSum L ψ) := hψ.2.heightBdd.layerSum
  have h3 : ContDiff ℝ 1 (planeMean L (layerSum L ψ)) := planeMean_contDiff h1
  obtain ⟨R, hR⟩ := h2
  have h4 : ∀ z, planeMean L (layerSum L ψ) z ≠ 0 → |z| ≤ R := by
    intro z hz
    by_contra hne
    apply hz
    have : ∀ ξ : E2, layerSum L ψ (overPoint ξ z) = 0 := fun ξ => by
      by_contra h; exact hne (by simpa using hR _ h)
    simp [planeMean, this]
  have h5 : HasCompactSupport (planeMean L (layerSum L ψ)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ) R) fun z hz => by rw [mem_closedBall_zero_iff]; exact h4 z hz
  have h6 : ContDiff ℝ 1 fun x : E3 => planeMean L (layerSum L ψ) (x 2) := h3.comp (by fun_prop)
  refine ⟨⟨h1.sub h6, (layerSum_periodic L ψ).comp₂ (isLayerPeriodic_height L _) fun a b => a - b, ⟨R, fun x hx => ?_⟩, fun z => ?_⟩, h3, h5⟩
  · by_contra hne
    have h7 : layerSum L ψ x = 0 := by by_contra h; exact hne (hR x h)
    have h8 : planeMean L (layerSum L ψ) (x 2) = 0 := by by_contra h; exact hne (h4 _ h)
    exact hx (by simp only [h7, h8, sub_zero])
  · have h9 : Continuous fun x : E3 => -planeMean L (layerSum L ψ) (x 2) := h6.continuous.neg
    have h7 := planeMean_add_cont (L := L) h1.continuous h9 z
    have h8 : planeMean L (fun x : E3 => -planeMean L (layerSum L ψ) (x 2)) z = -planeMean L (layerSum L ψ) z := by
      rw [planeMean_neg, planeMean_height hL]
    simp only [sub_eq_add_neg]
    refine h7.trans ?_
    rw [h8, add_neg_cancel]

/-- The potential exists. -/
theorem exists_layer_potential (hL : 0 < L) (h : IsLayer L B₀ S Z₀ ρ B) : ∃ u V, IsLayerPotential G L ρ u V := by
  have hρl : LocallyIntegrable ρ := locallyIntegrable_of_cell hL h.periodic h.integrable
  have hρm : LocallyIntegrable fun x : E3 => planeMean L ρ (x 2) := layerMean_locallyIntegrable hL h
  obtain ⟨u₀, V₀, φ, hu, hV, hsol⟩ := exists_cell_solution hL h.memLp hρl (4 * Real.pi * G)
  set u : E3 → ℝ := cellExt L u₀ with hudef
  set V : E3 → E3 := cellExt L V₀ with hVdef
  have hue : u =ᵐ[volume.restrict (layerCell L)] u₀ := cellExt_ae hL _
  have hVe : V =ᵐ[volume.restrict (layerCell L)] V₀ := cellExt_ae hL _
  have hup : IsLayerPeriodic L u := cellExt_periodic hL _
  have hVp : IsLayerPeriodic L V := cellExt_periodic hL _
  have hum : MemLp u 2 (volume.restrict (layerCell L)) := (memLp_congr_ae hue).mpr (Lp.memLp u₀)
  have hVm : MemLp V 2 (volume.restrict (layerCell L)) := (memLp_congr_ae hVe).mpr (Lp.memLp V₀)
  have hul : LocallyIntegrable u := (locSq_of_cell hL hup hum).locallyIntegrable
  have hVl : LocallyIntegrable V := (locSq_of_cell hL hVp hVm).locallyIntegrable
  have rel : ∀ {a : E3 → ℝ} {b : E3 → E3}, MemLp a 2 (volume.restrict (layerCell L)) → MemLp b 2 (volume.restrict (layerCell L)) →
      (∀ ψ : cellTests L, (∫ x in layerCell L, a x * (ψ : E3 → ℝ) x) + ∫ x in layerCell L, ⟪gradient (ψ : E3 → ℝ) x, b x⟫ = 0) →
      (∫ x in layerCell L, a x * u x) + ∫ x in layerCell L, ⟪V x, b x⟫ = 0 := by
    intro a b ha hb hab
    have h1 := limit_relation hu hV ha hb hab
    rw [← h1]
    congr 1
    · exact integral_congr_ae (by filter_upwards [hue] with x hx; rw [hx])
    · exact integral_congr_ae (by filter_upwards [hVe] with x hx; rw [hx])
  -- functions of the height
  have hcz : Continuous fun x : E3 => x 2 := by fun_prop
  have hkm : ∀ {k : ℝ → ℝ}, Continuous k → HasCompactSupport k → HeightBdd fun x : E3 => k (x 2) := by
    intro k _ hc
    obtain ⟨R, -, hR⟩ := hc.exists_norm_le
    exact ⟨R, fun x hx => hR _ hx⟩
  have hV2 : ∀ {k : ℝ → ℝ}, Continuous k → HasCompactSupport k → ∫ x in layerCell L, k (x 2) * V x 2 = 0 := by
    intro k hk hc
    obtain ⟨R, hR⟩ := hkm hk hc
    have hb : MemLp (fun x : E3 => k (x 2) • ez) 2 (volume.restrict (layerCell L)) :=
      memLp_cell ((hk.comp hcz).smul continuous_const) ⟨R, fun x hx => hR x (left_ne_zero_of_smul hx)⟩ 2
    have h1 := rel (a := fun _ => 0) (b := fun x : E3 => k (x 2) • ez) MemLp.zero' hb fun ψ => by rw [cellTests_vertical hL ψ hk hc]; simp
    simp only [zero_mul, integral_zero, zero_add, real_inner_smul_right, inner_ez] at h1
    exact h1
  refine ⟨u, V, ⟨hup, hVp, hum, hVm, ⟨hul, fun ψ hψ v => ?_⟩, ⟨hVl, ?_, fun ψ hψ => ?_⟩, ?_⟩⟩
  · -- the weak gradient
    have cψ' : Continuous fun x => fderiv ℝ ψ x v := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have sψ' : HasCompactSupport fun x => fderiv ℝ ψ x v := hψ.2.fderiv_apply (𝕜 := ℝ) v
    have hVv : LocallyIntegrable fun x => ⟪V x, v⟫ := fun x => by
      obtain ⟨s, hs, hi⟩ := hVl x
      exact ⟨s, hs, hi.inner_const v⟩
    have c1 : Continuous (layerSum L fun x => fderiv ℝ ψ x v) := (contDiff_layerSum (n := 0) hL sψ'.planeBdd (contDiff_zero.mpr cψ')).continuous
    have c2 : Continuous (layerSum L ψ) := (contDiff_layerSum hL hψ.2.planeBdd hψ.1).continuous
    obtain ⟨R, hR⟩ := hψ.2.heightBdd.layerSum (L := L)
    have h1 := rel (a := layerSum L fun x => fderiv ℝ ψ x v) (b := fun x => layerSum L ψ x • v) (memLp_cell c1 sψ'.heightBdd.layerSum 2)
      (memLp_cell (c2.smul continuous_const) ⟨R, fun x hx => hR x (left_ne_zero_of_smul hx)⟩ 2) fun φ => cellTests_parts hL φ hψ v
    rw [integral_test_mul hL cψ' sψ' hup hul, integral_test_mul hL hψ.1.continuous hψ.2 (hVp.comp fun w => ⟪w, v⟫) hVv]
    simp only [real_inner_smul_right] at h1
    linarith
  · -- the density is locally integrable
    intro x
    obtain ⟨s, hs, hi⟩ := (hρl.sub hρm) x
    exact ⟨s, hs, hi.const_mul _⟩
  · -- the divergence
    obtain ⟨hη, hm, hmc⟩ := sum_sub_mean_mem hL hψ
    set Ψ := layerSum L ψ with hΨ
    set m := planeMean L Ψ with hmdef
    have hΨd : ContDiff ℝ ∞ Ψ := contDiff_layerSum hL hψ.2.planeBdd hψ.1
    have hΨz : HeightBdd Ψ := hψ.2.heightBdd.layerSum
    have hmd : Differentiable ℝ m := hm.differentiable one_ne_zero
    have hm' : Continuous (deriv m) := hm.continuous_deriv le_rfl
    -- unfold the left side
    have i1 : Integrable fun x => fderiv ℝ ψ x (V x) := integrable_clm_apply_of_hasCompactSupport hVl (hψ.1.continuous_fderiv (by simp)) (hψ.2.fderiv ℝ)
    have b1 : PlaneBdd fun x => fderiv ℝ ψ x (V x) := by
      obtain ⟨R, hR⟩ := hψ.2.planeBdd.fderiv
      exact ⟨R, fun x hx => hR x fun h0 => hx (by simp only [h0, _root_.zero_apply])⟩
    have e1 : ∀ x, layerSum L (fun x => fderiv ℝ ψ x (V x)) x = fderiv ℝ Ψ x (V x) := fun x => by
      rw [layerSum_clm hL hψ.2.planeBdd.fderiv hVp, ← fderiv_layerSum hL hψ.2.planeBdd (hψ.1.differentiable (by simp))]
    rw [(integral_eq_layerSum hL i1 b1).2]
    simp only [e1]
    have hmz : Differentiable ℝ fun x : E3 => m (x 2) := by
      have : ContDiff ℝ 1 fun x : E3 => m (x 2) := hm.comp (by fun_prop)
      exact this.differentiable one_ne_zero
    have e2 : ∀ x, fderiv ℝ Ψ x (V x) = ⟪gradient (fun x : E3 => Ψ x - m (x 2)) x, V x⟫ + deriv m (x 2) * V x 2 := fun x => by
      have h1 : fderiv ℝ (fun x : E3 => Ψ x - m (x 2)) x = fderiv ℝ Ψ x - fderiv ℝ (fun x : E3 => m (x 2)) x :=
        fderiv_fun_sub (hΨd.differentiable (by simp) x) (hmz x)
      rw [gradient, InnerProductSpace.toDual_symm_apply, h1, _root_.sub_apply, fderiv_height hmd]; ring
    simp only [e2]
    have j1 : IntegrableOn (fun x => ⟪gradient (fun x : E3 => Ψ x - m (x 2)) x, V x⟫) (layerCell L) :=
      integrable_inner_of_memLp (cellTests_grad ⟨_, hη⟩) hVm
    have j2 : IntegrableOn (fun x => deriv m (x 2) * V x 2) (layerCell L) := integrableOn_cell_height_mul (coord_locallyIntegrable hVl 2) hm' hmc.deriv
    rw [integral_add j1 j2, hV2 hm' hmc.deriv, add_zero]
    have e3 : ∫ x in layerCell L, ⟪gradient (fun x : E3 => Ψ x - m (x 2)) x, V x⟫ = 4 * Real.pi * G * ∫ x in layerCell L, ρ x * (Ψ x - m (x 2)) := by
      rw [← hsol ⟨_, hη⟩, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hVe, (cellTests_grad ⟨_, hη⟩).coeFn_toLp] with x h1 h2
      rw [h1, real_inner_comm, show (gradL L ⟨_, hη⟩ : E3 → E3) x = gradient (fun x : E3 => Ψ x - m (x 2)) x from h2]
    rw [e3]
    -- the right side
    have k1 : IntegrableOn (fun x => ρ x * Ψ x) (layerCell L) := density_integrable hρl hΨd.continuous hΨz
    have k2 : IntegrableOn (fun x => m (x 2) * ρ x) (layerCell L) := integrableOn_cell_height_mul hρl hm.continuous hmc
    have k3 : IntegrableOn (fun x : E3 => planeMean L ρ (x 2) * Ψ x) (layerCell L) := density_integrable hρm hΨd.continuous hΨz
    have q1 : ∫ x in layerCell L, ρ x * (Ψ x - m (x 2)) = (∫ x in layerCell L, ρ x * Ψ x) - ∫ x in layerCell L, m (x 2) * ρ x := by
      rw [← integral_sub k1 k2]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    have q2 : ∫ x in layerCell L, m (x 2) * ρ x = ∫ x in layerCell L, planeMean L ρ (x 2) * Ψ x := by
      rw [integral_cell_height_mul hL hρl hm.continuous hmc, integral_planeMean hL k3]
      simp only [planeMean_height_mul]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
    have q3 : ∫ x, ρ x * ψ x = ∫ x in layerCell L, ρ x * Ψ x := by
      rw [integral_test_mul hL hψ.1.continuous hψ.2 h.periodic hρl]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have q4 : ∫ x, planeMean L ρ (x 2) * ψ x = ∫ x in layerCell L, planeMean L ρ (x 2) * Ψ x := by
      rw [integral_test_mul hL hψ.1.continuous hψ.2 (isLayerPeriodic_height L _) hρm]
      exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have r1 : Integrable fun x => ρ x * ψ x := hρl.integrable_smul_right_of_hasCompactSupport hψ.1.continuous hψ.2
    have r2 : Integrable fun x : E3 => planeMean L ρ (x 2) * ψ x := hρm.integrable_smul_right_of_hasCompactSupport hψ.1.continuous hψ.2
    have q5 : ∫ x, -(4 * Real.pi * G) * (ρ x - planeMean L ρ (x 2)) * ψ x =
        -(4 * Real.pi * G) * ((∫ x, ρ x * ψ x) - ∫ x, planeMean L ρ (x 2) * ψ x) := by
      rw [← integral_sub r1 r2, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [q5, q1, q2, q3, q4]
    ring
  · -- the mean
    refine line_ae_zero (planeMean_locallyIntegrable hul).1 fun k hk hc => ?_
    have h1 := rel (a := fun x : E3 => k (x 2)) (b := fun _ => 0) (memLp_cell (hk.continuous.comp hcz) (hkm hk.continuous hc) 2) MemLp.zero' fun ψ => by
      rw [cellTests_mean hL ψ hk.continuous hc]; simp
    simp only [inner_zero_right, integral_zero, add_zero] at h1
    rw [integral_cell_height_mul hL hul hk.continuous hc] at h1
    exact (mul_eq_zero.mp h1).resolve_left (by positivity)

/-- The potential is unique. -/
theorem layer_potential_unique (hL : 0 < L) {u u' : E3 → ℝ} {V V' : E3 → E3} (hu : IsLayerPotential G L ρ u V) (hu' : IsLayerPotential G L ρ u' V') :
    u' =ᵐ[volume] u ∧ V' =ᵐ[volume] V := by
  set w : E3 → ℝ := fun x => u' x - u x with hw
  set W : E3 → E3 := fun x => V' x - V x with hW
  have hu₂ := locSq_of_cell hL hu.periodic hu.memLp
  have hu₂' := locSq_of_cell hL hu'.periodic hu'.memLp
  have hV₂ := locSq_of_cell hL hu.grad_periodic hu.grad_memLp
  have hV₂' := locSq_of_cell hL hu'.grad_periodic hu'.grad_memLp
  have hw₂ : LocSq w := hu₂'.sub hu₂
  have hW₂ : LocSq W := hV₂'.sub hV₂
  have hwp : IsLayerPeriodic L w := hu'.periodic.comp₂ hu.periodic fun a b => a - b
  have hWp : IsLayerPeriodic L W := hu'.grad_periodic.comp₂ hu.grad_periodic fun a b => a - b
  have hwm : MemLp w 2 (volume.restrict (layerCell L)) := hu'.memLp.sub hu.memLp
  have hWm : MemLp W 2 (volume.restrict (layerCell L)) := hu'.grad_memLp.sub hu.grad_memLp
  have hg : HasWeakGrad w W := by
    intro ψ hψ v
    have cψ' : Continuous fun x => fderiv ℝ ψ x v := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    have sψ' : HasCompactSupport fun x => fderiv ℝ ψ x v := hψ.2.fderiv_apply (𝕜 := ℝ) v
    have inn : ∀ {V : E3 → E3}, LocallyIntegrable V → Integrable fun x => ⟪V x, v⟫ * ψ x := by
      intro V hVl
      have hVv : LocallyIntegrable fun x => ⟪V x, v⟫ := fun x => by
        obtain ⟨s, hs, hi⟩ := hVl x
        exact ⟨s, hs, hi.inner_const v⟩
      exact hVv.integrable_smul_right_of_hasCompactSupport hψ.1.continuous hψ.2
    have i1 : Integrable fun x => u' x * fderiv ℝ ψ x v := hu'.weak_grad.1.integrable_smul_right_of_hasCompactSupport cψ' sψ'
    have i2 : Integrable fun x => u x * fderiv ℝ ψ x v := hu.weak_grad.1.integrable_smul_right_of_hasCompactSupport cψ' sψ'
    simp only [hw, hW, sub_mul, inner_sub_left]
    rw [integral_sub i1 i2, integral_sub (inn hV₂'.locallyIntegrable) (inn hV₂.locallyIntegrable), hu'.weak_grad.2 ψ hψ v, hu.weak_grad.2 ψ hψ v]
    ring
  have hdiv : HasWeakDiv W 0 := by
    have h1 := hu'.div_eq.add hu.div_eq.neg
    have e1 : (fun x : E3 => -(4 * Real.pi * G) * (ρ x - planeMean L ρ (x 2)) + -(-(4 * Real.pi * G) * (ρ x - planeMean L ρ (x 2)))) = 0 := by
      funext x; simp
    have e2 : (fun x => V' x + -V x) = W := by funext x; simp only [hW, sub_eq_add_neg]
    rwa [e1, e2] at h1
  obtain ⟨χ, C, hχ⟩ := exists_cutoff
  have hWi : IntegrableOn (fun x => ⟪W x, W x⟫) (layerCell L) := integrable_inner_of_memLp hWm hWm
  have hW2 : MemLp (fun x => W x 2) 2 (volume.restrict (layerCell L)) := coord_memLp hWm 2
  have h1 := hχ.tendsto_integral hWi
  have h2 := (hχ.tendsto_deriv hwm hW2.aestronglyMeasurable hW2 (A := 0) (ae_of_all _ fun x => by rw [zero_add])).neg
  rw [neg_zero] at h2
  have h3 := tendsto_nhds_unique (h1.congr fun n => cell_gradient_test hL hwp hWp hWp hw₂ hW₂ hW₂ hg hdiv (hχ.smooth n) (hχ.compact n)) h2
  have h4 : W =ᵐ[volume.restrict (layerCell L)] 0 := by
    have h5 := (integral_eq_zero_iff_of_nonneg (fun x => real_inner_self_nonneg) hWi).mp h3
    filter_upwards [h5] with x hx
    exact inner_self_eq_zero.mp hx
  have h5 : W =ᵐ[volume] 0 := ae_of_cell hL hWp (fun _ => ⟨rfl, rfl⟩) h4
  have hg0 : HasWeakGrad w 0 := by
    intro ψ hψ v
    rw [hg ψ hψ v]
    congr 1
    exact integral_congr_ae (by filter_upwards [h5] with x hx; rw [hx])
  obtain ⟨c, hc⟩ := hg0.ae_const hw₂.locallyIntegrable
  have hc0 : c = 0 := by
    have h6 := planeMean_congr_ae (L := L) (ae_restrict_of_ae hc)
    have h7 := planeMean_add (L := L) hu₂'.locallyIntegrable (g := fun x => -u x) hu₂.locallyIntegrable.neg
    obtain ⟨z, k1, k2, k3, k4⟩ := (h6.and (h7.and (hu.mean_zero.and hu'.mean_zero))).exists
    rw [planeMean_const hL] at k1
    rw [← k1, show w = fun x => u' x + -u x from funext fun x => sub_eq_add_neg _ _, k2, planeMean_neg, k3, k4, neg_zero, add_zero]
  constructor
  · filter_upwards [hc] with x hx
    rw [hc0] at hx
    exact sub_eq_zero.mp hx
  · filter_upwards [h5] with x hx
    exact sub_eq_zero.mp hx

/-- The potential of a layer exists, and its gradient is unique up to a null set. -/
theorem prove_layer_potential_exists {G L B₀ S Z₀ : ℝ} (hG : 0 < G) (hL : 0 < L) {ρ : E3 → ℝ} {B : E3 → E3} (h : IsLayer L B₀ S Z₀ ρ B) :
    ∃ u V, IsLayerPotential G L ρ u V ∧ ∀ u' V', IsLayerPotential G L ρ u' V' → u' =ᵐ[volume] u ∧ V' =ᵐ[volume] V := by
  obtain ⟨u, V, hu⟩ := exists_layer_potential (G := G) hL h
  exact ⟨u, V, hu, fun u' V' hu' => layer_potential_unique hL hu hu'⟩

end MagneticThreshold

end
