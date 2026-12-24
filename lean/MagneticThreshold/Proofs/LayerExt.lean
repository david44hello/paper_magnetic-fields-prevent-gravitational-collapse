/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerSolve

/-! # The periodic extension of the solution on the cell -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ContDiff NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ}

/-- The point of the cell that differs from `x` by a vector of the lattice. -/
def cellRep (L : ℝ) (x : E3) : E3 := x + layerShift L (-⌊x 0 / L⌋, -⌊x 1 / L⌋)

theorem cellRep_mem (hL : 0 < L) (x : E3) : cellRep L x ∈ layerCell L := (mem_shift_cell hL x _).mpr rfl

theorem cellRep_shift (hL : 0 < L) (x : E3) (k : ℤ × ℤ) : cellRep L (x + layerShift L k) = cellRep L x := by
  have h1 := cellRep_mem hL (x + layerShift L k)
  unfold cellRep at h1
  rw [add_assoc, ← layerShift_add] at h1
  have h2 := (mem_shift_cell hL x _).mp h1
  unfold cellRep
  rw [add_assoc, ← layerShift_add, h2]

theorem layerShift_zero (L : ℝ) : layerShift L 0 = 0 := by ext i; fin_cases i <;> simp [layerShift]

theorem cellRep_eq (hL : 0 < L) {x : E3} (hx : x ∈ layerCell L) : cellRep L x = x := by
  have h1 : x + layerShift L 0 ∈ layerCell L := by rwa [layerShift_zero, add_zero]
  unfold cellRep
  rw [← (mem_shift_cell hL x _).mp h1, layerShift_zero, add_zero]

/-- The periodic extension of a function on the cell. -/
def cellExt {F : Type*} (L : ℝ) (f : E3 → F) (x : E3) : F := f (cellRep L x)

theorem cellExt_periodic {F : Type*} (hL : 0 < L) (f : E3 → F) : IsLayerPeriodic L (cellExt L f) :=
  isLayerPeriodic_of_shift fun x k => by unfold cellExt; rw [cellRep_shift hL]

theorem cellExt_ae {F : Type*} (hL : 0 < L) (f : E3 → F) : cellExt L f =ᵐ[volume.restrict (layerCell L)] f :=
  (ae_restrict_iff' (measurableSet_layerCell L)).mpr (ae_of_all _ fun x hx => by unfold cellExt; rw [cellRep_eq hL hx])

/-- Almost everywhere on the cell is almost everywhere, for periodic functions. -/
theorem ae_of_cell {F : Type*} (hL : 0 < L) {f g : E3 → F} (hf : IsLayerPeriodic L f) (hg : IsLayerPeriodic L g)
    (h : f =ᵐ[volume.restrict (layerCell L)] g) : f =ᵐ[volume] g := by
  let T : ℤ × ℤ → Set E3 := fun k => (fun x => x + layerShift L k) ⁻¹' layerCell L
  have hU : ⋃ k, T k = univ := eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (exists_shift_cell hL x)
  have h1 : ∀ᵐ x ∂volume.restrict (⋃ k, T k), f x = g x := by
    rw [ae_restrict_iUnion_iff]
    intro k
    have h2 : MeasurePreserving (fun x : E3 => x + layerShift L k) (volume.restrict (T k)) (volume.restrict (layerCell L)) :=
      (measurePreserving_add_right volume _).restrict_preimage_emb (measurableEmbedding_addRight _) _
    filter_upwards [h2.quasiMeasurePreserving.ae h] with x hx
    rwa [hf.shift, hg.shift] at hx
  rwa [hU, Measure.restrict_univ] at h1

theorem HeightBdd.layerSum {E : Type*} [NormedAddCommGroup E] {f : E3 → E} (h : HeightBdd f) : HeightBdd (layerSum L f) := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun x hx => ?_⟩
  by_contra hne
  apply hx
  have : ∀ k, f (x + layerShift L k) = 0 := fun k => by
    by_contra h; exact hne (by simpa using hR _ h)
  simp [MagneticThreshold.layerSum, this]

theorem _root_.HasCompactSupport.heightBdd {E : Type*} [NormedAddCommGroup E] {f : E3 → E} (h : HasCompactSupport f) : HeightBdd f := by
  obtain ⟨R, -, hR⟩ := h.exists_norm_le
  exact ⟨R, fun x hx => (abs_apply_le x 2).trans (hR x hx)⟩

/-- The integral of a test function times a periodic function. -/
theorem integral_test_mul (hL : 0 < L) {f p : E3 → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hp : IsLayerPeriodic L p) (hl : LocallyIntegrable p) :
    ∫ x, p x * f x = ∫ x in layerCell L, layerSum L f x * p x := by
  have i1 : Integrable fun x => f x * p x := hl.integrable_smul_left_of_hasCompactSupport hf hc
  have hb : PlaneBdd fun x => f x * p x := by
    obtain ⟨R, hR⟩ := hc.planeBdd
    exact ⟨R, fun x hx => hR x (left_ne_zero_of_mul hx)⟩
  have e : ∀ x, layerSum L (fun x => f x * p x) x = layerSum L f x * p x := layerSum_mul hL hc.planeBdd hp
  simp_rw [mul_comm (p _)]
  rw [(integral_eq_layerSum hL i1 hb).2]
  simp only [e]

/-- A linear relation of the test functions and their gradients holds for the limit. -/
theorem limit_relation {u : Lp ℝ 2 (volume.restrict (layerCell L))} {V : Lp E3 2 (volume.restrict (layerCell L))} {φ : ℕ → cellTests L}
    (hu : Tendsto (fun n => valL L (φ n)) atTop (𝓝 u)) (hV : Tendsto (fun n => gradL L (φ n)) atTop (𝓝 V)) {a : E3 → ℝ} {b : E3 → E3}
    (ha : MemLp a 2 (volume.restrict (layerCell L))) (hb : MemLp b 2 (volume.restrict (layerCell L)))
    (h : ∀ ψ : cellTests L, (∫ x in layerCell L, a x * (ψ : E3 → ℝ) x) + ∫ x in layerCell L, ⟪gradient (ψ : E3 → ℝ) x, b x⟫ = 0) :
    (∫ x in layerCell L, a x * u x) + ∫ x in layerCell L, ⟪V x, b x⟫ = 0 := by
  have e1 : ∀ f : Lp ℝ 2 (volume.restrict (layerCell L)), ⟪f, ha.toLp a⟫ = ∫ x in layerCell L, a x * f x := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp] with x hx
    rw [hx]; simp
  have e2 : ∀ f : Lp E3 2 (volume.restrict (layerCell L)), ⟪f, hb.toLp b⟫ = ∫ x in layerCell L, ⟪f x, b x⟫ := fun f => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hb.coeFn_toLp] with x hx
    rw [hx]
  have h1 : Tendsto (fun n => ⟪valL L (φ n), ha.toLp a⟫ + ⟪gradL L (φ n), hb.toLp b⟫) atTop (𝓝 (⟪u, ha.toLp a⟫ + ⟪V, hb.toLp b⟫)) :=
    (hu.inner tendsto_const_nhds).add (hV.inner tendsto_const_nhds)
  have h2 : ∀ n, ⟪valL L (φ n), ha.toLp a⟫ + ⟪gradL L (φ n), hb.toLp b⟫ = 0 := fun n => by
    rw [e1, e2, ← h (φ n)]
    congr 1
    · refine integral_congr_ae ?_
      filter_upwards [(cellTests_val (φ n)).coeFn_toLp] with x hx
      rw [show (valL L (φ n) : E3 → ℝ) x = (φ n : E3 → ℝ) x from hx]
    · refine integral_congr_ae ?_
      filter_upwards [(cellTests_grad (φ n)).coeFn_toLp] with x hx
      rw [show (gradL L (φ n) : E3 → E3) x = gradient (φ n : E3 → ℝ) x from hx]
  simp_rw [h2] at h1
  rw [← e1, ← e2]
  exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

/-- Integration by parts for the test functions on the cell. -/
theorem cellTests_parts (hL : 0 < L) (φ : cellTests L) {ψ : E3 → ℝ} (hψ : IsTest ψ) (v : E3) :
    (∫ x in layerCell L, layerSum L (fun x => fderiv ℝ ψ x v) x * (φ : E3 → ℝ) x) +
      ∫ x in layerCell L, ⟪gradient (φ : E3 → ℝ) x, layerSum L ψ x • v⟫ = 0 := by
  have hφ := φ.2.1
  have cψ' : Continuous fun x => fderiv ℝ ψ x v := (hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have cφ' : Continuous fun x => fderiv ℝ (φ : E3 → ℝ) x v := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have sψ' : HasCompactSupport fun x => fderiv ℝ ψ x v := hψ.2.fderiv_apply (𝕜 := ℝ) v
  have i1 : Integrable fun x => fderiv ℝ (φ : E3 → ℝ) x v * ψ x := (cφ'.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have i2 : Integrable fun x => (φ : E3 → ℝ) x * fderiv ℝ ψ x v := (hφ.continuous.mul cψ').integrable_of_hasCompactSupport sψ'.mul_left
  have i3 : Integrable fun x => (φ : E3 → ℝ) x * ψ x := (hφ.continuous.mul hψ.1.continuous).integrable_of_hasCompactSupport hψ.2.mul_left
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i1 i2 i3 (fun x _ => hφ.differentiable one_ne_zero x)
    (fun x _ => hψ.1.differentiable (by simp) x)
  rw [integral_test_mul hL cψ' sψ' φ.2.2.1 hφ.continuous.locallyIntegrable,
    integral_test_mul hL hψ.1.continuous hψ.2 (φ.2.2.1.fderiv.comp fun l => l v) cφ'.locallyIntegrable] at h1
  have e : ∀ x, ⟪gradient (φ : E3 → ℝ) x, layerSum L ψ x • v⟫ = layerSum L ψ x * fderiv ℝ (φ : E3 → ℝ) x v := fun x => by
    rw [real_inner_smul_right, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [e]
  linarith

/-- The mean of the vertical derivative of a test function on the cell is zero. -/
theorem cellTests_vertical (hL : 0 < L) (φ : cellTests L) {k : ℝ → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    ∫ x in layerCell L, ⟪gradient (φ : E3 → ℝ) x, k (x 2) • ez⟫ = 0 := by
  have cφ' : Continuous fun x => fderiv ℝ (φ : E3 → ℝ) x ez := (φ.2.1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have e : ∀ x, ⟪gradient (φ : E3 → ℝ) x, k (x 2) • ez⟫ = k (x 2) * fderiv ℝ (φ : E3 → ℝ) x ez := fun x => by
    rw [real_inner_smul_right, gradient, InnerProductSpace.toDual_symm_apply]
  simp only [e]
  rw [integral_cell_height_mul hL cφ'.locallyIntegrable hk hc]
  have h1 : ∀ z, planeMean L (fun x => fderiv ℝ (φ : E3 → ℝ) x ez) z = 0 := fun z => by
    rw [← (planeMean_hasDerivAt φ.2.1 z).deriv, show planeMean L (φ : E3 → ℝ) = fun _ => 0 from funext φ.2.2.2.2]; simp
  simp [h1]

theorem cellTests_mean (hL : 0 < L) (φ : cellTests L) {k : ℝ → ℝ} (hk : Continuous k) (hc : HasCompactSupport k) :
    ∫ x in layerCell L, k (x 2) * (φ : E3 → ℝ) x = 0 := by
  rw [integral_cell_height_mul hL φ.2.1.continuous.locallyIntegrable hk hc]
  simp [φ.2.2.2.2]

end MagneticThreshold

end
