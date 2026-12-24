/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerPer

/-! # The cell as a product of the plane cell and the vertical axis -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ}

@[simp] theorem overPoint_zero (ξ : E2) (z : ℝ) : overPoint ξ z 0 = ξ 0 := by simp [overPoint]
@[simp] theorem overPoint_one (ξ : E2) (z : ℝ) : overPoint ξ z 1 = ξ 1 := by simp [overPoint]
@[simp] theorem overPoint_two (ξ : E2) (z : ℝ) : overPoint ξ z 2 = z := by simp [overPoint]

/-- The plane times the vertical axis is the space. -/
def overEquiv : E2 × ℝ ≃ᵐ E3 :=
  MeasurableEquiv.prodComm.trans (((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))))

theorem overEquiv_apply (p : E2 × ℝ) : overEquiv p = overPoint p.1 p.2 := by
  ext i
  fin_cases i <;> rfl

theorem overEquiv_measurePreserving : MeasurePreserving overEquiv (volume.prod volume) volume := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodComm : E2 × ℝ ≃ᵐ ℝ × E2) (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
  have h2 : MeasurePreserving ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) ((volume : Measure ℝ).prod (volume : Measure E2))
      (volume.prod volume) := (MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  have h4 := PiLp.volume_preserving_toLp (Fin 3)
  exact h4.comp (h3.comp (h2.comp h1))

/-- The cell is the product of the plane cell and the axis. -/
theorem overEquiv_cell (L : ℝ) : MeasurePreserving overEquiv ((volume.restrict (planeCell L)).prod volume) (volume.restrict (layerCell L)) := by
  have h := overEquiv_measurePreserving.restrict_preimage_emb overEquiv.measurableEmbedding (layerCell L)
  have e : overEquiv ⁻¹' layerCell L = planeCell L ×ˢ univ := by
    ext p
    simp only [mem_preimage, overEquiv_apply, layerCell, planeCell, Set.mem_ofPred_eq, overPoint_zero, overPoint_one, mem_prod, mem_univ, and_true]
  rwa [e, ← Measure.prod_restrict, Measure.restrict_univ] at h

theorem volume_planeCell (hL : 0 < L) : volume.real (planeCell L) = L ^ 2 := by
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) volume volume := PiLp.volume_preserving_toLp (Fin 2)
  rw [measureReal_def, ← h1.measure_preimage_equiv]
  have e : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ⁻¹' planeCell L = Set.pi univ fun _ => Ico 0 L := by
    ext ξ
    simp [planeCell, Fin.forall_fin_two]
  rw [e, Real.volume_pi_Ico_toReal (fun _ => hL.le)]
  simp [sq]

theorem volume_planeCell_lt_top (L : ℝ) : volume (planeCell L) < (⊤ : ℝ≥0∞) := by
  have h : planeCell L ⊆ Metric.closedBall 0 (2 * |L|) := by
    intro ξ hξ
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h0 : |ξ 0| ≤ |L| := by rw [abs_of_nonneg hξ.1.1]; exact hξ.1.2.le.trans (le_abs_self L)
    have h1 : |ξ 1| ≤ |L| := by rw [abs_of_nonneg hξ.2.1]; exact hξ.2.2.le.trans (le_abs_self L)
    simp only [Real.norm_eq_abs]
    nlinarith [abs_nonneg (ξ 0), abs_nonneg (ξ 1), abs_nonneg L]
  exact (measure_mono h).trans_lt measure_closedBall_lt_top

instance (L : ℝ) : IsFiniteMeasure ((volume : Measure E2).restrict (planeCell L)) := ⟨by simpa using volume_planeCell_lt_top L⟩

/-- Almost everywhere in the cell is almost everywhere on almost every plane. -/
theorem ae_cell_iff {p : E3 → Prop} (h : ∀ᵐ x ∂volume.restrict (layerCell L), p x) :
    ∀ᵐ z : ℝ, ∀ᵐ ξ ∂volume.restrict (planeCell L), p (overPoint ξ z) := by
  have h1 : ∀ᵐ q ∂(volume.restrict (planeCell L)).prod (volume : Measure ℝ), p (overPoint q.1 q.2) := by
    have := (overEquiv_cell L).quasiMeasurePreserving.ae h
    simpa only [overEquiv_apply] using this
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure E2).restrict (planeCell L))).quasiMeasurePreserving.ae h1
  exact Measure.ae_ae_of_ae_prod h2

theorem planeMean_congr_ae {f g : E3 → ℝ} (h : f =ᵐ[volume.restrict (layerCell L)] g) : planeMean L f =ᵐ[volume] planeMean L g := by
  filter_upwards [ae_cell_iff h] with z hz
  unfold planeMean
  rw [integral_congr_ae hz]

section Integrable

variable {E : Type*} [NormedAddCommGroup E]

theorem integrableOn_cell_iff {g : E3 → E} : IntegrableOn g (layerCell L) ↔
    Integrable (fun q : E2 × ℝ => g (overPoint q.1 q.2)) ((volume.restrict (planeCell L)).prod volume) := by
  rw [IntegrableOn, ← (overEquiv_cell L).integrable_comp_emb overEquiv.measurableEmbedding]
  simp only [Function.comp_def, overEquiv_apply]

theorem IntegrableOn.plane_ae {g : E3 → E} (h : IntegrableOn g (layerCell L)) : ∀ᵐ z : ℝ, IntegrableOn (fun ξ => g (overPoint ξ z)) (planeCell L) :=
  (integrableOn_cell_iff.mp h).prod_left_ae

theorem planeMean_integrable {g : E3 → ℝ} (h : IntegrableOn g (layerCell L)) : Integrable (planeMean L g) :=
  (integrableOn_cell_iff.mp h).integral_prod_right.const_mul _

theorem integral_planeMean (hL : 0 < L) {g : E3 → ℝ} (h : IntegrableOn g (layerCell L)) :
    ∫ x in layerCell L, g x = L ^ 2 * ∫ z, planeMean L g z := by
  unfold planeMean
  rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← (overEquiv_cell L).integral_comp overEquiv.measurableEmbedding]
  simp only [overEquiv_apply]
  exact integral_prod_symm _ (integrableOn_cell_iff.mp h)

theorem planeMean_height_mul (L : ℝ) (φ : ℝ → ℝ) (g : E3 → ℝ) (z : ℝ) : planeMean L (fun x => φ (x 2) * g x) z = φ z * planeMean L g z := by
  unfold planeMean
  simp only [overPoint_two, integral_const_mul]
  ring

theorem planeMean_const (hL : 0 < L) (c z : ℝ) : planeMean L (fun _ => c) z = c := by
  unfold planeMean
  rw [setIntegral_const, volume_planeCell hL, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

theorem planeMean_height (hL : 0 < L) (f : ℝ → ℝ) (z : ℝ) : planeMean L (fun x => f (x 2)) z = f z := by
  have := planeMean_const hL (f z) z
  unfold planeMean at this ⊢
  simpa only [overPoint_two] using this

/-- The integral over the cell of a function of the height. -/
theorem integrableOn_height {f : ℝ → ℝ} (h : Integrable f) : IntegrableOn (fun x : E3 => f (x 2)) (layerCell L) := by
  rw [integrableOn_cell_iff]
  simp only [overPoint_two]
  exact h.comp_snd _

theorem integral_height (hL : 0 < L) {f : ℝ → ℝ} (h : Integrable f) : ∫ x in layerCell L, f (x 2) = L ^ 2 * ∫ z, f z := by
  rw [integral_planeMean hL (integrableOn_height h)]
  simp only [planeMean_height hL]

/-- The cell between two heights is bounded. -/
theorem cell_slab_subset (R : ℝ) : layerCell L ∩ {x : E3 | |x 2| ≤ R} ⊆ Metric.closedBall 0 (L + L + |R|) := by
  intro x hx
  rw [mem_closedBall_zero_iff]
  have h0 : |x 0| ≤ L := by rw [abs_of_nonneg hx.1.1.1]; exact hx.1.1.2.le
  have h1 : |x 1| ≤ L := by rw [abs_of_nonneg hx.1.2.1]; exact hx.1.2.2.le
  have h2 : |x 2| ≤ |R| := le_trans hx.2 (le_abs_self R)
  refine le_trans ?_ (add_le_add (add_le_add h0 h1) h2)
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
    mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]

theorem measurableSet_slab (R : ℝ) : MeasurableSet {x : E3 | |x 2| ≤ R} :=
  measurableSet_le (by fun_prop : Measurable fun x : E3 => |x 2|) measurable_const

/-- A locally integrable function times a bounded function of the height that vanishes far away is integrable on the cell. -/
theorem integrableOn_cell_height_mul {g : E3 → ℝ} (hg : LocallyIntegrable g) {φ : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun x => φ (x 2) * g x) (layerCell L) := by
  obtain ⟨R, -, hR⟩ := hc.exists_norm_le
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hφ
  have h1 : IntegrableOn g (layerCell L ∩ {x : E3 | |x 2| ≤ R}) :=
    (hg.integrableOn_isCompact (isCompact_closedBall 0 (L + L + |R|))).mono_set (cell_slab_subset R)
  have h2 : IntegrableOn (fun x => φ (x 2) * g x) (layerCell L ∩ {x : E3 | |x 2| ≤ R}) :=
    h1.bdd_mul (hφ.comp (by fun_prop : Continuous fun x : E3 => x 2)).aestronglyMeasurable (ae_of_all _ fun x => hC (x 2))
  have h3 := (integrableOn_iff_integrable_of_support_subset (μ := volume.restrict (layerCell L)) (s := {x : E3 | |x 2| ≤ R})
    (f := fun x => φ (x 2) * g x) fun x hx => hR (x 2) (left_ne_zero_of_mul hx)).mp (by
      rw [IntegrableOn, Measure.restrict_restrict (measurableSet_slab R), inter_comm]; exact h2)
  exact h3

theorem planeMean_locallyIntegrable {g : E3 → ℝ} (hg : LocallyIntegrable g) :
    LocallyIntegrable (planeMean L g) ∧ ∀ᵐ z : ℝ, IntegrableOn (fun ξ => g (overPoint ξ z)) (planeCell L) := by
  have key : ∀ n : ℕ, ∃ b : ContDiffBump (0 : ℝ), b.rIn = n + 1 := fun n => ⟨⟨n + 1, n + 2, by positivity, by linarith⟩, rfl⟩
  choose b hb using key
  have h1 : ∀ n : ℕ, ∀ t : ℝ, |t| ≤ n + 1 → b n t = 1 := by
    intro n t ht
    apply (b n).one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, hb]; exact ht
  have h2 : ∀ n : ℕ, IntegrableOn (fun x : E3 => b n (x 2) * g x) (layerCell L) := fun n =>
    integrableOn_cell_height_mul hg (b n).continuous (b n).hasCompactSupport
  constructor
  · intro z
    obtain ⟨n, hn⟩ := exists_nat_ge |z|
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
    refine ((planeMean_integrable (h2 n)).integrableOn (s := Metric.ball z 1)).congr_fun (fun t ht => ?_) measurableSet_ball
    simp only
    rw [planeMean_height_mul, h1 n t, one_mul]
    rw [Metric.mem_ball, Real.dist_eq] at ht
    have := abs_sub_abs_le_abs_sub t z
    linarith
  · have h3 := ae_all_iff.mpr fun n => IntegrableOn.plane_ae (h2 n)
    filter_upwards [h3] with z hz
    obtain ⟨n, hn⟩ := exists_nat_ge |z|
    refine (hz n).congr_fun (fun ξ _ => ?_) (measurableSet_planeCell L)
    simp only [overPoint_two]
    rw [h1 n z (by linarith), one_mul]

theorem integral_cell_height_mul (hL : 0 < L) {g : E3 → ℝ} (hg : LocallyIntegrable g) {φ : ℝ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    ∫ x in layerCell L, φ (x 2) * g x = L ^ 2 * ∫ z, φ z * planeMean L g z := by
  rw [integral_planeMean hL (integrableOn_cell_height_mul hg hφ hc)]
  simp only [planeMean_height_mul]

end Integrable

/-- The mean over the planes of a field with a weak divergence. -/
theorem HasWeakDiv.planeMean_deriv (hL : 0 < L) {F : E3 → E3} {f : E3 → ℝ} (h : HasWeakDiv F f) (hF : IsLayerPeriodic L F) (hf : IsLayerPeriodic L f)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ z, deriv φ z * planeMean L (fun x => F x 2) z = -∫ z, φ z * planeMean L f z := by
  obtain ⟨R, -, hR⟩ := hc.exists_norm_le
  have h1 := h.periodic_test hL hF hf (φ := fun x => φ (x 2)) (hφ.comp (by fun_prop)) (isLayerPeriodic_height L φ) ⟨R, fun x hx => hR _ hx⟩
  have hD : ∀ x : E3, ∀ v : E3, fderiv ℝ (fun x : E3 => φ (x 2)) x v = deriv φ (x 2) * v 2 := by
    intro x v
    have h2 : HasFDerivAt (fun x : E3 => x 2) (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) x := (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
    have h3 := ((hφ.differentiable (by simp) (x 2)).hasDerivAt).comp_hasFDerivAt x h2
    have h4 : fderiv ℝ (fun x : E3 => φ (x 2)) x = deriv φ (x 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) := h3.fderiv
    rw [h4]; simp
  have hF2 : LocallyIntegrable fun x => F x 2 := fun x => by
    obtain ⟨s, hs, hi⟩ := h.1 x
    exact ⟨s, hs, (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).integrable_comp hi⟩
  simp_rw [hD, mul_comm (f _)] at h1
  rw [integral_cell_height_mul hL hF2 (hφ.continuous_deriv (by simp)) hc.deriv, integral_cell_height_mul hL h.2.1 hφ.continuous hc,
    ← mul_neg] at h1
  exact mul_left_cancel₀ (by positivity) h1

end MagneticThreshold

end
