/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.LayerSobolev
public import MagneticThreshold.Proofs.LayerRiesz

/-! # The equation of the potential in the Hilbert space of the cell -/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ}

theorem planeMean_add_cont {f g : E3 → ℝ} (hf : Continuous f) (hg : Continuous g) (z : ℝ) :
    planeMean L (fun x => f x + g x) z = planeMean L f z + planeMean L g z := by
  unfold planeMean
  rw [integral_add (plane_integrable hf z) (plane_integrable hg z), mul_add]

theorem planeMean_smul (c : ℝ) (f : E3 → ℝ) (z : ℝ) : planeMean L (fun x => c * f x) z = c * planeMean L f z := by
  unfold planeMean
  rw [integral_const_mul]; ring

/-- The test functions on the cell: periodic, differentiable, zero for large `|z|`, with the mean zero on each plane. -/
def cellTests (L : ℝ) : Submodule ℝ (E3 → ℝ) where
  carrier := {φ | ContDiff ℝ 1 φ ∧ IsLayerPeriodic L φ ∧ HeightBdd φ ∧ ∀ z, planeMean L φ z = 0}
  add_mem' := by
    rintro f g ⟨h1, h2, ⟨R, hR⟩, h4⟩ ⟨k1, k2, ⟨R', hR'⟩, k4⟩
    refine ⟨h1.add k1, h2.comp₂ k2 fun a b => a + b, ⟨max R R', fun x hx => ?_⟩, fun z => ?_⟩
    · by_contra hne
      have h5 : f x = 0 := by by_contra h; exact hne ((hR x h).trans (le_max_left _ _))
      have h6 : g x = 0 := by by_contra h; exact hne ((hR' x h).trans (le_max_right _ _))
      exact hx (by simp [h5, h6])
    · have := planeMean_add_cont (L := L) h1.continuous k1.continuous z
      rw [h4, k4, add_zero] at this
      exact this
  zero_mem' := ⟨contDiff_const, fun _ => ⟨rfl, rfl⟩, ⟨0, fun x hx => absurd rfl hx⟩, fun z => by simp [planeMean]⟩
  smul_mem' := by
    rintro c f ⟨h1, h2, ⟨R, hR⟩, h4⟩
    refine ⟨h1.const_smul c, h2.comp fun a => c * a, ⟨R, fun x hx => hR x (right_ne_zero_of_mul hx)⟩, fun z => ?_⟩
    have := planeMean_smul (L := L) c f z
    rw [h4, mul_zero] at this
    exact this

theorem cellTests_val (φ : cellTests L) : MemLp (φ : E3 → ℝ) 2 (volume.restrict (layerCell L)) := memLp_cell φ.2.1.continuous φ.2.2.2.1 2

theorem cellTests_grad (φ : cellTests L) : MemLp (gradient (φ : E3 → ℝ)) 2 (volume.restrict (layerCell L)) :=
  memLp_cell (gradient_continuous φ.2.1) φ.2.2.2.1.gradient 2

/-- The test function as an element of `L²` of the cell. -/
def valL (L : ℝ) : cellTests L →ₗ[ℝ] Lp ℝ 2 (volume.restrict (layerCell L)) where
  toFun φ := (cellTests_val φ).toLp φ
  map_add' φ ψ := MemLp.toLp_add (cellTests_val φ) (cellTests_val ψ)
  map_smul' c φ := MemLp.toLp_const_smul c (cellTests_val φ)

theorem toLp_eq_of_eq {E : Type*} [NormedAddCommGroup E] {μ : Measure E3} {f g k : E3 → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hk : MemLp k 2 μ)
    (e : ∀ x, k x = f x + g x) : hk.toLp k = hf.toLp f + hg.toLp g := by
  have h1 : k = f + g := funext e
  subst h1
  exact MemLp.toLp_add hf hg

theorem toLp_smul_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure E3} {f k : E3 → E} (c : ℝ) (hf : MemLp f 2 μ) (hk : MemLp k 2 μ)
    (e : ∀ x, k x = c • f x) : hk.toLp k = c • hf.toLp f := by
  have h1 : k = c • f := funext e
  subst h1
  exact MemLp.toLp_const_smul c hf

theorem gradient_add_apply {f g : E3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E3) :
    gradient (fun x => f x + g x) x = gradient f x + gradient g x := by
  have h := fderiv_fun_add (hf x) (hg x)
  unfold gradient
  rw [h, map_add]

theorem gradient_smul_apply {f : E3 → ℝ} (hf : Differentiable ℝ f) (c : ℝ) (x : E3) : gradient (fun x => c * f x) x = c • gradient f x := by
  have h : fderiv ℝ (fun x => c * f x) x = c • fderiv ℝ f x := fderiv_const_mul (hf x) c
  unfold gradient
  rw [h, map_smul]

theorem cellTests_coe_add (φ ψ : cellTests L) : ((φ + ψ : cellTests L) : E3 → ℝ) = fun x => (φ : E3 → ℝ) x + (ψ : E3 → ℝ) x := by
  rw [Submodule.coe_add]; rfl

theorem cellTests_coe_smul (c : ℝ) (φ : cellTests L) : ((c • φ : cellTests L) : E3 → ℝ) = fun x => c * (φ : E3 → ℝ) x := by
  rw [Submodule.coe_smul]; rfl

theorem cellTests_grad_add (φ ψ : cellTests L) (x : E3) :
    gradient ((φ + ψ : cellTests L) : E3 → ℝ) x = gradient (φ : E3 → ℝ) x + gradient (ψ : E3 → ℝ) x := by
  have h1 : Differentiable ℝ (φ : E3 → ℝ) := φ.2.1.differentiable one_ne_zero
  have h2 : Differentiable ℝ (ψ : E3 → ℝ) := ψ.2.1.differentiable one_ne_zero
  rw [cellTests_coe_add]
  exact gradient_add_apply h1 h2 x

theorem cellTests_grad_smul (c : ℝ) (φ : cellTests L) (x : E3) :
    gradient ((c • φ : cellTests L) : E3 → ℝ) x = c • gradient (φ : E3 → ℝ) x := by
  have h1 : Differentiable ℝ (φ : E3 → ℝ) := φ.2.1.differentiable one_ne_zero
  rw [cellTests_coe_smul]
  exact gradient_smul_apply h1 c x

/-- The gradient of the test function as an element of `L²` of the cell. -/
def gradVal (φ : cellTests L) : Lp E3 2 (volume.restrict (layerCell L)) := (cellTests_grad φ).toLp (gradient (φ : E3 → ℝ))

theorem gradVal_add (φ ψ : cellTests L) : gradVal (φ + ψ) = gradVal φ + gradVal ψ := by
  unfold gradVal
  exact toLp_eq_of_eq (cellTests_grad φ) (cellTests_grad ψ) (cellTests_grad (φ + ψ)) (cellTests_grad_add φ ψ)

theorem gradVal_smul (c : ℝ) (φ : cellTests L) : gradVal (c • φ) = c • gradVal φ := by
  unfold gradVal
  exact toLp_smul_of_eq c (cellTests_grad φ) (cellTests_grad (c • φ)) (cellTests_grad_smul c φ)

/-- The gradient of the test function as a linear map to `L²` of the cell. -/
def gradL (L : ℝ) : cellTests L →ₗ[ℝ] Lp E3 2 (volume.restrict (layerCell L)) where
  toFun := gradVal
  map_add' := gradVal_add
  map_smul' := gradVal_smul

theorem layer_norm_toLp_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure E3} {f : E3 → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem valL_le (hL : 0 < L) (φ : cellTests L) : ‖valL L φ‖ ≤ 2 * L * ‖gradL L φ‖ := by
  have h1 := cell_poincare hL φ.2.1 φ.2.2.2.1 φ.2.2.2.2
  have h2 : ‖valL L φ‖ ^ 2 = ∫ x in layerCell L, (φ : E3 → ℝ) x ^ 2 := by
    rw [show valL L φ = (cellTests_val φ).toLp φ from rfl, layer_norm_toLp_sq]; simp only [Real.norm_eq_abs, sq_abs]
  have h3 : ‖gradL L φ‖ ^ 2 = ∫ x in layerCell L, ‖gradient (φ : E3 → ℝ) x‖ ^ 2 := layer_norm_toLp_sq (cellTests_grad φ)
  rw [← h2, ← h3] at h1
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [mul_nonneg (sq_nonneg L) (sq_nonneg ‖gradL L φ‖)]

/-- The functional of the density is bounded by the norm of the gradient. -/
theorem density_functional (hL : 0 < L) {ρ : E3 → ℝ} (hρ : MemLp ρ (6 / 5) (volume.restrict (layerCell L))) :
    ∃ C : ℝ, ∀ φ : cellTests L, |∫ x in layerCell L, ρ x * (φ : E3 → ℝ) x| ≤ C * ‖gradL L φ‖ := by
  obtain ⟨K, hK⟩ := cell_sobolev hL
  have : ENNReal.HolderTriple (6 / 5) 6 1 := ⟨by
    rw [ENNReal.inv_div (by simp) (by simp), inv_one, ← one_div, ENNReal.div_add_div_same]
    norm_num
    exact ENNReal.div_self (by simp) (by simp)⟩
  refine ⟨(eLpNorm ρ (6 / 5) (volume.restrict (layerCell L))).toReal * (K * (1 + 2 * L)), fun φ => ?_⟩
  have h1 := hK φ φ.2.1 φ.2.2.1 φ.2.2.2.1
  have m1 := cellTests_val φ
  have m2 := cellTests_grad φ
  have m6 : MemLp (φ : E3 → ℝ) 6 (volume.restrict (layerCell L)) := memLp_cell φ.2.1.continuous φ.2.2.2.1 6
  have h2 : (eLpNorm (φ : E3 → ℝ) 6 (volume.restrict (layerCell L))).toReal ≤ K * (1 + 2 * L) * ‖gradL L φ‖ := by
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.mpr ⟨m2.ne, m1.ne⟩)) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_add m2.ne m1.ne, ENNReal.coe_toReal] at h3
    have e1 : (eLpNorm (gradient (φ : E3 → ℝ)) 2 (volume.restrict (layerCell L))).toReal = ‖gradL L φ‖ := (Lp.norm_toLp _ m2).symm
    have e2 : (eLpNorm (φ : E3 → ℝ) 2 (volume.restrict (layerCell L))).toReal = ‖valL L φ‖ := (Lp.norm_toLp _ m1).symm
    rw [e1, e2] at h3
    calc _ ≤ _ := h3
      _ ≤ K * (‖gradL L φ‖ + 2 * L * ‖gradL L φ‖) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (valL_le hL φ)) K.coe_nonneg
      _ = _ := by ring
  have h4 : eLpNorm (ρ • (φ : E3 → ℝ)) 1 (volume.restrict (layerCell L)) ≤
      eLpNorm ρ (6 / 5) (volume.restrict (layerCell L)) * eLpNorm (φ : E3 → ℝ) 6 (volume.restrict (layerCell L)) :=
    eLpNorm_smul_le_mul_eLpNorm hρ.aestronglyMeasurable m6.aestronglyMeasurable
  have h5 : |∫ x in layerCell L, ρ x * (φ : E3 → ℝ) x| ≤ (eLpNorm (ρ • (φ : E3 → ℝ)) 1 (volume.restrict (layerCell L))).toReal := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    rw [eLpNorm_one_eq_lintegral_enorm (hρ.aestronglyMeasurable.smul m6.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr fun x => ?_
    rw [ofReal_norm_eq_enorm]; rfl
  have h6 := ENNReal.toReal_mono (ENNReal.mul_ne_top hρ.ne m6.ne) h4
  rw [ENNReal.toReal_mul] at h6
  calc _ ≤ _ := h5.trans h6
    _ ≤ (eLpNorm ρ (6 / 5) (volume.restrict (layerCell L))).toReal * (K * (1 + 2 * L) * ‖gradL L φ‖) :=
        mul_le_mul_of_nonneg_left h2 ENNReal.toReal_nonneg
    _ = _ := by ring

theorem density_integrable {ρ : E3 → ℝ} (hρ : LocallyIntegrable ρ) {φ : E3 → ℝ} (hφ : Continuous φ) (hz : HeightBdd φ) :
    IntegrableOn (fun x => ρ x * φ x) (layerCell L) := by
  obtain ⟨R, hR⟩ := hz
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E3) (L + L + |R|)).exists_bound_of_continuousOn hφ.continuousOn
  have h1 : IntegrableOn ρ (layerCell L ∩ {x : E3 | |x 2| ≤ R}) :=
    (hρ.integrableOn_isCompact (isCompact_closedBall 0 (L + L + |R|))).mono_set (cell_slab_subset R)
  have h2 : IntegrableOn (fun x => ρ x * φ x) (layerCell L ∩ {x : E3 | |x 2| ≤ R}) :=
    Integrable.mul_bdd (c := C) h1 hφ.aestronglyMeasurable
      ((ae_restrict_iff' ((measurableSet_layerCell L).inter (measurableSet_slab R))).mpr (ae_of_all _ fun x hx => hC x (cell_slab_subset R hx)))
  exact (integrableOn_iff_integrable_of_support_subset (μ := volume.restrict (layerCell L)) (s := {x : E3 | |x 2| ≤ R})
    (f := fun x => ρ x * φ x) fun x hx => hR x (right_ne_zero_of_mul hx)).mp (by
      rw [IntegrableOn, Measure.restrict_restrict (measurableSet_slab R), inter_comm]; exact h2)

/-- The solution in the Hilbert space, as a limit of test functions. -/
theorem exists_cell_solution (hL : 0 < L) {ρ : E3 → ℝ} (hρ : MemLp ρ (6 / 5) (volume.restrict (layerCell L))) (hρl : LocallyIntegrable ρ) (c : ℝ) :
    ∃ (u : Lp ℝ 2 (volume.restrict (layerCell L))) (V : Lp E3 2 (volume.restrict (layerCell L))) (φ : ℕ → cellTests L),
      Tendsto (fun n => valL L (φ n)) atTop (𝓝 u) ∧ Tendsto (fun n => gradL L (φ n)) atTop (𝓝 V) ∧
        ∀ ψ : cellTests L, ⟪V, gradL L ψ⟫ = c * ∫ x in layerCell L, ρ x * (ψ : E3 → ℝ) x := by
  obtain ⟨C, hC⟩ := density_functional hL hρ
  have hi : ∀ φ : cellTests L, IntegrableOn (fun x => ρ x * (φ : E3 → ℝ) x) (layerCell L) := fun φ => density_integrable hρl φ.2.1.continuous φ.2.2.2.1
  let l : cellTests L →ₗ[ℝ] ℝ :=
    { toFun := fun φ => c * ∫ x in layerCell L, ρ x * (φ : E3 → ℝ) x
      map_add' := fun φ ψ => by
        rw [← mul_add, ← integral_add (hi φ) (hi ψ)]
        congr 1
        exact integral_congr_ae (ae_of_all _ fun x => by simp only [Submodule.coe_add, Pi.add_apply]; ring)
      map_smul' := fun a φ => by
        have h1 : ∫ x in layerCell L, ρ x * ((a • φ : cellTests L) : E3 → ℝ) x = a * ∫ x in layerCell L, ρ x * (φ : E3 → ℝ) x := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          show ρ x * (a * (φ : E3 → ℝ) x) = a * (ρ x * (φ : E3 → ℝ) x)
          ring
        rw [RingHom.id_apply, smul_eq_mul, h1]; ring }
  have hl : ∀ φ, |l φ| ≤ |c| * C * ‖gradL L φ‖ := fun φ => by
    show |c * _| ≤ _
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC φ) (abs_nonneg c)
  obtain ⟨V, hV, φ, hφ⟩ := riesz_tests (gradL L) l hl
  have h1 : CauchySeq fun n => valL L (φ n) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hφ.cauchySeq (ε / (2 * L)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h2 := hN n hn
    rw [dist_eq_norm, ← map_sub, lt_div_iff₀ (by positivity)] at h2
    rw [dist_eq_norm, ← map_sub]
    calc _ ≤ _ := valL_le hL _
      _ < ε := by linarith
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete h1
  exact ⟨u, V, φ, hu, hφ, hV⟩

end MagneticThreshold

end
