/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Periodic functions and sums over the lattice of the layer -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {L : ℝ} {F : Type*}

/-- The vector of the lattice with the numbers `k`. -/
def layerShift (L : ℝ) (k : ℤ × ℤ) : E3 := !₂[k.1 * L, k.2 * L, 0]

@[simp] theorem layerShift_apply_zero (L : ℝ) (k : ℤ × ℤ) : layerShift L k 0 = k.1 * L := by simp [layerShift]
@[simp] theorem layerShift_apply_one (L : ℝ) (k : ℤ × ℤ) : layerShift L k 1 = k.2 * L := by simp [layerShift]
@[simp] theorem layerShift_apply_two (L : ℝ) (k : ℤ × ℤ) : layerShift L k 2 = 0 := by simp [layerShift]

theorem layerShift_eq (L : ℝ) (k : ℤ × ℤ) :
    layerShift L k = k.1 • (EuclideanSpace.single 0 L : E3) + k.2 • (EuclideanSpace.single 1 L : E3) := by
  ext i; fin_cases i <;> simp [layerShift]

theorem layerShift_add (L : ℝ) (k m : ℤ × ℤ) : layerShift L (k + m) = layerShift L k + layerShift L m := by
  ext i; fin_cases i <;> simp [layerShift, add_mul]

theorem IsLayerPeriodic.shift {f : E3 → F} (hf : IsLayerPeriodic L f) (x : E3) (k : ℤ × ℤ) : f (x + layerShift L k) = f x := by
  have h₀ : Function.Periodic f (EuclideanSpace.single 0 L : E3) := fun x => (hf x).1
  have h₁ : Function.Periodic f (EuclideanSpace.single 1 L : E3) := fun x => (hf x).2
  rw [layerShift_eq, ← add_assoc, h₁.zsmul, h₀.zsmul]

theorem isLayerPeriodic_of_shift {f : E3 → F} (hf : ∀ x k, f (x + layerShift L k) = f x) : IsLayerPeriodic L f := by
  intro x
  constructor
  · have h := hf x (1, 0); rwa [layerShift_eq, one_zsmul, zero_zsmul, add_zero] at h
  · have h := hf x (0, 1); rwa [layerShift_eq, one_zsmul, zero_zsmul, zero_add] at h

theorem isLayerPeriodic_height (L : ℝ) (f : ℝ → F) : IsLayerPeriodic L (fun x : E3 => f (x 2)) := by
  intro x; constructor <;> simp

theorem IsLayerPeriodic.comp {G : Type*} {f : E3 → F} (hf : IsLayerPeriodic L f) (g : F → G) : IsLayerPeriodic L (fun x => g (f x)) :=
  fun x => ⟨by simp only [(hf x).1], by simp only [(hf x).2]⟩

theorem IsLayerPeriodic.comp₂ {G H : Type*} {f : E3 → F} {f' : E3 → G} (hf : IsLayerPeriodic L f) (hf' : IsLayerPeriodic L f') (g : F → G → H) :
    IsLayerPeriodic L (fun x => g (f x) (f' x)) :=
  fun x => ⟨by simp only [(hf x).1, (hf' x).1], by simp only [(hf x).2, (hf' x).2]⟩

theorem IsLayerPeriodic.fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E3 → E} (hf : IsLayerPeriodic L f) :
    IsLayerPeriodic L (fderiv ℝ f) := by
  intro x
  constructor
  · rw [← fderiv_comp_add_right]; congr 1; funext y; exact (hf y).1
  · rw [← fderiv_comp_add_right]; congr 1; funext y; exact (hf y).2

/-- The sum of all translates of `f`. -/
def layerSum (L : ℝ) [AddCommMonoid F] [TopologicalSpace F] (f : E3 → F) (x : E3) : F := ∑' k : ℤ × ℤ, f (x + layerShift L k)

/-- `f` vanishes far from the vertical axis. -/
def PlaneBdd [Zero F] (f : E3 → F) : Prop := ∃ R : ℝ, ∀ x, f x ≠ 0 → |x 0| ≤ R ∧ |x 1| ≤ R

theorem abs_apply_le (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i

theorem PlaneBdd.of_bounded [Zero F] {f : E3 → F} {R : ℝ} (h : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) : PlaneBdd f :=
  ⟨R, fun x hx => ⟨(abs_apply_le x 0).trans (h x hx), (abs_apply_le x 1).trans (h x hx)⟩⟩

theorem _root_.HasCompactSupport.exists_norm_le {E : Type*} [NormedAddCommGroup E] [Zero F] {f : E → F} (h : HasCompactSupport f) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x, f x ≠ 0 → ‖x‖ ≤ R := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_closedBall 0
  exact ⟨max R 0, le_max_right _ _, fun x hx => (mem_closedBall_zero_iff.mp (hR (subset_tsupport _ hx))).trans (le_max_left _ _)⟩

theorem _root_.HasCompactSupport.planeBdd [Zero F] {f : E3 → F} (h : HasCompactSupport f) : PlaneBdd f := by
  obtain ⟨R, -, hR⟩ := h.exists_norm_le
  exact PlaneBdd.of_bounded hR

theorem PlaneBdd.finset [Zero F] {f : E3 → F} (hL : 0 < L) (hf : PlaneBdd f) (M : ℝ) :
    ∃ S : Finset (ℤ × ℤ), ∀ x : E3, |x 0| ≤ M → |x 1| ≤ M → ∀ k ∉ S, f (x + layerShift L k) = 0 := by
  obtain ⟨R, hR⟩ := hf
  set N : ℤ := ⌈(R + M) / L⌉ with hN
  refine ⟨Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N, fun x h0 h1 k hk => ?_⟩
  by_contra hne
  obtain ⟨h2, h3⟩ := hR _ hne
  have key : ∀ (m : ℤ) (t : ℝ), |t| ≤ M → |t + m * L| ≤ R → m ∈ Finset.Icc (-N) N := by
    intro m t ht hm
    have h4 : |(m : ℝ)| * L ≤ R + M := by
      calc |(m : ℝ)| * L = |(t + m * L) - t| := by rw [add_sub_cancel_left, abs_mul, abs_of_pos hL]
        _ ≤ |t + m * L| + |t| := abs_sub _ _
        _ ≤ R + M := add_le_add hm ht
    have h5 : |(m : ℝ)| ≤ N := ((le_div_iff₀ hL).mpr h4).trans (Int.le_ceil _)
    rw [Finset.mem_Icc]
    have h6 := abs_le.mp h5
    exact ⟨by exact_mod_cast h6.1, by exact_mod_cast h6.2⟩
  apply hk
  rw [Finset.mem_product]
  exact ⟨key _ _ h0 (by simpa using h2), key _ _ h1 (by simpa using h3)⟩

theorem layerSum_eq_sum [AddCommMonoid F] [TopologicalSpace F] {f : E3 → F} {x : E3} {S : Finset (ℤ × ℤ)}
    (h : ∀ k ∉ S, f (x + layerShift L k) = 0) : layerSum L f x = ∑ k ∈ S, f (x + layerShift L k) := tsum_eq_sum h

theorem layerSum_periodic [AddCommMonoid F] [TopologicalSpace F] (L : ℝ) (f : E3 → F) : IsLayerPeriodic L (layerSum L f) := by
  refine isLayerPeriodic_of_shift fun x m => ?_
  unfold layerSum
  rw [show (fun k => f (x + layerShift L m + layerShift L k)) = fun k => f (x + layerShift L (m + k)) from
    funext fun k => by rw [add_assoc, ← layerShift_add]]
  exact (Equiv.addLeft m).tsum_eq (fun k => f (x + layerShift L k))

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem layerSum_eventually {f : E3 → E} (hL : 0 < L) (hf : PlaneBdd f) (x₀ : E3) :
    ∃ S : Finset (ℤ × ℤ), (∀ᶠ x in 𝓝 x₀, layerSum L f x = ∑ k ∈ S, f (x + layerShift L k)) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ k ∉ S, f (x + layerShift L k) = 0 := by
  obtain ⟨S, hS⟩ := hf.finset hL (‖x₀‖ + 1)
  have h : ∀ᶠ x in 𝓝 x₀, ∀ k ∉ S, f (x + layerShift L k) = 0 := by
    filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    have h1 : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have := norm_sub_norm_le x x₀
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    exact hS x ((abs_apply_le x 0).trans h1) ((abs_apply_le x 1).trans h1)
  exact ⟨S, h.mono fun x hx => layerSum_eq_sum hx, h⟩

theorem contDiff_layerSum {f : E3 → E} (hL : 0 < L) (hf : PlaneBdd f) {n : WithTop ℕ∞} (h : ContDiff ℝ n f) : ContDiff ℝ n (layerSum L f) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  obtain ⟨S, hS, -⟩ := layerSum_eventually hL hf x₀
  exact (ContDiff.sum fun _ _ => h.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq hS

theorem PlaneBdd.fderiv {f : E3 → E} (hf : PlaneBdd f) : PlaneBdd (fderiv ℝ f) := by
  obtain ⟨R, hR⟩ := hf
  refine ⟨R, fun x hx => ?_⟩
  have h1 : x ∈ closure (Function.support f) := by
    by_contra h
    apply hx
    have h2 : f =ᶠ[𝓝 x] fun _ => 0 := by
      have := (isClosed_closure (s := Function.support f)).isOpen_compl.mem_nhds h
      filter_upwards [this] with y hy
      by_contra h3
      exact hy (subset_closure h3)
    rw [h2.fderiv_eq]; simp
  have h2 : IsClosed ({y : E3 | |y 0| ≤ R} ∩ {y : E3 | |y 1| ≤ R}) :=
    (isClosed_le (by fun_prop : Continuous fun y : E3 => |y 0|) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun y : E3 => |y 1|) continuous_const)
  exact h2.closure_subset_iff.mpr (fun y hy => hR y hy) h1

theorem fderiv_layerSum {f : E3 → E} (hL : 0 < L) (hf : PlaneBdd f) (h : Differentiable ℝ f) (x : E3) :
    fderiv ℝ (layerSum L f) x = layerSum L (fderiv ℝ f) x := by
  obtain ⟨S, hS, h0⟩ := layerSum_eventually hL hf x
  have h1 : ∀ k ∉ S, fderiv ℝ f (x + layerShift L k) = 0 := by
    intro k hk
    rw [← fderiv_comp_add_right]
    have : (fun y => f (y + layerShift L k)) =ᶠ[𝓝 x] fun _ => 0 := h0.mono fun y hy => hy k hk
    rw [this.fderiv_eq]; simp
  rw [layerSum_eq_sum h1, Filter.EventuallyEq.fderiv_eq hS, fderiv_fun_sum (A := fun k y => f (y + layerShift L k)) fun k _ => (h.comp (differentiable_id.add_const (layerShift L k))).differentiableAt]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fderiv_comp_add_right]

theorem layerSum_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E3 → E →L[ℝ] G} (hL : 0 < L) (hf : PlaneBdd f) {p : E3 → E}
    (hp : IsLayerPeriodic L p) (x : E3) : layerSum L (fun x => f x (p x)) x = layerSum L f x (p x) := by
  obtain ⟨S, hS⟩ := hf.finset hL (max |x 0| |x 1|)
  have h := hS x (le_max_left _ _) (le_max_right _ _)
  rw [layerSum_eq_sum h, layerSum_eq_sum (S := S) fun k hk => by rw [h k hk]; simp, _root_.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [hp.shift]

theorem layerSum_smul {f : E3 → ℝ} (hL : 0 < L) (hf : PlaneBdd f) {p : E3 → E}
    (hp : IsLayerPeriodic L p) (x : E3) : layerSum L (fun x => f x • p x) x = layerSum L f x • p x := by
  obtain ⟨S, hS⟩ := hf.finset hL (max |x 0| |x 1|)
  have h := hS x (le_max_left _ _) (le_max_right _ _)
  rw [layerSum_eq_sum h, layerSum_eq_sum (S := S) fun k hk => by rw [h k hk]; simp, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [hp.shift]

theorem layerSum_mul {f : E3 → ℝ} (hL : 0 < L) (hf : PlaneBdd f) {p : E3 → ℝ}
    (hp : IsLayerPeriodic L p) (x : E3) : layerSum L (fun x => f x * p x) x = layerSum L f x * p x := layerSum_smul hL hf hp x

end Smooth

/-! ## The cell -/

theorem measurableSet_layerCell (L : ℝ) : MeasurableSet (layerCell L) :=
  (measurableSet_Ico.preimage (by fun_prop : Measurable fun x : E3 => x 0)).inter
    (measurableSet_Ico.preimage (by fun_prop : Measurable fun x : E3 => x 1))

theorem measurableSet_planeCell (L : ℝ) : MeasurableSet (planeCell L) :=
  (measurableSet_Ico.preimage (by fun_prop : Measurable fun x : E2 => x 0)).inter
    (measurableSet_Ico.preimage (by fun_prop : Measurable fun x : E2 => x 1))

theorem mem_shift_cell (hL : 0 < L) (x : E3) (k : ℤ × ℤ) : x + layerShift L k ∈ layerCell L ↔ k = (-⌊x 0 / L⌋, -⌊x 1 / L⌋) := by
  have key : ∀ (t : ℝ) (m : ℤ), t + m * L ∈ Ico 0 L ↔ m = -⌊t / L⌋ := by
    intro t m
    rw [eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero, ← neg_eq_iff_eq_neg, eq_comm, Int.floor_eq_iff, mem_Ico, le_div_iff₀ hL, div_lt_iff₀ hL]
    push_cast
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> linarith
    · rintro ⟨h1, h2⟩; constructor <;> linarith
  rw [Prod.ext_iff]
  simp only [layerCell, Set.mem_ofPred_eq, PiLp.add_apply, layerShift_apply_zero, layerShift_apply_one, key]

theorem exists_shift_cell (hL : 0 < L) (x : E3) : ∃ k, x + layerShift L k ∈ layerCell L := ⟨_, (mem_shift_cell hL x _).mpr rfl⟩

/-- The integral over space is the integral over the cell of the sum of the translates. -/
theorem integral_eq_layerSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hL : 0 < L) {g : E3 → E} (hg : Integrable g) (hb : PlaneBdd g) :
    IntegrableOn (layerSum L g) (layerCell L) ∧ ∫ x, g x = ∫ x in layerCell L, layerSum L g x := by
  obtain ⟨S, hS⟩ := hb.finset hL L
  have hmp : ∀ k, MeasurePreserving (fun x : E3 => x + layerShift L k) volume volume := fun k => measurePreserving_add_right volume _
  have hemb : ∀ k, MeasurableEmbedding (fun x : E3 => x + layerShift L k) := fun k => measurableEmbedding_addRight _
  have hz : ∀ x ∈ layerCell L, ∀ k ∉ S, g (x + layerShift L k) = 0 := fun x hx =>
    hS x (by rw [abs_of_nonneg hx.1.1]; exact hx.1.2.le) (by rw [abs_of_nonneg hx.2.1]; exact hx.2.2.le)
  have hi : ∀ k, IntegrableOn (fun x => g (x + layerShift L k)) (layerCell L) := fun k => ((hmp k).integrable_comp_emb (hemb k)).mpr hg |>.integrableOn
  have hsum : ∀ x ∈ layerCell L, layerSum L g x = ∑ k ∈ S, g (x + layerShift L k) := fun x hx => layerSum_eq_sum (hz x hx)
  refine ⟨(integrable_finsetSum S fun k _ => hi k).congr ((ae_restrict_iff' (measurableSet_layerCell L)).mpr (ae_of_all _ fun x hx => (hsum x hx).symm)), ?_⟩
  rw [setIntegral_congr_fun (measurableSet_layerCell L) hsum, integral_finsetSum _ fun k _ => hi k]
  let T : ℤ × ℤ → Set E3 := fun k => (fun x => x + layerShift L (-k)) ⁻¹' layerCell L
  have hT : ∀ k, MeasurableSet (T k) := fun k => (hmp (-k)).measurable (measurableSet_layerCell L)
  have hd : Pairwise (Function.onFun Disjoint T) := by
    intro k m hkm
    rw [Function.onFun, Set.disjoint_left]
    intro x h1 h2
    have h1' := (mem_shift_cell hL x _).mp h1
    have h2' := (mem_shift_cell hL x _).mp h2
    exact hkm (neg_injective (h1'.trans h2'.symm))
  have hU : ⋃ k, T k = univ := by
    rw [eq_univ_iff_forall]
    intro x
    obtain ⟨k, hk⟩ := exists_shift_cell hL x
    exact mem_iUnion.mpr ⟨-k, by simpa [T] using hk⟩
  have hT' : ∀ k, ∫ x in T k, g x = ∫ x in layerCell L, g (x + layerShift L k) := by
    intro k
    rw [← (hmp k).setIntegral_preimage_emb (hemb k)]
    congr 2
    ext x
    have : layerShift L k + layerShift L (-k) = 0 := by rw [← layerShift_add]; ext i; fin_cases i <;> simp
    simp only [T, mem_preimage, add_assoc, this, add_zero]
  have h := hasSum_integral_iUnion hT hd (hU ▸ hg.integrableOn : IntegrableOn g (⋃ k, T k) volume)
  rw [hU, setIntegral_univ] at h
  rw [← h.tsum_eq, tsum_eq_sum (s := S)]
  · exact Finset.sum_congr rfl fun k _ => hT' k
  · intro k hk
    rw [hT' k, setIntegral_congr_fun (measurableSet_layerCell L) (fun x hx => hz x hx k hk)]; simp

/-- A cut-off function in the plane. -/
theorem exists_planeBump (hL : 0 < L) : ∃ β : E3 → ℝ, ContDiff ℝ ∞ β ∧ PlaneBdd β ∧ (∀ x, 0 ≤ β x ∧ β x ≤ 1) ∧ (∀ x ∈ layerCell L, β x = 1) ∧
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ ∀ x, β x = b (x 0) * b (x 1) := by
  let b : ContDiffBump (0 : ℝ) := ⟨L, 2 * L, hL, by linarith⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  refine ⟨fun x => b (x 0) * b (x 1), ?_, ⟨2 * L, fun x hx => ?_⟩, fun x => ?_, fun x hx => ?_, b, hb, b.hasCompactSupport, fun x => rfl⟩
  · exact (hb.comp (by fun_prop : ContDiff ℝ ∞ fun x : E3 => x 0)).mul (hb.comp (by fun_prop : ContDiff ℝ ∞ fun x : E3 => x 1))
  · have h : ∀ t : ℝ, b t ≠ 0 → |t| ≤ 2 * L := by
      intro t ht
      have : t ∈ Function.support b := ht
      rw [b.support_eq, mem_ball_zero_iff] at this
      exact this.le
    exact ⟨h _ (left_ne_zero_of_mul hx), h _ (right_ne_zero_of_mul hx)⟩
  · exact ⟨mul_nonneg b.nonneg b.nonneg, by have h1 := b.le_one (x := x 0); have h2 := b.le_one (x := x 1); have h3 := b.nonneg (x := x 0); have h4 := b.nonneg (x := x 1); show b (x 0) * b (x 1) ≤ 1; nlinarith⟩
  · have h : ∀ t ∈ Ico 0 L, b t = 1 := by
      intro t ht
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2.le
    show b (x 0) * b (x 1) = 1
    rw [h _ hx.1, h _ hx.2, one_mul]

/-- A smooth function in the plane whose translates have the sum one. -/
theorem exists_planeUnity (hL : 0 < L) : ∃ Θ : E3 → ℝ, ContDiff ℝ ∞ Θ ∧ PlaneBdd Θ ∧ ∀ x, layerSum L Θ x = 1 := by
  obtain ⟨β, h1, h2, h3, h4, -⟩ := exists_planeBump hL
  have h5 : ∀ x, 0 < layerSum L β x := by
    intro x
    obtain ⟨m, hm⟩ := exists_shift_cell hL x
    obtain ⟨S, hS⟩ := h2.finset hL (max |x 0| |x 1|)
    have hS' := hS x (le_max_left _ _) (le_max_right _ _)
    rw [layerSum_eq_sum hS']
    have hmS : m ∈ S := by
      by_contra h
      have := h4 _ hm
      rw [hS' m h] at this
      exact zero_ne_one this
    calc (0 : ℝ) < β (x + layerShift L m) := by rw [h4 _ hm]; exact one_pos
      _ ≤ _ := Finset.single_le_sum (f := fun k => β (x + layerShift L k)) (fun k _ => (h3 _).1) hmS
  refine ⟨fun x => β x * (layerSum L β x)⁻¹, h1.mul ((contDiff_layerSum hL h2 h1).inv fun x => (h5 x).ne'), ?_, fun x => ?_⟩
  · obtain ⟨R, hR⟩ := h2
    exact ⟨R, fun x hx => hR x (left_ne_zero_of_mul hx)⟩
  · rw [layerSum_mul hL h2 ((layerSum_periodic L β).comp fun t => t⁻¹), mul_inv_cancel₀ (h5 x).ne']

theorem integrable_clm_apply_of_hasCompactSupport {F : E3 → E3} (hF : LocallyIntegrable F) {Φ : E3 → E3 →L[ℝ] ℝ} (hΦ : Continuous Φ)
    (hc : HasCompactSupport Φ) : Integrable (fun x => Φ x (F x)) := by
  have hn : LocallyIntegrable (fun x => ‖F x‖) := fun x => (hF x).norm
  have h1 : Integrable (fun x => ‖Φ x‖ • ‖F x‖) := hn.integrable_smul_left_of_hasCompactSupport hΦ.norm hc.norm
  refine h1.mono' ?_ (ae_of_all _ fun x => (Φ x).le_opNorm _)
  exact (ContinuousLinearMap.id ℝ (E3 →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hΦ.aestronglyMeasurable hF.aestronglyMeasurable

/-- A weak divergence of periodic functions can be tested on the cell with smooth periodic functions. -/
theorem HasWeakDiv.periodic_test (hL : 0 < L) {F : E3 → E3} {f : E3 → ℝ} (h : HasWeakDiv F f) (hF : IsLayerPeriodic L F) (hf : IsLayerPeriodic L f)
    {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hp : IsLayerPeriodic L φ) (hz : ∃ R, ∀ x, φ x ≠ 0 → |x 2| ≤ R) :
    ∫ x in layerCell L, fderiv ℝ φ x (F x) = -∫ x in layerCell L, f x * φ x := by
  obtain ⟨Θ, h1, h2, h3⟩ := exists_planeUnity hL
  have hψ : ContDiff ℝ ∞ (fun x => Θ x * φ x) := h1.mul hφ
  have hψb : PlaneBdd (fun x => Θ x * φ x) := by
    obtain ⟨R, hR⟩ := h2
    exact ⟨R, fun x hx => hR x (left_ne_zero_of_mul hx)⟩
  have hψc : HasCompactSupport (fun x => Θ x * φ x) := by
    obtain ⟨R, hR⟩ := hψb
    obtain ⟨R', hR'⟩ := hz
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) (|R| + |R| + |R'|)) fun x hx => ?_
    rw [mem_closedBall_zero_iff]
    have h4 := hR x hx
    have h5 := hR' x (right_ne_zero_of_mul hx)
    calc ‖x‖ ≤ |x 0| + |x 1| + |x 2| := by
          rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity, ?_⟩
          simp only [Real.norm_eq_abs]
          nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2), mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
            mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2)), mul_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]
      _ ≤ _ := add_le_add (add_le_add (h4.1.trans (le_abs_self _)) (h4.2.trans (le_abs_self _))) (h5.trans (le_abs_self _))
  have hsum : layerSum L (fun x => Θ x * φ x) = φ := by
    funext x; rw [layerSum_mul hL h2 hp, h3, one_mul]
  have key := h.2.2 _ ⟨hψ, hψc⟩
  have hi1 : Integrable (fun x => fderiv ℝ (fun x => Θ x * φ x) x (F x)) := by
    have hc : HasCompactSupport (fderiv ℝ (fun x => Θ x * φ x)) := hψc.fderiv ℝ
    exact integrable_clm_apply_of_hasCompactSupport h.1 (hψ.continuous_fderiv (by simp)) hc
  have hi2 : Integrable (fun x => f x * (Θ x * φ x)) := h.2.1.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc
  have hb1 : PlaneBdd (fun x => fderiv ℝ (fun x => Θ x * φ x) x (F x)) := by
    obtain ⟨R, hR⟩ := hψb.fderiv
    exact ⟨R, fun x hx => hR x fun h0 => hx (by simp only [h0, _root_.zero_apply])⟩
  have hb2 : PlaneBdd (fun x => f x * (Θ x * φ x)) := by
    obtain ⟨R, hR⟩ := hψb
    exact ⟨R, fun x hx => hR x (right_ne_zero_of_mul hx)⟩
  rw [(integral_eq_layerSum hL hi1 hb1).2, (integral_eq_layerSum hL hi2 hb2).2] at key
  have e1 : ∀ x, layerSum L (fun x => fderiv ℝ (fun x => Θ x * φ x) x (F x)) x = fderiv ℝ φ x (F x) := by
    intro x
    rw [layerSum_clm hL hψb.fderiv hF, ← fderiv_layerSum hL hψb (hψ.differentiable (by simp)), hsum]
  have e2 : ∀ x, layerSum L (fun x => f x * (Θ x * φ x)) x = f x * φ x := by
    intro x
    simp_rw [mul_comm (f _)]
    rw [layerSum_mul hL hψb hf, hsum]
  simpa only [e1, e2] using key

end MagneticThreshold

end
