/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Smooth maps with a smooth inverse -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {n : ℕ}

theorem fderiv_coord {k : ℕ} {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)} {x : EuclideanSpace ℝ (Fin n)} (hY : DifferentiableAt ℝ Y x)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin k) : fderiv ℝ Y x v i = fderiv ℝ (fun y => Y y i) x v := by
  have h : HasFDerivAt (fun y => Y y i) ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp (fderiv ℝ Y x)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).hasFDerivAt.comp x hY.hasFDerivAt
  rw [h.fderiv]
  rfl

/-- A smooth bijection with an invertible derivative at every point has a smooth inverse. -/
theorem exists_smooth_inverse {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY : ContDiff ℝ ∞ Y) (hbij : Function.Bijective Y)
    (hdet : ∀ x, (fderiv ℝ Y x).det ≠ 0) :
    ∃ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X ∧ Function.LeftInverse Y X ∧ Function.RightInverse Y X ∧
      (∀ y, (fderiv ℝ X y).det * (fderiv ℝ Y (X y)).det = 1) ∧ ∀ y v, fderiv ℝ X y (fderiv ℝ Y (X y) v) = v := by
  let e := Equiv.ofBijective Y hbij
  let X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := e.symm
  have hYX : ∀ y, Y (X y) = y := fun y => e.apply_symm_apply y
  have hXY : ∀ x, X (Y x) = x := fun x => e.symm_apply_apply x
  have hX : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro y
    let a := X y
    let A := (fderiv ℝ Y a).toContinuousLinearEquivOfDetNeZero (hdet a)
    have hcd : ContDiffAt ℝ ∞ Y a := hY.contDiffAt
    have hA : HasFDerivAt Y (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) a := by
      rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hY.differentiable (by simp) a).hasFDerivAt
    have h1 := hcd.to_localInverse hA (by simp)
    rw [hYX y] at h1
    refine h1.congr_of_eventuallyEq ?_
    have h2 := (hcd.hasStrictFDerivAt' hA (by simp)).eventually_right_inverse
    rw [hYX y] at h2
    filter_upwards [h2] with z hz
    have h3 := congrArg X hz
    rw [hXY] at h3
    exact h3.symm
  have hcomp : ∀ y, (fderiv ℝ X y).comp (fderiv ℝ Y (X y)) = ContinuousLinearMap.id ℝ _ := by
    intro y
    have h1 : HasFDerivAt Y (fderiv ℝ Y (X y)) (X y) := (hY.differentiable (by simp) _).hasFDerivAt
    have h2 : HasFDerivAt X (fderiv ℝ X y) (Y (X y)) := by
      rw [hYX]
      exact (hX.differentiable (by simp) _).hasFDerivAt
    have h3 := h2.comp (X y) h1
    have h4 : X ∘ Y = id := funext hXY
    rw [h4] at h3
    exact h3.unique (hasFDerivAt_id _)
  refine ⟨X, hX, hYX, hXY, fun y => ?_, fun y v => ?_⟩
  · have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) (hcomp y)
    simpa [ContinuousLinearMap.det, LinearMap.det_comp] using h1
  · have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L v) (hcomp y)
    simpa using h1

/-- A smooth map that is a translation outside a ball is Lipschitz. -/
theorem lipschitz_of_eq_translation {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY : ContDiff ℝ ∞ Y) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (h : ∀ x, R ≤ ‖x‖ → Y x = x + c) : ∃ K : ℝ≥0, LipschitzWith K Y := by
  have hs : HasCompactSupport fun x => Y x - x - c := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R) fun x hx => ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [h x hx.le]
    abel
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hs ((hY.sub contDiff_id).sub contDiff_const) (by simp : (∞ : ℕ∞ω) ≠ 0)
  have h1 : Y = fun x => (Y x - x - c) + (x + c) := by
    funext x
    abel
  rw [h1]
  exact ⟨_, hK.add (LipschitzWith.id.add (LipschitzWith.const c))⟩

/-- Such a map, if it is a smooth bijection with a positive determinant, is the inverse of a deformation. -/
theorem exists_deformation {Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hY : ContDiff ℝ ∞ Y) (hbij : Function.Bijective Y)
    (hdet : ∀ x, 0 < (fderiv ℝ Y x).det) {c : EuclideanSpace ℝ (Fin n)} {R : ℝ} (h : ∀ x, R ≤ ‖x‖ → Y x = x + c) :
    ∃ X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ X ∧ IsDeformation X Y ∧
      (∀ y, (fderiv ℝ X y).det * (fderiv ℝ Y (X y)).det = 1) ∧ ∀ y v, fderiv ℝ X y (fderiv ℝ Y (X y) v) = v := by
  obtain ⟨X, hX, hYX, hXY, hd, hinv⟩ := exists_smooth_inverse hY hbij fun x => (hdet x).ne'
  obtain ⟨R', hR'⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).image hY.continuous).isBounded.subset_closedBall 0
  have hXt : ∀ y, max R' 0 + 1 ≤ ‖y‖ → X y = y + -c := by
    intro y hy
    have h1 : R ≤ ‖X y‖ := by
      by_contra hcon
      push Not at hcon
      have h2 := hR' ⟨X y, by simpa using hcon.le, hYX y⟩
      rw [mem_closedBall_zero_iff] at h2
      linarith [le_max_left R' 0]
    have h3 := h _ h1
    rw [hYX] at h3
    have h4 : X y = (X y + c) + -c := by abel
    rw [h4, ← h3]
  refine ⟨X, hX, ⟨lipschitz_of_eq_translation hX hXt, lipschitz_of_eq_translation hY h, hYX, hXY, ae_of_all _ fun y => ?_⟩, hd, hinv⟩
  have h1 := hd y
  have h2 := hdet (X y)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hcon h2.le]

end MagneticThreshold

end
