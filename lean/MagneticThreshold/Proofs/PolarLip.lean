/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Polar

/-! # Polarization keeps the Lipschitz constant and the support -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {n : E3} {c : ℝ}

theorem polarize_nonneg {n : E3} {c : ℝ} {f : E3 → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E3) : 0 ≤ polarize n c f x := by
  unfold polarize
  split_ifs
  · exact le_max_of_le_left (hf x)
  · exact le_min (hf x) (hf _)

/-- A point of the segment between two points on different sides of the plane lies on the plane. -/
theorem exists_plane_between {x y : E3} (hx : ⟪x, n⟫ ≤ c) (hy : c < ⟪y, n⟫) : ∃ z, ⟪z, n⟫ = c ∧ dist x z + dist z y = dist x y := by
  have hd : 0 < ⟪y, n⟫ - ⟪x, n⟫ := by linarith
  let s : ℝ := (c - ⟪x, n⟫) / (⟪y, n⟫ - ⟪x, n⟫)
  have hs : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  refine ⟨AffineMap.lineMap x y s, ?_, dist_add_dist_of_mem_segment ?_⟩
  · rw [AffineMap.lineMap_apply_module, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : s * (⟪y, n⟫ - ⟪x, n⟫) = c - ⟪x, n⟫ := div_mul_cancel₀ _ hd.ne'
    linarith
  · rw [segment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩

theorem planeRefl_of_mem {x : E3} (hx : ⟪x, n⟫ = c) : planeRefl n c x = x := by
  simp [planeRefl, hx]

theorem lipschitz_max_refl (hn : ‖n‖ = 1) {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) : LipschitzWith K fun x => max (f x) (f (planeRefl n c x)) := by
  simpa using hf.max (hf.comp (planeRefl_isometry hn).lipschitz)

theorem lipschitz_min_refl (hn : ‖n‖ = 1) {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) : LipschitzWith K fun x => min (f x) (f (planeRefl n c x)) := by
  simpa using hf.min (hf.comp (planeRefl_isometry hn).lipschitz)

theorem polarize_lipschitz {n : E3} (hn : ‖n‖ = 1) (c : ℝ) {f : E3 → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith K (polarize n c f) := by
  have hu := lipschitz_max_refl (c := c) hn hf
  have hl := lipschitz_min_refl (c := c) hn hf
  have key : ∀ x y : E3, ⟪x, n⟫ ≤ c → c < ⟪y, n⟫ → dist (polarize n c f x) (polarize n c f y) ≤ K * dist x y := by
    intro x y hx hy
    obtain ⟨z, hz, hd⟩ := exists_plane_between hx hy
    have h1 := hu.dist_le_mul x z
    have h2 := hl.dist_le_mul z y
    simp only [planeRefl_of_mem hz, max_self, min_self] at h1 h2
    rw [polarize, if_pos hx, polarize, if_neg (not_le.2 hy), ← hd, mul_add]
    exact (dist_triangle _ (f z) _).trans (add_le_add h1 h2)
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rcases le_or_gt ⟪x, n⟫ c with hx | hx <;> rcases le_or_gt ⟪y, n⟫ c with hy | hy
  · rw [polarize, if_pos hx, polarize, if_pos hy]
    exact hu.dist_le_mul x y
  · exact key x y hx hy
  · rw [dist_comm, dist_comm x y]
    exact key y x hy hx
  · rw [polarize, if_neg (not_le.2 hx), polarize, if_neg (not_le.2 hy)]
    exact hl.dist_le_mul x y

theorem polarize_supp {n : E3} (hn : ‖n‖ = 1) {c : ℝ} (hc : 0 ≤ c) {f : E3 → ℝ} (hf₀ : ∀ x, 0 ≤ f x) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ x, r < ‖x‖ → f x = 0) (x : E3) (hx : r < ‖x‖) : polarize n c f x = 0 := by
  unfold polarize
  split_ifs with h
  · have h1 := norm_planeRefl_sq (c := c) hn x
    have h2 : ‖x‖ ^ 2 ≤ ‖planeRefl n c x‖ ^ 2 := by
      rw [h1]
      have := mul_nonneg hc (sub_nonneg.2 h)
      linarith
    have h3 : ‖x‖ ≤ ‖planeRefl n c x‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
    rw [hf x hx, hf _ (hx.trans_le h3), max_self]
  · rw [hf x hx]
    exact min_eq_left (hf₀ _)

end MagneticThreshold

end
