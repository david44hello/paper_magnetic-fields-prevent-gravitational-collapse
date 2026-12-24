/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The theorem of Riesz for a functional on a dense space of test functions -/

@[expose] public section

open Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

/-- A functional that is bounded by the norm of `T φ` is the inner product with a limit of values of `T`. -/
theorem riesz_tests {D H : Type*} [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : D →ₗ[ℝ] H) (l : D →ₗ[ℝ] ℝ) {C : ℝ} (hC : ∀ φ, |l φ| ≤ C * ‖T φ‖) :
    ∃ w : H, (∀ φ, ⟪w, T φ⟫ = l φ) ∧ ∃ φ : ℕ → D, Tendsto (fun n => T (φ n)) atTop (𝓝 w) := by
  obtain ⟨s, hs⟩ := T.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict T)
  have hs' : ∀ m : LinearMap.range T, T (s m) = m := fun m => by
    have := congrArg (fun g : LinearMap.range T →ₗ[ℝ] LinearMap.range T => (g m : H)) hs
    simpa using this
  let g : LinearMap.range T →ₗ[ℝ] ℝ := l.comp s
  have hg : ∀ m, ‖g m‖ ≤ C * ‖m‖ := fun m => by
    have := hC (s m)
    rw [hs'] at this
    exact this
  have hgT : ∀ φ, g ⟨T φ, LinearMap.mem_range_self T φ⟩ = l φ := by
    intro φ
    have h1 := hC (s ⟨T φ, LinearMap.mem_range_self T φ⟩ - φ)
    rw [map_sub, map_sub, hs', sub_self, norm_zero, mul_zero] at h1
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h1)
  obtain ⟨f, hf, -⟩ := _root_.exists_extension_norm_eq (LinearMap.range T) (g.mkContinuous C hg)
  let w₀ : H := (InnerProductSpace.toDual ℝ H).symm f
  let K : Submodule ℝ H := (LinearMap.range T).topologicalClosure
  have : CompleteSpace K := (LinearMap.range T).isClosed_topologicalClosure.completeSpace_coe
  have hK : ∀ φ, T φ ∈ K := fun φ => (LinearMap.range T).le_topologicalClosure (LinearMap.mem_range_self T φ)
  refine ⟨K.starProjection w₀, fun φ => ?_, ?_⟩
  · rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (hK φ), InnerProductSpace.toDual_symm_apply]
    have := hf ⟨T φ, LinearMap.mem_range_self T φ⟩
    rw [LinearMap.mkContinuous_apply, hgT] at this
    exact this
  · have h1 : K.starProjection w₀ ∈ closure (LinearMap.range T : Set H) := by
      have := Submodule.starProjection_apply_mem K w₀
      rwa [← Submodule.topologicalClosure_coe]
    obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp h1
    choose φ hφ using hx
    exact ⟨φ, by simpa only [hφ] using hlim⟩

end MagneticThreshold

end
