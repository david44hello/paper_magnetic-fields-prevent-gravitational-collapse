/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The formula of Schrödinger and Lichnerowicz in three dimensions, in an orthonormal frame -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ContDiff ComplexConjugate

noncomputable section

namespace MagneticThreshold

section Abstract

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Algebra: linear maps `C i` with the Clifford relations -/

/-- The spin connection as a sum of three terms. -/
private lemma sl_spin_half (C : Fin 3 → V →L[ℝ] V) (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (g : Fin 3 → Fin 3 → ℝ) (hg : ∀ a b, g a b = -g b a) (v : V) :
    (1 / 4 : ℝ) • ∑ a, ∑ b, g a b • C a (C b v) =
      (1 / 2 : ℝ) • (g 0 1 • C 0 (C 1 v) + g 0 2 • C 0 (C 2 v) + g 1 2 • C 1 (C 2 v)) := by
  have d : ∀ a, g a a = 0 := fun a => by linarith [hg a a]
  have a10 : ∀ a, C 1 (C 0 a) = -C 0 (C 1 a) := ac 1 0 (by decide)
  have a20 : ∀ a, C 2 (C 0 a) = -C 0 (C 2 a) := ac 2 0 (by decide)
  have a21 : ∀ a, C 2 (C 1 a) = -C 1 (C 2 a) := ac 2 1 (by decide)
  simp only [Fin.sum_univ_three, d, hg 1 0, hg 2 0, hg 2 1, a10, a20, a21, sq]
  module

set_option maxHeartbeats 1600000 in
/-- The commutator of two matrices of the spin connection. -/
private lemma sl_comm (C : Fin 3 → V →L[ℝ] V) (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (g h : Fin 3 → Fin 3 → ℝ) (hg : ∀ a b, g a b = -g b a) (hh : ∀ a b, h a b = -h b a) (S T : V → V)
    (hS : ∀ v, S v = (1 / 4 : ℝ) • ∑ a, ∑ b, g a b • C a (C b v)) (hT : ∀ v, T v = (1 / 4 : ℝ) • ∑ a, ∑ b, h a b • C a (C b v)) (v : V) :
    S (T v) - T (S v) = (1 / 4 : ℝ) • ∑ a, ∑ b, (∑ k, (h a k * g k b - g a k * h k b)) • C a (C b v) := by
  have a10 : ∀ a, C 1 (C 0 a) = -C 0 (C 1 a) := ac 1 0 (by decide)
  have a20 : ∀ a, C 2 (C 0 a) = -C 0 (C 2 a) := ac 2 0 (by decide)
  have a21 : ∀ a, C 2 (C 1 a) = -C 1 (C 2 a) := ac 2 1 (by decide)
  have dg : ∀ a, g a a = 0 := fun a => by linarith [hg a a]
  have dh : ∀ a, h a a = 0 := fun a => by linarith [hh a a]
  have hS' : ∀ v, S v = (1 / 2 : ℝ) • (g 0 1 • C 0 (C 1 v) + g 0 2 • C 0 (C 2 v) + g 1 2 • C 1 (C 2 v)) := fun v => by
    rw [hS, sl_spin_half C sq ac g hg]
  have hT' : ∀ v, T v = (1 / 2 : ℝ) • (h 0 1 • C 0 (C 1 v) + h 0 2 • C 0 (C 2 v) + h 1 2 • C 1 (C 2 v)) := fun v => by
    rw [hT, sl_spin_half C sq ac h hh]
  simp only [hS', hT', Fin.sum_univ_three, dg, dh, hg 1 0, hg 2 0, hg 2 1, hh 1 0, hh 2 0, hh 2 1, map_add, map_smul, map_neg, a10, a20, a21, sq,
    smul_neg, neg_neg]
  module

set_option maxHeartbeats 3200000 in
/-- Steps 4 and 6: the square of the Dirac operator, with the symmetry of the curvature. -/
private lemma sl_alg (C : Fin 3 → V →L[ℝ] V) (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (hG : ∀ i j k, G i j k = -G i k j) (r : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hr : ∀ i j a b, r i j a b = -r j i a b) (hr' : ∀ i j a b, r i j a b = -r i j b a)
    (hB : ∀ b, r 0 1 2 b + r 1 2 0 b + r 2 0 1 b = 0) (v : V) (p : Fin 3 → V) (Q : Fin 3 → Fin 3 → V)
    (hQ : ∀ i j, Q i j - Q j i = ∑ k, (G i j k - G j i k) • p k + (1 / 4 : ℝ) • ∑ a, ∑ b, r i j a b • C a (C b v)) :
    ∑ i, C i (∑ j, (C j (Q i j) + ∑ k, G i j k • C k (p j))) + ∑ i, (Q i i + (∑ j, G j i j) • p i) =
      ((∑ i, ∑ j, r i j j i) / 4) • v := by
  have a10 : ∀ a, C 1 (C 0 a) = -C 0 (C 1 a) := ac 1 0 (by decide)
  have a20 : ∀ a, C 2 (C 0 a) = -C 0 (C 2 a) := ac 2 0 (by decide)
  have a21 : ∀ a, C 2 (C 1 a) = -C 1 (C 2 a) := ac 2 1 (by decide)
  have dG : ∀ i a, G i a a = 0 := fun i a => by linarith [hG i a a]
  have dr : ∀ i a b, r i i a b = 0 := fun i a b => by linarith [hr i i a b]
  have dr' : ∀ i j a, r i j a a = 0 := fun i j a => by linarith [hr' i j a a]
  have b0 : r 0 2 0 1 = r 0 1 0 2 := by linarith [hB 0, hr' 0 1 2 0, dr' 1 2 0, hr 2 0 1 0, hr' 0 2 1 0]
  have b1 : r 1 2 0 1 = r 0 1 1 2 := by linarith [hB 1, hr' 0 1 2 1, dr' 2 0 1]
  have b2 : r 1 2 0 2 = r 0 2 1 2 := by linarith [hB 2, dr' 0 1 2, hr 2 0 1 2]
  have hS : ∀ i j, (1 / 4 : ℝ) • ∑ a, ∑ b, r i j a b • C a (C b v) =
      (1 / 2 : ℝ) • (r i j 0 1 • C 0 (C 1 v) + r i j 0 2 • C 0 (C 2 v) + r i j 1 2 • C 1 (C 2 v)) := fun i j =>
    sl_spin_half C sq ac (r i j) (hr' i j) v
  have q10 : Q 1 0 = Q 0 1 - (∑ k, (G 0 1 k - G 1 0 k) • p k + (1 / 2 : ℝ) • (r 0 1 0 1 • C 0 (C 1 v) + r 0 1 0 2 • C 0 (C 2 v) + r 0 1 1 2 • C 1 (C 2 v))) := by
    rw [← hS, ← hQ]; abel
  have q20 : Q 2 0 = Q 0 2 - (∑ k, (G 0 2 k - G 2 0 k) • p k + (1 / 2 : ℝ) • (r 0 2 0 1 • C 0 (C 1 v) + r 0 2 0 2 • C 0 (C 2 v) + r 0 2 1 2 • C 1 (C 2 v))) := by
    rw [← hS, ← hQ]; abel
  have q21 : Q 2 1 = Q 1 2 - (∑ k, (G 1 2 k - G 2 1 k) • p k + (1 / 2 : ℝ) • (r 1 2 0 1 • C 0 (C 1 v) + r 1 2 0 2 • C 0 (C 2 v) + r 1 2 1 2 • C 1 (C 2 v))) := by
    rw [← hS, ← hQ]; abel
  have g10 : ∀ i, G i 1 0 = -G i 0 1 := fun i => hG i 1 0
  have g20 : ∀ i, G i 2 0 = -G i 0 2 := fun i => hG i 2 0
  have g21 : ∀ i, G i 2 1 = -G i 1 2 := fun i => hG i 2 1
  simp only [Fin.sum_univ_three, q10, q20, q21, dG, dr, g10, g20, g21, hr 1 0, hr 2 0, hr 2 1, hr' 0 1 1 0, hr' 0 2 2 0, hr' 1 2 2 1, b0, b1, b2,
    sub_eq_add_neg, neg_add, map_add, map_smul, map_neg, a10, a20, a21, sq, smul_neg, neg_neg]
  module

/-- Step 3 for one index. -/
private lemma sl_div_alg (g : V →L[ℝ] V →L[ℝ] ℝ) (C : Fin 3 → V →L[ℝ] V) (S : V →L[ℝ] V) (G : Fin 3 → Fin 3 → ℝ)
    (sk : ∀ a b, g (S a) b = -g a (S b)) (cm : ∀ j a, S (C j a) = C j (S a) + ∑ k, G j k • C k a) (i : Fin 3) (v : V) (p q : Fin 3 → V) :
    g (p i - S v) (p i + C i (∑ j, C j (p j))) + g v (q i - S (p i) + C i (∑ j, C j (q j - S (p j)))) =
      g (p i) (p i) + g (p i) (C i (∑ j, C j (p j))) +
        g v (q i + C i (∑ j, (C j (q j) + ∑ k, G j k • C k (p j))) + ∑ k, G i k • C k (∑ j, C j (p j))) := by
  have h1 : S (C i (∑ j, C j (p j))) = C i (∑ j, (C j (S (p j)) + ∑ k, G j k • C k (p j))) + ∑ k, G i k • C k (∑ j, C j (p j)) := by
    rw [cm]
    congr 2
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => cm j (p j)
  have h2 : ∑ j, C j (q j - S (p j)) = ∑ j, (C j (q j) + ∑ k, G j k • C k (p j)) - ∑ j, (C j (S (p j)) + ∑ k, G j k • C k (p j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub]
    abel
  have h3 : g (p i - S v) = g (p i) - g (S v) := map_sub g _ _
  rw [h3, _root_.sub_apply, sk, map_add S, h1, h2]
  simp only [map_add, map_sub]
  ring

set_option maxHeartbeats 1600000 in
/-- Step 4: the commutator of two covariant derivatives, from the symmetry of the second derivative and the torsion equation. -/
private lemma sl_curv (C : Fin 3 → V →L[ℝ] V) (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (hG : ∀ i j k, G i j k = -G i k j) (dG : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (S : Fin 3 → V →L[ℝ] V) (hS : ∀ i v, S i v = (1 / 4 : ℝ) • ∑ a, ∑ b, G i a b • C a (C b v)) (v : V) (d p : Fin 3 → V) (H L Q : Fin 3 → Fin 3 → V)
    (hp : ∀ i, p i = d i + S i v) (hH : ∀ i j, H i j = H j i) (hL : ∀ i j, L i j - L j i = ∑ k, (G i j k - G j i k) • d k)
    (hQ : ∀ i j, Q i j = H i j + L i j + ((1 / 4 : ℝ) • ∑ a, ∑ b, dG i j a b • C a (C b v) + S j (d i)) + S i (p j)) (i j : Fin 3) :
    Q i j - Q j i = ∑ k, (G i j k - G j i k) • p k +
      (1 / 4 : ℝ) • ∑ a, ∑ b, (dG i j a b - dG j i a b + ∑ k, (G j a k * G i k b - G i a k * G j k b - (G i j k - G j i k) * G k a b)) • C a (C b v) := by
  have h1 := sl_comm C sq ac (G i) (G j) (hG i) (hG j) (S i) (S j) (hS i) (hS j) v
  have h2 : Q i j - Q j i = (L i j - L j i) + (1 / 4 : ℝ) • ∑ a, ∑ b, (dG i j a b - dG j i a b) • C a (C b v) + (S i (S j v) - S j (S i v)) := by
    rw [hQ i j, hQ j i, hH j i, hp i, hp j, map_add, map_add]
    simp only [Fin.sum_univ_three]
    module
  rw [h2, hL, h1]
  simp only [hp, hS, Fin.sum_univ_three]
  module

end Abstract

/-! ### The Jacobi identity and the first Bianchi identity -/

/-- The coefficients of the curvature, `R i j a b`. -/
private def slR (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (x : E3) (i j a b : Fin 3) : ℝ :=
  fderiv ℝ (Γ j a b) x (e i x) - fderiv ℝ (Γ i a b) x (e j x) +
    ∑ k, (Γ j a k x * Γ i k b x - Γ i a k x * Γ j k b x - (Γ i j k x - Γ j i k x) * Γ k a b x)

private lemma sl_symm {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E3 → W} {x : E3} (hf : ContDiffAt ℝ 2 f x) (u v : E3) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u :=
  hf.isSymmSndFDerivAt (by simp) u v

private lemma sl_diff_fderiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E3 → W} {x : E3} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (fderiv ℝ f) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact h.differentiableAt one_ne_zero

/-- The derivative of `y ↦ (Df)(y) (u y)`. -/
private lemma sl_deriv_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f : E3 → W} {u : E3 → E3} {x : E3} (hf : ContDiffAt ℝ 2 f x)
    (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => fderiv ℝ f y (u y)) x ∧
      ∀ w, fderiv ℝ (fun y => fderiv ℝ f y (u y)) x w = fderiv ℝ (fderiv ℝ f) x w (u x) + fderiv ℝ f x (fderiv ℝ u x w) := by
  have h := (sl_diff_fderiv hf).hasFDerivAt.clm_apply hu.hasFDerivAt
  refine ⟨h.differentiableAt, fun w => ?_⟩
  rw [h.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  abel

set_option maxHeartbeats 1600000 in
/-- The Jacobi identity for the frame, in components. -/
private lemma sl_jacobi {Ω : Set E3} (hΩ : IsOpen Ω) {e : Fin 3 → E3 → E3} {T : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ}
    (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, T i j k x • e k x)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) Ω) (hT : ∀ i j k, ContDiffOn ℝ 1 (T i j k) Ω) {x : E3} (hx : x ∈ Ω) (a i j l : Fin 3) :
    (fderiv ℝ (T i j l) x (e a x) + ∑ k, T i j k x * T a k l x) + (fderiv ℝ (T j a l) x (e i x) + ∑ k, T j a k x * T i k l x) +
      (fderiv ℝ (T a i l) x (e j x) + ∑ k, T a i k x * T j k l x) = 0 := by
  have hn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have he2 : ∀ i, ContDiffAt ℝ 2 (e i) x := fun i => (he i).contDiffAt hn
  have de : ∀ i, DifferentiableAt ℝ (e i) x := fun i => (he2 i).differentiableAt two_ne_zero
  have dT : ∀ i j k, DifferentiableAt ℝ (T i j k) x := fun i j k => ((hT i j k).contDiffAt hn).differentiableAt one_ne_zero
  -- the derivative of the torsion equation
  have E : ∀ a i j, fderiv ℝ (fderiv ℝ (e j)) x (e a x) (e i x) + fderiv ℝ (e j) x (fderiv ℝ (e i) x (e a x)) -
      (fderiv ℝ (fderiv ℝ (e i)) x (e a x) (e j x) + fderiv ℝ (e i) x (fderiv ℝ (e j) x (e a x))) =
      ∑ k, (T i j k x • fderiv ℝ (e k) x (e a x) + fderiv ℝ (T i j k) x (e a x) • e k x) := fun a i j => by
    have h1 := sl_deriv_apply (he2 j) (de i)
    have h2 := sl_deriv_apply (he2 i) (de j)
    have h3 : (fun y => fderiv ℝ (e j) y (e i y) - fderiv ℝ (e i) y (e j y)) =ᶠ[𝓝 x] fun y => ∑ k, T i j k y • e k y := by
      filter_upwards [hn] with y hy using htor i j y hy
    have h4 : HasFDerivAt (fun y => ∑ k, T i j k y • e k y) (∑ k, (T i j k x • fderiv ℝ (e k) x + (fderiv ℝ (T i j k) x).smulRight (e k x))) x :=
      HasFDerivAt.fun_sum fun k _ => (dT i j k).hasFDerivAt.fun_smul (de k).hasFDerivAt
    have h5 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h3
    rw [h4.fderiv, fderiv_fun_sub h1.1 h2.1] at h5
    have h6 := congrArg (fun L : E3 →L[ℝ] E3 => L (e a x)) h5
    simp only [_root_.sub_apply, h1.2, h2.2, _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.smulRight_apply] at h6
    exact h6
  have F : ∀ a i j, fderiv ℝ (e j) x (fderiv ℝ (e i) x (e a x)) - fderiv ℝ (e j) x (fderiv ℝ (e a) x (e i x)) =
      ∑ k, T a i k x • fderiv ℝ (e j) x (e k x) := fun a i j => by
    have h := congrArg (fun v => fderiv ℝ (e j) x v) (htor a i x hx)
    simp only [Fin.sum_univ_three, map_sub, map_add, map_smul] at h ⊢
    exact h
  have E1 := E a i j
  have E2 := E i j a
  have E3 := E j a i
  rw [sl_symm (he2 j) (e i x) (e a x)] at E2
  rw [sl_symm (he2 i) (e j x) (e a x), sl_symm (he2 a) (e j x) (e i x)] at E3
  have F1 := F a i j
  have F2 := F i j a
  have F3 := F j a i
  have H := fun a k => htor a k x hx
  have key : ∑ l, ((fderiv ℝ (T i j l) x (e a x) + ∑ k, T i j k x * T a k l x) + (fderiv ℝ (T j a l) x (e i x) + ∑ k, T j a k x * T i k l x) +
      (fderiv ℝ (T a i l) x (e j x) + ∑ k, T a i k x * T j k l x)) • e l x = 0 := by
    have H1 := H a
    have H2 := H i
    have H3 := H j
    simp only [Fin.sum_univ_three] at E1 E2 E3 F1 F2 F3 H1 H2 H3 ⊢
    linear_combination (norm := module) F1 + F2 + F3 - E1 - E2 - E3 - T i j 0 x • H1 0 - T i j 1 x • H1 1 - T i j 2 x • H1 2 -
      T j a 0 x • H2 0 - T j a 1 x • H2 1 - T j a 2 x • H2 2 - T a i 0 x • H3 0 - T a i 1 x • H3 1 - T a i 2 x • H3 2
  exact Fintype.linearIndependent_iff.1 (hfr x hx) _ key l

/-- The first Bianchi identity. -/
private lemma sl_bianchi {Ω : Set E3} (hΩ : IsOpen Ω) {e : Fin 3 → E3 → E3} {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ}
    (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) Ω) (hΓ₁ : ∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) {x : E3} (hx : x ∈ Ω) (b : Fin 3) :
    slR e Γ x 0 1 2 b + slR e Γ x 1 2 0 b + slR e Γ x 2 0 1 b = 0 := by
  have hn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have dΓ : ∀ i j k, DifferentiableAt ℝ (Γ i j k) x := fun i j k => ((hΓ₁ i j k).contDiffAt hn).differentiableAt one_ne_zero
  have hJ := sl_jacobi hΩ (T := fun i j k y => Γ i j k y - Γ j i k y) hfr htor he (fun i j k => (hΓ₁ i j k).sub (hΓ₁ j i k)) hx 0 1 2 b
  have hd : ∀ i j k w, fderiv ℝ (fun y => Γ i j k y - Γ j i k y) x w = fderiv ℝ (Γ i j k) x w - fderiv ℝ (Γ j i k) x w := fun i j k w => by
    rw [fderiv_fun_sub (dΓ i j k) (dΓ j i k), _root_.sub_apply]
  simp only [hd, Fin.sum_univ_three] at hJ
  unfold slR
  simp only [Fin.sum_univ_three]
  linear_combination hJ

private lemma slR_anti (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (x : E3) (i j a b : Fin 3) :
    slR e Γ x i j a b = -slR e Γ x j i a b := by
  unfold slR
  simp only [Fin.sum_univ_three]
  ring

private lemma slR_anti' {Ω : Set E3} (hΩ : IsOpen Ω) (e : Fin 3 → E3 → E3) {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ}
    (hΓ : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x) {x : E3} (hx : x ∈ Ω) (i j a b : Fin 3) :
    slR e Γ x i j a b = -slR e Γ x i j b a := by
  have hn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have hd : ∀ i a b, fderiv ℝ (Γ i a b) x = -fderiv ℝ (Γ i b a) x := fun i a b => by
    have h : Γ i a b =ᶠ[𝓝 x] fun y => -Γ i b a y := by
      filter_upwards [hn] with y hy using hΓ i a b y hy
    rw [h.fderiv_eq, fderiv_fun_neg]
  unfold slR
  rw [hd j a b, hd i a b, _root_.neg_apply, _root_.neg_apply]
  simp only [Fin.sum_univ_three]
  rw [hΓ j a 0 x hx, hΓ j a 1 x hx, hΓ j a 2 x hx, hΓ i a 0 x hx, hΓ i a 1 x hx, hΓ i a 2 x hx, hΓ i 0 b x hx, hΓ i 1 b x hx, hΓ i 2 b x hx,
    hΓ j 0 b x hx, hΓ j 1 b x hx, hΓ j 2 b x hx, hΓ 0 a b x hx, hΓ 1 a b x hx, hΓ 2 a b x hx]
  ring

/-! ### The calculation at one point, for a field with values in a normed space -/

section Main

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of the part of the covariant derivative that has no derivative of the field. -/
private lemma sl_deriv_spin (C : Fin 3 → V →L[ℝ] V) {g : Fin 3 → Fin 3 → E3 → ℝ} {S : E3 → V →L[ℝ] V}
    (hS : ∀ y v, S y v = (1 / 4 : ℝ) • ∑ a, ∑ b, g a b y • C a (C b v)) {ψ : E3 → V} {x : E3} (hg : ∀ a b, DifferentiableAt ℝ (g a b) x)
    (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => S y (ψ y)) x ∧
      ∀ w, fderiv ℝ (fun y => S y (ψ y)) x w = (1 / 4 : ℝ) • ∑ a, ∑ b, fderiv ℝ (g a b) x w • C a (C b (ψ x)) + S x (fderiv ℝ ψ x w) := by
  have h0 : (fun y => S y (ψ y)) = fun y => (1 / 4 : ℝ) • ∑ a, ∑ b, g a b y • C a (C b (ψ y)) := funext fun y => hS y _
  have h1 : ∀ a b, HasFDerivAt (fun y => C a (C b (ψ y))) ((C a).comp ((C b).comp (fderiv ℝ ψ x))) x := fun a b =>
    (C a).hasFDerivAt.comp x ((C b).hasFDerivAt.comp x hψ.hasFDerivAt)
  have h2 : HasFDerivAt (fun y => (1 / 4 : ℝ) • ∑ a, ∑ b, g a b y • C a (C b (ψ y)))
      ((1 / 4 : ℝ) • ∑ a, ∑ b, (g a b x • ((C a).comp ((C b).comp (fderiv ℝ ψ x))) + (fderiv ℝ (g a b) x).smulRight (C a (C b (ψ x))))) x :=
    (HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => (hg a b).hasFDerivAt.fun_smul (h1 a b)).fun_const_smul _
  rw [h0]
  refine ⟨h2.differentiableAt, fun w => ?_⟩
  rw [h2.fderiv, hS]
  simp only [Fin.sum_univ_three, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply]
  module

set_option maxHeartbeats 1600000 in
private lemma sl_main {Ω : Set E3} (hΩ : IsOpen Ω) {e : Fin 3 → E3 → E3} {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ}
    (hΓ : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x) (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) Ω) (hΓ₁ : ∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) (g : V →L[ℝ] V →L[ℝ] ℝ) (C : Fin 3 → V →L[ℝ] V)
    (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a)) (skC : ∀ i a b, g (C i a) b = -g a (C i b))
    (S : Fin 3 → E3 → V →L[ℝ] V) (hS : ∀ i y v, S i y v = (1 / 4 : ℝ) • ∑ a, ∑ b, Γ i a b y • C a (C b v)) {x : E3} (hx : x ∈ Ω)
    (skS : ∀ i a b, g (S i x a) b = -g a (S i x b)) (cm : ∀ i j a, S i x (C j a) = C j (S i x a) + ∑ k, Γ i j k x • C k a)
    {ψ : E3 → V} (hψ : ContDiffOn ℝ 2 ψ Ω) (P : Fin 3 → E3 → V) (hP : ∀ i y, P i y = fderiv ℝ ψ y (e i y) + S i y (ψ y))
    (D : E3 → V) (hD : ∀ y, D y = ∑ j, C j (P j y)) :
    ∑ i, (fderiv ℝ (fun y => g (ψ y) (P i y + C i (D y))) x (e i x) + g (ψ x) (P i x + C i (D x)) * ∑ j, Γ j i j x) =
      ∑ i, g (P i x) (P i x) - g (D x) (D x) + frameScalar e Γ x / 4 * g (ψ x) (ψ x) := by
  have hn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have dΓ : ∀ i j k, DifferentiableAt ℝ (Γ i j k) x := fun i j k => ((hΓ₁ i j k).contDiffAt hn).differentiableAt one_ne_zero
  have de : ∀ i, DifferentiableAt ℝ (e i) x := fun i => ((he i).contDiffAt hn).differentiableAt two_ne_zero
  have hψ2 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt hn
  have dψ : DifferentiableAt ℝ ψ x := hψ2.differentiableAt two_ne_zero
  -- the derivative of the covariant derivative
  have dP : ∀ j, DifferentiableAt ℝ (P j) x ∧ ∀ w, fderiv ℝ (P j) x w = fderiv ℝ (fderiv ℝ ψ) x w (e j x) + fderiv ℝ ψ x (fderiv ℝ (e j) x w) +
      ((1 / 4 : ℝ) • ∑ a, ∑ b, fderiv ℝ (Γ j a b) x w • C a (C b (ψ x)) + S j x (fderiv ℝ ψ x w)) := fun j => by
    have h1 := sl_deriv_apply hψ2 (de j)
    have h2 := sl_deriv_spin C (hS j) (dΓ j) dψ
    have h3 : P j = fun y => fderiv ℝ ψ y (e j y) + S j y (ψ y) := funext fun y => hP j y
    rw [h3]
    refine ⟨h1.1.fun_add h2.1, fun w => ?_⟩
    rw [fderiv_fun_add h1.1 h2.1, _root_.add_apply, h1.2, h2.2]
  have dD : HasFDerivAt D (∑ j, (C j).comp (fderiv ℝ (P j) x)) x := by
    have h : D = fun y => ∑ j, C j (P j y) := funext hD
    rw [h]
    exact HasFDerivAt.fun_sum fun j _ => (C j).hasFDerivAt.comp x (dP j).1.hasFDerivAt
  -- the second covariant derivatives
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin 3 → Fin 3 → V, ∀ i j, Q i j = fderiv ℝ (P j) x (e i x) + S i x (P j x) := ⟨_, fun _ _ => rfl⟩
  have hcurv := sl_curv C sq ac (fun i j k => Γ i j k x) (fun i j k => hΓ i j k x hx) (fun i j a b => fderiv ℝ (Γ j a b) x (e i x))
    (fun i => S i x) (fun i v => hS i x v) (ψ x) (fun i => fderiv ℝ ψ x (e i x)) (fun i => P i x)
    (fun i j => fderiv ℝ (fderiv ℝ ψ) x (e i x) (e j x)) (fun i j => fderiv ℝ ψ x (fderiv ℝ (e j) x (e i x))) Q (fun i => hP i x)
    (fun i j => sl_symm hψ2 _ _)
    (fun i j => by
      have h := congrArg (fun v => fderiv ℝ ψ x v) (htor i j x hx)
      simp only [Fin.sum_univ_three, map_sub, map_add, map_smul] at h ⊢
      exact h)
    (fun i j => by rw [hQ, (dP j).2])
  have halg := sl_alg C sq ac (fun i j k => Γ i j k x) (fun i j k => hΓ i j k x hx) (slR e Γ x) (slR_anti e Γ x) (slR_anti' hΩ e hΓ hx)
    (sl_bianchi hΩ hfr htor he hΓ₁ hx) (ψ x) (fun i => P i x) Q hcurv
  -- the derivative of the vector field
  have hU : ∀ i, fderiv ℝ (fun y => g (ψ y) (P i y + C i (D y))) x (e i x) = g (P i x) (P i x) + g (P i x) (C i (D x)) +
      g (ψ x) (Q i i + C i (∑ j, (C j (Q i j) + ∑ k, Γ i j k x • C k (P j x))) + ∑ k, Γ i i k x • C k (D x)) := fun i => by
    have h1 : HasFDerivAt (fun y => P i y + C i (D y)) (fderiv ℝ (P i) x + (C i).comp (∑ j, (C j).comp (fderiv ℝ (P j) x))) x :=
      (dP i).1.hasFDerivAt.fun_add ((C i).hasFDerivAt.comp x dD)
    have h2 := g.hasFDerivAt_of_bilinear dψ.hasFDerivAt h1
    have h3 := sl_div_alg g C (S i x) (fun j k => Γ i j k x) (skS i) (cm i) i (ψ x) (fun j => P j x) (Q i)
    have h4 : P i x - S i x (ψ x) = fderiv ℝ ψ x (e i x) := by rw [hP]; abel
    have h5 : ∀ j, Q i j - S i x (P j x) = fderiv ℝ (P j) x (e i x) := fun j => by rw [hQ]; abel
    simp only [h4, h5, ← hD] at h3
    rw [← h3, h2.fderiv]
    simp only [_root_.add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
      _root_.sum_apply]
    ring
  have hR : frameScalar e Γ x = ∑ i, ∑ j, slR e Γ x i j j i := rfl
  have hDD : ∀ z, g (D x) z = g (C 0 (P 0 x)) z + g (C 1 (P 1 x)) z + g (C 2 (P 2 x)) z := fun z => by
    rw [hD]
    simp only [Fin.sum_univ_three, map_add, _root_.add_apply]
  have hD2 : g (D x) (D x) = -(g (P 0 x) (C 0 (D x)) + g (P 1 x) (C 1 (D x)) + g (P 2 x) (C 2 (D x))) := by
    rw [hDD, skC, skC, skC]
    ring
  have hfin := congrArg (fun v => g (ψ x) v) halg
  have dg : ∀ i a, Γ i a a x = 0 := fun i a => by linarith [hΓ i a a x hx]
  rw [hR, hD2]
  simp only [hU]
  generalize D x = δ at *
  generalize ((∑ i, ∑ j, slR e Γ x i j j i) : ℝ) = R at *
  simp only [Fin.sum_univ_three, map_add, map_smul, smul_eq_mul, dg, hΓ 0 1 0 x hx, hΓ 0 2 0 x hx, hΓ 1 1 0 x hx, hΓ 1 2 1 x hx, hΓ 2 2 0 x hx,
    hΓ 2 2 1 x hx, hΓ 0 2 1 x hx, hΓ 1 2 0 x hx, hΓ 2 1 0 x hx] at hfin ⊢
  linear_combination hfin

end Main

/-! ### Spinors -/

private lemma sl_reInner_eq (φ ψ : Spinor) : reInner φ ψ = ∑ a, ((φ a).re * (ψ a).re + (φ a).im * (ψ a).im) := by
  unfold reInner dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma sl_reInner_symm (φ ψ : Spinor) : reInner φ ψ = reInner ψ φ := by
  rw [sl_reInner_eq, sl_reInner_eq]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma sl_reInner_add (φ χ ψ : Spinor) : reInner (φ + χ) ψ = reInner φ ψ + reInner χ ψ := by
  rw [sl_reInner_eq, sl_reInner_eq, sl_reInner_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

private lemma sl_reInner_smul (r : ℝ) (φ ψ : Spinor) : reInner (r • φ) ψ = r * reInner φ ψ := by
  rw [sl_reInner_eq, sl_reInner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  ring

private lemma sl_reInner_skew (M : SpinMat) (hM : Mᴴ = -M) (φ ψ : Spinor) : reInner (M *ᵥ φ) ψ = -reInner φ (M *ᵥ ψ) := by
  unfold reInner
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hM, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re]

private lemma sl_ofReal_smul (r : ℝ) (v : Spinor) : (r : ℂ) • v = r • v := by
  funext a
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]

private lemma sl_mulVec_rsmul (M : SpinMat) (r : ℝ) (v : Spinor) : M *ᵥ (r • v) = r • (M *ᵥ v) := by
  rw [← sl_ofReal_smul, ← sl_ofReal_smul, Matrix.mulVec_smul]

private lemma sl_spinConn_mulVec (c : Fin 3 → SpinMat) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) (i : Fin 3) (y : E3) (v : Spinor) :
    spinConn c Γ i y *ᵥ v = (1 / 4 : ℝ) • ∑ a, ∑ b, Γ i a b y • (c a *ᵥ (c b *ᵥ v)) := by
  have h : ((1 / 4 : ℝ) : ℂ) = 1 / 4 := by norm_num
  unfold spinConn
  rw [Matrix.smul_mulVec, ← h, sl_ofReal_smul]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, sl_ofReal_smul, ← Matrix.mulVec_mulVec]

private lemma sl_cliff_sq {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) (a : Spinor) :
    c i *ᵥ (c i *ᵥ a) = -a := by
  have h : c i * c i + c i * c i = -2 := (hc.anti i i).trans (ite_eq_left rfl)
  have h2 : (-2 : SpinMat) = (2 : ℂ) • (-1 : SpinMat) := by
    rw [two_smul, ← neg_add, one_add_one_eq_two]
  have h3 : c i * c i = -1 := by
    calc c i * c i = (1 / 2 : ℂ) • (c i * c i + c i * c i) := by module
      _ = -1 := by rw [h, h2, smul_smul]; norm_num
  rw [Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma sl_cliff_anti {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i j : Fin 3) (hij : i ≠ j) (a : Spinor) :
    c i *ᵥ (c j *ᵥ a) = -(c j *ᵥ (c i *ᵥ a)) := by
  have h : c i * c j + c j * c i = 0 := (hc.anti i j).trans (ite_eq_right hij)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq_neg_of_add_eq_zero_left h, Matrix.neg_mulVec]

/-- The formula of Schrödinger and Lichnerowicz for all orthonormal frames in three dimensions. -/
theorem schrodingerLichnerowiczFormula : SchrodingerLichnerowiczFormula := by
  intro Ω c c₀ e Γ hframe he hΓ₁ ψ hψ x hx
  have hc := hframe.clifford
  obtain ⟨L, hL⟩ : ∃ L : SpinMat → Spinor →L[ℝ] Spinor, ∀ M v, L M v = M *ᵥ v :=
    ⟨fun M => LinearMap.toContinuousLinearMap
      { toFun := fun v => M *ᵥ v
        map_add' := fun a b => Matrix.mulVec_add M a b
        map_smul' := fun r a => sl_mulVec_rsmul M r a }, fun _ _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Spinor →L[ℝ] Spinor →L[ℝ] ℝ, ∀ a b, B a b = reInner a b :=
    ⟨LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ reInner sl_reInner_add (fun r a b => sl_reInner_smul r a b)
      (fun a b d => by rw [sl_reInner_symm, sl_reInner_add, sl_reInner_symm b, sl_reInner_symm d])
      (fun r a b => by rw [sl_reInner_symm, sl_reInner_smul, sl_reInner_symm b]; rfl)), fun _ _ => rfl⟩
  have h := sl_main hframe.isOpen hframe.metric hframe.frame hframe.torsion_free he hΓ₁ B (fun i => L (c i))
    (fun i a => by simp only [hL]; exact sl_cliff_sq hc i a) (fun i j hij a => by simp only [hL]; exact sl_cliff_anti hc i j hij a)
    (fun i a b => by simp only [hL, hB]; exact sl_reInner_skew (c i) (hc.skew i) a b) (fun i y => L (spinConn c Γ i y))
    (fun i y v => by simp only [hL]; exact sl_spinConn_mulVec c Γ i y v) hx
    (fun i a b => by simp only [hL, hB]; exact sl_reInner_skew _ (hframe.skew i x hx) a b)
    (fun i j a => by
      have h1 := congrArg (fun M : SpinMat => M *ᵥ a) (hframe.commutes i j x hx)
      simp only [Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.smul_mulVec, sl_ofReal_smul, ← Matrix.mulVec_mulVec] at h1
      simp only [hL]
      rw [← h1]
      abel)
    hψ (fun i y => spinDeriv e (spinConn c Γ) i ψ y) (fun i y => by simp only [hL]; rfl) (fun y => dirac c e (spinConn c Γ) ψ y)
    (fun y => by simp only [hL]; rfl)
  simp only [hL, hB] at h
  exact h

end MagneticThreshold

end
