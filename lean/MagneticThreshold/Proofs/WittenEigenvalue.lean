/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Lemma 2: the lowest eigenvalue -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ContDiff ComplexConjugate

noncomputable section

namespace MagneticThreshold

private lemma ri_add_left (a b d : Spinor) : reInner (a + b) d = reInner a d + reInner b d := by
  simp only [reInner, star_add, add_dotProduct, Complex.add_re]

private lemma ri_add_right (a b d : Spinor) : reInner a (b + d) = reInner a b + reInner a d := by
  simp only [reInner, dotProduct_add, Complex.add_re]

private lemma star_real (t : ℝ) : star (t : ℂ) = (t : ℂ) := by
  first
    | exact Complex.conj_ofReal t
    | simp

private lemma ri_smul_right (t : ℝ) (a b : Spinor) : reInner a ((t : ℂ) • b) = t * reInner a b := by
  simp only [reInner, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma ri_smul_left (t : ℝ) (a b : Spinor) : reInner ((t : ℂ) • a) b = t * reInner a b := by
  simp only [reInner, star_smul, star_real, smul_dotProduct, smul_eq_mul, Complex.re_ofReal_mul]

private lemma ri_self_nonneg (a : Spinor) : 0 ≤ reInner a a := by
  have h : reInner a a = ∑ i, ((a i).re * (a i).re + (a i).im * (a i).im) := by
    simp only [reInner, dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (star a) i = (starRingEnd ℂ) (a i) := by
      rw [Pi.star_apply, starRingEnd_apply]
    rw [h1, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h]
  exact Finset.sum_nonneg fun i _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma ri_herm {W : SpinMat} (hW : Wᴴ = W) (a b : Spinor) :
    reInner (W *ᵥ a) b = reInner a (W *ᵥ b) := by
  simp only [reInner, star_mulVec, hW, dotProduct_mulVec]

/-- The real inequality behind the lower bound. -/
private lemma real_lower {r q n : ℝ} (hr : 0 ≤ r) (hn : 0 ≤ n)
    (key : ∀ t : ℝ, 0 ≤ r * r * n + 2 * t * q + t * t * n) : -r * n ≤ q := by
  rcases hr.eq_or_lt with h0 | h0
  · subst h0
    by_contra hq
    have hq1 : q < -0 * n := not_le.mp hq
    have hq' : q < 0 := by linarith
    have hn1 : 0 < n + 1 := by linarith
    obtain ⟨t, ht, h2⟩ : ∃ t : ℝ, 0 < t ∧ t * (n + 1) = -q :=
      ⟨-q / (n + 1), div_pos (by linarith) hn1, div_mul_cancel₀ _ hn1.ne'⟩
    have h1 := key t
    have h3 : t * (t * n) = t * (-q - t) := by linear_combination t * h2
    have h4 : 0 < t * (t - q) := mul_pos ht (by linarith)
    linarith
  · by_contra hq
    have hq1 : q < -r * n := not_le.mp hq
    have h1 := key r
    have h2 : 0 < r * (-(r * n + q)) := mul_pos h0 (by linarith)
    linarith

/-- The lower bound for a Hermitian matrix whose square is `r²`. -/
private lemma herm_lower {W : SpinMat} {r : ℝ} (hr : 0 ≤ r) (hW : Wᴴ = W)
    (hsq : W * W = ((r * r : ℝ) : ℂ) • (1 : SpinMat)) (ψ : Spinor) :
    -r * reInner ψ ψ ≤ reInner ψ (W *ᵥ ψ) := by
  have hWW : reInner (W *ᵥ ψ) (W *ᵥ ψ) = r * r * reInner ψ ψ := by
    rw [ri_herm hW, mulVec_mulVec, hsq, smul_mulVec, one_mulVec, ri_smul_right]
  refine real_lower hr (ri_self_nonneg ψ) fun t => ?_
  have h := ri_self_nonneg (W *ᵥ ψ + (t : ℂ) • ψ)
  rw [ri_add_left, ri_add_right, ri_add_right, ri_smul_left, ri_smul_left, ri_smul_right,
    ri_smul_right, hWW, ri_herm hW ψ ψ] at h
  linarith

/-- A matrix of trace zero whose square is `r²` has the eigenvalue `-r`. -/
private lemma exists_eig {W : SpinMat} {r : ℝ} (htr : W.trace = 0)
    (hsq : W * W = ((r * r : ℝ) : ℂ) • (1 : SpinMat)) :
    ∃ ψ : Spinor, ψ ≠ 0 ∧ W *ᵥ ψ = (-(r : ℂ)) • ψ := by
  by_cases h : ∀ φ : Spinor, (W - (r : ℂ) • (1 : SpinMat)) *ᵥ φ = 0
  · have hM : W - (r : ℂ) • (1 : SpinMat) = 0 := by
      refine Matrix.ext fun i j => ?_
      have h1 := congrFun (h (Pi.single j 1)) i
      rw [mulVec_single_one] at h1
      first
        | exact h1
        | simpa using h1
    have hW : W = (r : ℂ) • (1 : SpinMat) := sub_eq_zero.mp hM
    have hr : (r : ℂ) = 0 := by
      rw [hW, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
      push_cast at htr
      linear_combination htr / 4
    refine ⟨fun _ => 1, fun h0 => ?_, ?_⟩
    · have h1 : (1 : ℂ) = 0 := congrFun h0 0
      exact one_ne_zero h1
    · rw [hW, hr]
      simp
  · obtain ⟨φ, hφ⟩ := not_forall.mp h
    refine ⟨_, hφ, ?_⟩
    have hz : W * (W - (r : ℂ) • (1 : SpinMat)) = (-(r : ℂ)) • (W - (r : ℂ) • (1 : SpinMat)) := by
      rw [mul_sub, hsq, mul_smul_comm, mul_one, Complex.ofReal_mul]
      module
    rw [mulVec_mulVec, hz, smul_mulVec]

private lemma eq_zero_of_eq_neg' {z : ℂ} (h : z = -z) : z = 0 := by
  linear_combination h / 2

private lemma cl_mul {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i j : Fin 3) :
    c i * c₀ * (c j * c₀) = -(c i * c j) := by
  have h1 : c i * c₀ * (c j * c₀) = c i * (c₀ * c j) * c₀ := by simp only [mul_assoc]
  have h2 : c i * (c j * c₀) * c₀ = c i * c j := by
    have h3 : c i * (c j * c₀) * c₀ = c i * c j * (c₀ * c₀) := by simp only [mul_assoc]
    rw [h3, hc.sq₀, mul_one]
  rw [h1, hc.anti₀ j, mul_neg, neg_mul, h2]

private lemma cl_sq {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) :
    c i * c i = -1 := by
  have h := hc.anti i i
  rw [if_pos rfl] at h
  have h4 : (-2 : SpinMat) = (2 : ℂ) • (-1 : SpinMat) := by
    rw [two_smul]
    norm_num
  calc c i * c i = (1 / 2 : ℂ) • (c i * c i + c i * c i) := by module
    _ = (1 / 2 : ℂ) • ((2 : ℂ) • (-1 : SpinMat)) := by rw [h, h4]
    _ = -1 := by module

private lemma cl_E_sq {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) :
    c i * c₀ * (c i * c₀) = 1 := by
  rw [cl_mul hc, cl_sq hc, neg_neg]

private lemma cl_E_anti {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i j : Fin 3)
    (hij : i ≠ j) : c j * c₀ * (c i * c₀) = -(c i * c₀ * (c j * c₀)) := by
  have h := hc.anti i j
  rw [if_neg hij] at h
  rw [cl_mul hc j i, cl_mul hc i j, neg_neg]
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma cl_E₀ {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) :
    c₀ * (c i * c₀) = -(c i * c₀ * c₀) := by
  rw [← mul_assoc, hc.anti₀, neg_mul]

private lemma cl_herm {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) :
    (c i * c₀)ᴴ = c i * c₀ := by
  rw [conjTranspose_mul, hc.herm, hc.skew, mul_neg, hc.anti₀, neg_neg]

private lemma cl_tr {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) :
    (c i * c₀).trace = 0 := by
  have h := trace_mul_comm (c i) c₀
  rw [hc.anti₀ i, trace_neg] at h
  exact eq_zero_of_eq_neg' h

private lemma cl_tr₀ {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) :
    c₀.trace = 0 := by
  have h1 : c 0 * (c 0 * c₀) = -c₀ := by rw [← mul_assoc, cl_sq hc, neg_mul, one_mul]
  have h2 : (c 0 * c₀) * c 0 = c₀ := by rw [mul_assoc, hc.anti₀, mul_neg, h1, neg_neg]
  have h3 := trace_mul_comm (c 0) (c 0 * c₀)
  rw [h1, h2, trace_neg] at h3
  exact eq_zero_of_eq_neg' h3.symm

/-- The square of a combination of four matrices that square to 1 and anticommute. -/
private lemma comb_sq {A B C D : SpinMat} (hA : A * A = 1) (hB : B * B = 1) (hC : C * C = 1)
    (hD : D * D = 1) (hAB : B * A = -(A * B)) (hAC : C * A = -(A * C)) (hBC : C * B = -(B * C))
    (hAD : D * A = -(A * D)) (hBD : D * B = -(B * D)) (hCD : D * C = -(C * D)) (a b d f : ℂ) :
    (a • A + b • B + d • C + f • D) * (a • A + b • B + d • C + f • D) =
      (a * a + b * b + d * d + f * f) • (1 : SpinMat) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hA, hB, hC, hD, hAB, hAC, hBC,
    hAD, hBD, hCD]
  module

private lemma comb_facts {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀)
    (J : Fin 3 → ℝ) (f r : ℝ) (hr : r * r = (∑ j, J j ^ 2 + 4 * f ^ 2) / 4) {W : SpinMat}
    (hW : W = (1 / 2 : ℂ) • ∑ j, (J j : ℂ) • (c j * c₀) + (f : ℂ) • c₀) :
    Wᴴ = W ∧ W.trace = 0 ∧ W * W = ((r * r : ℝ) : ℂ) • (1 : SpinMat) := by
  have hW' : W = ((J 0 / 2 : ℝ) : ℂ) • (c 0 * c₀) + ((J 1 / 2 : ℝ) : ℂ) • (c 1 * c₀) +
      ((J 2 / 2 : ℝ) : ℂ) • (c 2 * c₀) + (f : ℂ) • c₀ := by
    rw [hW, Fin.sum_univ_three]
    push_cast
    module
  refine ⟨?_, ?_, ?_⟩
  · rw [hW']
    simp only [conjTranspose_add, conjTranspose_smul, star_real, cl_herm hc, hc.herm]
  · rw [hW']
    simp only [trace_add, trace_smul, cl_tr hc, cl_tr₀ hc, smul_zero, add_zero]
  · rw [hW', comb_sq (cl_E_sq hc 0) (cl_E_sq hc 1) (cl_E_sq hc 2) hc.sq₀
      (cl_E_anti hc 0 1 (by decide)) (cl_E_anti hc 0 2 (by decide))
      (cl_E_anti hc 1 2 (by decide)) (cl_E₀ hc 0) (cl_E₀ hc 1) (cl_E₀ hc 2), hr,
      Fin.sum_univ_three]
    congr 1
    push_cast
    ring

theorem prove_lemma_witten_eigenvalue {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (R : E3 → ℝ) (x : E3) :
    let m := wittenScalar K F R x - √(∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2) / 2
    (∀ ψ : Spinor, m * reInner ψ ψ ≤ reInner ψ (wittenV c c₀ e Γ K F R x *ᵥ ψ)) ∧ ∃ ψ : Spinor, ψ ≠ 0 ∧ wittenV c c₀ e Γ K F R x *ᵥ ψ = (m : ℂ) • ψ := by
  intro m
  have hS : 0 ≤ ∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun j _ => sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ,
      r = √(∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2) / 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by
    rw [hrdef]
    exact div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hrr : r * r = (∑ j, currentJ e Γ K j x ^ 2 + 4 * frameDiv e Γ F x ^ 2) / 4 := by
    have h := Real.mul_self_sqrt hS
    rw [hrdef]
    linear_combination h / 4
  have hm : m = wittenScalar K F R x - r :=
    congrArg (fun t : ℝ => wittenScalar K F R x - t) hrdef.symm
  obtain ⟨W, hW⟩ : ∃ W : SpinMat, W = (1 / 2 : ℂ) • ∑ j, (currentJ e Γ K j x : ℂ) • (c j * c₀) +
      (frameDiv e Γ F x : ℂ) • c₀ := ⟨_, rfl⟩
  obtain ⟨hherm, htr, hsq⟩ :=
    comb_facts hc (fun j => currentJ e Γ K j x) (frameDiv e Γ F x) r hrr hW
  have hV : ∀ ψ : Spinor, wittenV c c₀ e Γ K F R x *ᵥ ψ =
      (wittenScalar K F R x : ℂ) • ψ + W *ᵥ ψ := by
    intro ψ
    have h : wittenV c c₀ e Γ K F R x = (wittenScalar K F R x : ℂ) • (1 : SpinMat) + W := by
      rw [hW]
      unfold wittenV
      exact add_assoc _ _ _
    rw [h, add_mulVec, smul_mulVec, one_mulVec]
  refine ⟨fun ψ => ?_, ?_⟩
  · rw [hV, ri_add_right, ri_smul_right, hm]
    have h := herm_lower hr0 hherm hsq ψ
    linarith
  · obtain ⟨ψ, hψ, h⟩ := exists_eig htr hsq
    refine ⟨ψ, hψ, ?_⟩
    rw [hV, h, hm, Complex.ofReal_sub]
    module

private lemma neg_two_eq : (-2 : SpinMat) =
    !![-2, 0, 0, 0; 0, -2, 0, 0; 0, 0, -2, 0; 0, 0, 0, -2] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    first
      | (simp [Matrix.ofNat_apply]; done)
      | (rw [← one_add_one_eq_two]; simp [Matrix.one_apply]; done)
      | (rw [← one_add_one_eq_two]; simp [Matrix.one_apply]; norm_num; done)

set_option maxHeartbeats 4000000 in
theorem prove_exists_clifford : ∃ c c₀, IsClifford c c₀ := by
  refine ⟨![!![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, 0, 0, -Complex.I; 0, 0, Complex.I, 0; 0, Complex.I, 0, 0; -Complex.I, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]],
    !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> (refine Matrix.ext fun a b => ?_) <;> fin_cases a <;> fin_cases b <;>
      simp [conjTranspose_apply]
  · refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [conjTranspose_apply]
  · intro i j
    rw [neg_two_eq]
    fin_cases i <;> fin_cases j <;> (refine Matrix.ext fun a b => ?_) <;>
      fin_cases a <;> fin_cases b <;>
      first
        | (simp [Matrix.mul_apply, Fin.sum_univ_four]; done)
        | (simp [Matrix.mul_apply, Fin.sum_univ_four]; norm_num; done)
        | (norm_num [Matrix.mul_apply, Fin.sum_univ_four, Complex.ext_iff]; done)
  · intro i
    fin_cases i <;> (refine Matrix.ext fun a b => ?_) <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]
  · refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_four]

end MagneticThreshold

end
