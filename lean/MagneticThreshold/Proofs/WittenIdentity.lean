/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # Lemma 2: the identity -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ContDiff ComplexConjugate

noncomputable section

namespace MagneticThreshold

/-! ### Algebra in an abstract real vector space -/

set_option maxHeartbeats 1600000 in
/-- The scalar part of the divergence of the second field. -/
private lemma scalar_div (k : Fin 3 → Fin 3 → ℝ) (dK : Fin 3 → Fin 3 → Fin 3 → ℝ) (dt : Fin 3 → ℝ) (τ : ℝ) (f df : Fin 3 → ℝ)
    (G : Fin 3 → Fin 3 → Fin 3 → ℝ) (hG : ∀ i j l, G i j l = -G i l j) (q : Fin 3 → ℝ) (q0 : ℝ) (m : Fin 3 → Fin 3 → ℝ) (m0 : Fin 3 → ℝ) :
    ∑ i, ((∑ j, (1 / 2 * dK i i j * q j + 1 / 2 * k i j * (2 * m j i + ∑ l, G i j l * q l)) -
        (1 / 2 * dt i * q i + 1 / 2 * τ * (2 * m i i + ∑ l, G i i l * q l)) + (df i * q0 + f i * (2 * m0 i))) +
        (∑ j, 1 / 2 * k i j * q j - 1 / 2 * τ * q i + f i * q0) * ∑ j, G j i j) =
      1 / 2 * ∑ j, (∑ i, (dK i i j - ∑ l, (G i i l * k l j + G i j l * k i l)) - dt j) * q j + (∑ i, (df i + f i * ∑ j, G j i j)) * q0 +
        2 * ∑ i, (∑ j, 1 / 2 * k i j * m j i - 1 / 2 * τ * m i i + f i * m0 i) := by
  have d : ∀ i j, G i j j = 0 := fun i j => by linarith [hG i j j]
  have h10 : ∀ i, G i 1 0 = -G i 0 1 := fun i => hG i 1 0
  have h20 : ∀ i, G i 2 0 = -G i 0 2 := fun i => hG i 2 0
  have h21 : ∀ i, G i 2 1 = -G i 1 2 := fun i => hG i 2 1
  simp only [Fin.sum_univ_three, d, h10, h20, h21]
  ring

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

set_option maxHeartbeats 1600000 in
/-- `Aᵢ + cᵢ S = (Kᵢⱼ - τ δᵢⱼ) cⱼ c₀ / 2 + Fᵢ c₀`, applied to a vector. -/
private lemma abs_B (C : Fin 3 → V → V) (Ca : ∀ i a b, C i (a + b) = C i a + C i b) (Cm : ∀ i (r : ℝ) a, C i (r • a) = r • C i a)
    (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (k : Fin 3 → Fin 3 → ℝ) (hk : ∀ i j, k i j = k j i) (f : Fin 3 → ℝ) (χ : V) (A : Fin 3 → V)
    (hA : ∀ i, A i = (1 / 2 : ℝ) • (∑ j, k i j • C j χ - ∑ l, f l • C l (C i χ))) (i : Fin 3) :
    A i + C i (∑ j, C j (A j)) = ∑ j, (1 / 2 * k i j) • C j χ - (1 / 2 * ∑ j, k j j) • C i χ + f i • χ := by
  have Cn : ∀ i a, C i (-a) = -C i a := fun i a => by
    have := Cm i (-1) a
    simpa only [neg_smul, one_smul] using this
  have a10 : ∀ a, C 1 (C 0 a) = -C 0 (C 1 a) := ac 1 0 (by decide)
  have a20 : ∀ a, C 2 (C 0 a) = -C 0 (C 2 a) := ac 2 0 (by decide)
  have a21 : ∀ a, C 2 (C 1 a) = -C 1 (C 2 a) := ac 2 1 (by decide)
  have k10 : k 1 0 = k 0 1 := hk 1 0
  have k20 : k 2 0 = k 0 2 := hk 2 0
  have k21 : k 2 1 = k 1 2 := hk 2 1
  have h0 := hA 0
  have h1 := hA 1
  have h2 := hA 2
  simp only [Fin.sum_univ_three, k10, k20, k21, a10, a20, a21, sq, sub_eq_add_neg, smul_neg, neg_neg] at h0 h1 h2
  have key : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases key i with rfl | rfl | rfl
  all_goals simp only [Fin.sum_univ_three, h0, h1, h2, k10, k20, k21, sub_eq_add_neg, Ca, Cm, Cn, a10, a20, a21, sq, smul_neg, neg_neg]
  all_goals module

set_option maxHeartbeats 1600000 in
/-- `∑ |∇ᵢψ + Aᵢψ|² - |𝒟ψ + Sψ|²`, multiplied out. -/
private lemma abs_quad (g : V → V → ℝ) (ga : ∀ a b d, g (a + b) d = g a d + g b d) (gm : ∀ (r : ℝ) a b, g (r • a) b = r * g a b)
    (gs : ∀ a b, g a b = g b a)
    (C : Fin 3 → V → V) (Ca : ∀ i a b, C i (a + b) = C i a + C i b) (Cm : ∀ i (r : ℝ) a, C i (r • a) = r • C i a)
    (sk : ∀ i a b, g (C i a) b = -g a (C i b))
    (sq : ∀ i a, C i (C i a) = -a) (ac : ∀ i j, i ≠ j → ∀ a, C i (C j a) = -C j (C i a))
    (k : Fin 3 → Fin 3 → ℝ) (hk : ∀ i j, k i j = k j i) (f : Fin 3 → ℝ) (χ : V) (P A : Fin 3 → V)
    (hA : ∀ i, A i = (1 / 2 : ℝ) • (∑ j, k i j • C j χ - ∑ l, f l • C l (C i χ))) :
    ∑ i, g (P i + A i) (P i + A i) - g (∑ i, C i (P i + A i)) (∑ i, C i (P i + A i)) =
      ∑ i, g (P i) (P i) - g (∑ i, C i (P i)) (∑ i, C i (P i)) +
        2 * ∑ i, (∑ j, 1 / 2 * k i j * g (C j χ) (P i) - 1 / 2 * (∑ j, k j j) * g (C i χ) (P i) + f i * g χ (P i)) +
        (∑ i, ∑ j, k i j ^ 2 + 2 * ∑ i, f i ^ 2 - (∑ j, k j j) ^ 2) / 4 * g χ χ := by
  have Cn : ∀ i a, C i (-a) = -C i a := fun i a => by
    have := Cm i (-1) a
    simpa only [neg_smul, one_smul] using this
  have gn : ∀ a b, g (-a) b = -g a b := fun a b => by
    have := gm (-1) a b
    simpa only [neg_smul, one_smul, neg_mul, one_mul] using this
  have ga' : ∀ a b d, g d (a + b) = g d a + g d b := fun a b d => by rw [gs, ga, gs a, gs b]
  have gm' : ∀ (r : ℝ) a b, g b (r • a) = r * g b a := fun r a b => by rw [gs, gm, gs a]
  have gn' : ∀ a b, g b (-a) = -g b a := fun a b => by rw [gs, gn, gs a]
  have a10 : ∀ a, C 1 (C 0 a) = -C 0 (C 1 a) := ac 1 0 (by decide)
  have a20 : ∀ a, C 2 (C 0 a) = -C 0 (C 2 a) := ac 2 0 (by decide)
  have a21 : ∀ a, C 2 (C 1 a) = -C 1 (C 2 a) := ac 2 1 (by decide)
  have k10 : k 1 0 = k 0 1 := hk 1 0
  have k20 : k 2 0 = k 0 2 := hk 2 0
  have k21 : k 2 1 = k 1 2 := hk 2 1
  have z1 : ∀ i, g χ (C i χ) = 0 := fun i => by linarith [sk i χ χ, gs (C i χ) χ]
  have z2 : ∀ i j, i ≠ j → g χ (C i (C j χ)) = 0 := fun i j hij => by
    have h1 := sk j (C i χ) χ
    have h2 := sk i χ (C j χ)
    have h3 := gs (C j (C i χ)) χ
    rw [ac j i hij.symm χ, gn, gn'] at h3
    rw [ac j i hij.symm χ, gn] at h1
    linarith
  have z01 := z2 0 1 (by decide)
  have z02 := z2 0 2 (by decide)
  have z12 := z2 1 2 (by decide)
  have hB := abs_B C Ca Cm sq ac k hk f χ A hA
  -- the mixed terms
  have cross : ∑ i, g (A i) (P i) - g (∑ j, C j (A j)) (∑ i, C i (P i)) =
      ∑ i, (∑ j, 1 / 2 * k i j * g (C j χ) (P i) - 1 / 2 * (∑ j, k j j) * g (C i χ) (P i) + f i * g χ (P i)) := by
    have h : ∀ i, g (A i) (P i) - g (∑ j, C j (A j)) (C i (P i)) =
        ∑ j, 1 / 2 * k i j * g (C j χ) (P i) - 1 / 2 * (∑ j, k j j) * g (C i χ) (P i) + f i * g χ (P i) := fun i => by
      have h1 : g (A i + C i (∑ j, C j (A j))) (P i) = g (A i) (P i) - g (∑ j, C j (A j)) (C i (P i)) := by
        rw [ga, sk]; ring
      rw [← h1, hB i]
      simp only [Fin.sum_univ_three, sub_eq_add_neg, ga, gm, gn] <;> ring
    have hsum : ∀ S : V, ∑ i, g (A i) (P i) - g S (∑ i, C i (P i)) = ∑ i, (g (A i) (P i) - g S (C i (P i))) := fun S => by
      simp only [Fin.sum_univ_three, ga']
      ring
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ => h i
  -- the squares
  have hS : ∑ j, C j (A j) = (-(1 / 2) * ∑ j, k j j) • χ + ∑ l, (-(1 / 2) * f l) • C l χ := by
    simp only [Fin.sum_univ_three, hA, k10, k20, k21, sub_eq_add_neg, Ca, Cm, Cn, a10, a20, a21, sq, smul_neg, neg_neg]
    module
  have squares : ∑ i, g (A i) (A i) - g (∑ j, C j (A j)) (∑ j, C j (A j)) =
      (∑ i, ∑ j, k i j ^ 2 + 2 * ∑ i, f i ^ 2 - (∑ j, k j j) ^ 2) / 4 * g χ χ := by
    rw [hS]
    simp only [Fin.sum_univ_three, hA, k10, k20, k21, sub_eq_add_neg, ga, gm, gn, ga', gm', gn', sk, Ca, Cm, Cn, a10, a20, a21, sq,
      smul_neg, neg_neg, z1, z01, z02, z12]
    ring
  have hD : ∑ i, C i (P i + A i) = ∑ i, C i (P i) + ∑ j, C j (A j) := by
    simp only [Ca, Finset.sum_add_distrib]
  rw [hD, ← cross, ← squares]
  have e1 : ∀ a b, g (a + b) (a + b) = g a a + 2 * g b a + g b b := fun a b => by
    rw [ga, ga', ga', gs a b]; ring
  rw [e1]
  simp only [e1, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

end Abstract

/-! ### The inner product and the Clifford matrices -/

private lemma reInner_eq (φ ψ : Spinor) : reInner φ ψ = ∑ a, ((φ a).re * (ψ a).re + (φ a).im * (ψ a).im) := by
  unfold reInner dotProduct
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma reInner_symm (φ ψ : Spinor) : reInner φ ψ = reInner ψ φ := by
  rw [reInner_eq, reInner_eq]
  exact Finset.sum_congr rfl fun a _ => by ring

private lemma reInner_add (φ χ ψ : Spinor) : reInner (φ + χ) ψ = reInner φ ψ + reInner χ ψ := by
  rw [reInner_eq, reInner_eq, reInner_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.add_apply, Complex.add_re, Complex.add_im]
  ring

private lemma reInner_smul (r : ℝ) (φ ψ : Spinor) : reInner (r • φ) ψ = r * reInner φ ψ := by
  rw [reInner_eq, reInner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul, smul_eq_mul]
  ring

private lemma reInner_add' (φ χ ψ : Spinor) : reInner ψ (φ + χ) = reInner ψ φ + reInner ψ χ := by
  rw [reInner_symm, reInner_add, reInner_symm φ, reInner_symm χ]

private lemma reInner_smul' (r : ℝ) (φ ψ : Spinor) : reInner ψ (r • φ) = r * reInner ψ φ := by
  rw [reInner_symm, reInner_smul, reInner_symm φ]

private lemma reInner_neg (φ ψ : Spinor) : reInner (-φ) ψ = -reInner φ ψ := by
  have := reInner_smul (-1) φ ψ
  simpa only [neg_smul, one_smul, neg_mul, one_mul] using this

private lemma reInner_neg' (φ ψ : Spinor) : reInner ψ (-φ) = -reInner ψ φ := by
  rw [reInner_symm, reInner_neg, reInner_symm φ]

private lemma reInner_mulVec (M : SpinMat) (φ ψ : Spinor) : reInner (M *ᵥ φ) ψ = reInner φ (Mᴴ *ᵥ ψ) := by
  unfold reInner
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private lemma ofReal_smul_spinor (r : ℝ) (v : Spinor) : (r : ℂ) • v = r • v := by
  funext a
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]

private lemma half_smul_spinor (v : Spinor) : (1 / 2 : ℂ) • v = (1 / 2 : ℝ) • v := by
  have h : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [← ofReal_smul_spinor, h]

private lemma mulVec_rsmul (M : SpinMat) (r : ℝ) (v : Spinor) : M *ᵥ (r • v) = r • (M *ᵥ v) := by
  rw [← ofReal_smul_spinor, ← ofReal_smul_spinor, Matrix.mulVec_smul]

private lemma cliff_skew {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) (a b : Spinor) :
    reInner (c i *ᵥ a) b = -reInner a (c i *ᵥ b) := by
  rw [reInner_mulVec, hc.skew, Matrix.neg_mulVec, reInner_neg']

private lemma cliff_sq {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i : Fin 3) (a : Spinor) :
    c i *ᵥ (c i *ᵥ a) = -a := by
  have h : c i * c i + c i * c i = -2 := (hc.anti i i).trans (if_pos rfl)
  have h2 : (-2 : SpinMat) = (2 : ℂ) • (-1 : SpinMat) := by
    rw [two_smul, ← neg_add, one_add_one_eq_two]
  have h3 : c i * c i = -1 := by
    calc c i * c i = (1 / 2 : ℂ) • (c i * c i + c i * c i) := by module
      _ = -1 := by rw [h, h2, smul_smul]; norm_num
  rw [Matrix.mulVec_mulVec, h3, Matrix.neg_mulVec, Matrix.one_mulVec]

private lemma cliff_anti {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (i j : Fin 3) (hij : i ≠ j) (a : Spinor) :
    c i *ᵥ (c j *ᵥ a) = -(c j *ᵥ (c i *ᵥ a)) := by
  have h : c i * c j + c j * c i = 0 := (hc.anti i j).trans (if_neg hij)
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, eq_neg_of_add_eq_zero_left h, Matrix.neg_mulVec]

private lemma cliff_norm₀ {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (a : Spinor) :
    reInner (c₀ *ᵥ a) (c₀ *ᵥ a) = reInner a a := by
  rw [reInner_mulVec, hc.herm, Matrix.mulVec_mulVec, hc.sq₀, Matrix.one_mulVec]

private lemma cliff_herm {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (j : Fin 3) : (c j * c₀)ᴴ = c j * c₀ := by
  rw [Matrix.conjTranspose_mul, hc.herm, hc.skew, Matrix.mul_neg, hc.anti₀, neg_neg]

private lemma wittenA_mulVec (c : Fin 3 → SpinMat) (c₀ : SpinMat) (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (i : Fin 3) (x : E3)
    (v : Spinor) :
    wittenA c c₀ K F i x *ᵥ v =
      (1 / 2 : ℝ) • (∑ j, K i j x • (c j *ᵥ (c₀ *ᵥ v)) - ∑ l, F l x • (c l *ᵥ (c i *ᵥ (c₀ *ᵥ v)))) := by
  unfold wittenA cliffVec
  rw [Matrix.smul_mulVec, half_smul_spinor, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.sum_mulVec,
    Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, ofReal_smul_spinor]

/-- For Hermitian `M` and skew-Hermitian `s`. -/
private lemma comm_term (M s : SpinMat) (hM : Mᴴ = M) (hs : sᴴ = -s) (v : Spinor) :
    2 * reInner (M *ᵥ v) (s *ᵥ v) = -reInner v ((s * M - M * s) *ᵥ v) := by
  have h1 : reInner (M *ᵥ v) (s *ᵥ v) = reInner v ((M * s) *ᵥ v) := by
    rw [reInner_mulVec, hM, Matrix.mulVec_mulVec]
  have h2 : reInner (M *ᵥ v) (s *ᵥ v) = -reInner v ((s * M) *ᵥ v) := by
    rw [reInner_symm, reInner_mulVec, hs, Matrix.neg_mulVec, reInner_neg', Matrix.mulVec_mulVec]
  rw [Matrix.sub_mulVec, sub_eq_add_neg, reInner_add', reInner_neg']
  linarith

/-- The second part of the vector field, at one point. -/
private lemma field_split {c : Fin 3 → SpinMat} {c₀ : SpinMat} (hc : IsClifford c c₀) (e : Fin 3 → E3 → E3) (σ : Fin 3 → E3 → SpinMat)
    (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (ψ : E3 → Spinor) (y : E3) (hk : ∀ i j, K i j y = K j i y) (i : Fin 3) :
    reInner (ψ y) (hatDeriv c c₀ e σ K F i ψ y + c i *ᵥ hatDirac c c₀ e σ K F ψ y) =
      reInner (ψ y) (spinDeriv e σ i ψ y + c i *ᵥ dirac c e σ ψ y) +
        (∑ j, 1 / 2 * K i j y * reInner (ψ y) ((c j * c₀) *ᵥ ψ y) - 1 / 2 * traceK K y * reInner (ψ y) ((c i * c₀) *ᵥ ψ y) +
          F i y * reInner (ψ y) (c₀ *ᵥ ψ y)) := by
  have hB := abs_B (fun i v => c i *ᵥ v) (fun i a b => Matrix.mulVec_add (c i) a b) (fun i r a => mulVec_rsmul (c i) r a) (cliff_sq hc)
    (cliff_anti hc) (fun i j => K i j y) hk (fun i => F i y) (c₀ *ᵥ ψ y) (fun i => wittenA c c₀ K F i y *ᵥ ψ y)
    (fun i => wittenA_mulVec c c₀ K F i y (ψ y)) i
  have hsplit : hatDeriv c c₀ e σ K F i ψ y + c i *ᵥ hatDirac c c₀ e σ K F ψ y =
      (spinDeriv e σ i ψ y + c i *ᵥ dirac c e σ ψ y) +
        (wittenA c c₀ K F i y *ᵥ ψ y + c i *ᵥ ∑ j, c j *ᵥ (wittenA c c₀ K F j y *ᵥ ψ y)) := by
    unfold hatDirac hatDeriv dirac
    simp only [Matrix.mulVec_add, Finset.sum_add_distrib]
    abel
  have hB' : wittenA c c₀ K F i y *ᵥ ψ y + c i *ᵥ ∑ j, c j *ᵥ (wittenA c c₀ K F j y *ᵥ ψ y) =
      ∑ j, (1 / 2 * K i j y) • (c j *ᵥ (c₀ *ᵥ ψ y)) - (1 / 2 * ∑ j, K j j y) • (c i *ᵥ (c₀ *ᵥ ψ y)) + F i y • (c₀ *ᵥ ψ y) := hB
  rw [hsplit, reInner_add', hB']
  simp only [Fin.sum_univ_three, traceK, sub_eq_add_neg, reInner_add', reInner_neg', reInner_smul', Matrix.mulVec_mulVec] <;> ring

/-- `V` as a quadratic form. -/
private lemma wittenV_form (c : Fin 3 → SpinMat) (c₀ : SpinMat) (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ)
    (K : Fin 3 → Fin 3 → E3 → ℝ) (F : Fin 3 → E3 → ℝ) (R : E3 → ℝ) (x : E3) (v : Spinor) :
    reInner v (wittenV c c₀ e Γ K F R x *ᵥ v) =
      wittenScalar K F R x * reInner v v + 1 / 2 * ∑ j, currentJ e Γ K j x * reInner v ((c j * c₀) *ᵥ v) +
        frameDiv e Γ F x * reInner v (c₀ *ᵥ v) := by
  unfold wittenV
  rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, half_smul_spinor,
    ofReal_smul_spinor, ofReal_smul_spinor, reInner_add', reInner_add', reInner_smul', reInner_smul', reInner_smul', Matrix.sum_mulVec]
  simp only [Fin.sum_univ_three, Matrix.smul_mulVec, ofReal_smul_spinor, reInner_add', reInner_smul'] <;> ring

/-! ### Derivatives -/

/-- The product rule for `reInner`. -/
private lemma hasFDerivAt_reInner {u w : E3 → Spinor} {x : E3} (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    DifferentiableAt ℝ (fun y => reInner (u y) (w y)) x ∧
      ∀ v, fderiv ℝ (fun y => reInner (u y) (w y)) x v = reInner (fderiv ℝ u x v) (w x) + reInner (u x) (fderiv ℝ w x v) := by
  let B₀ : Spinor →ₗ[ℝ] Spinor →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ reInner reInner_add (fun r a b => reInner_smul r a b)
    (fun a b d => reInner_add' b d a) (fun r a b => reInner_smul' r b a)
  let B : Spinor →L[ℝ] Spinor →L[ℝ] ℝ := LinearMap.toContinuousBilinearMap B₀
  have h := B.hasFDerivAt_of_bilinear hu.hasFDerivAt hw.hasFDerivAt
  have h' : HasFDerivAt (fun y => reInner (u y) (w y)) (B.precompR E3 (u x) (fderiv ℝ w x) + B.precompL E3 (fderiv ℝ u x) (w x)) x := h
  refine ⟨h'.differentiableAt, fun v => ?_⟩
  rw [h'.fderiv, _root_.add_apply, add_comm]
  rfl

private lemma hasFDerivAt_mulVec (M : SpinMat) {u : E3 → Spinor} {x : E3} (hu : DifferentiableAt ℝ u x) :
    DifferentiableAt ℝ (fun y => M *ᵥ u y) x ∧ ∀ v, fderiv ℝ (fun y => M *ᵥ u y) x v = M *ᵥ fderiv ℝ u x v := by
  let L₀ : Spinor →ₗ[ℝ] Spinor :=
    { toFun := fun v => M *ᵥ v
      map_add' := fun a b => Matrix.mulVec_add M a b
      map_smul' := fun r a => mulVec_rsmul M r a }
  let L : Spinor →L[ℝ] Spinor := LinearMap.toContinuousLinearMap L₀
  have h' : HasFDerivAt (fun y => M *ᵥ u y) (L.comp (fderiv ℝ u x)) x := by
    have h := L.hasFDerivAt.comp x hu.hasFDerivAt
    exact h
  refine ⟨h'.differentiableAt, fun v => ?_⟩
  rw [h'.fderiv]
  rfl

/-- The derivative of `Re ⟨ψ, M ψ⟩` for a Hermitian matrix `M`. -/
private lemma fderiv_quad (M : SpinMat) (hM : Mᴴ = M) {ψ : E3 → Spinor} {x : E3} (hψ : DifferentiableAt ℝ ψ x) :
    DifferentiableAt ℝ (fun y => reInner (ψ y) (M *ᵥ ψ y)) x ∧
      ∀ v, fderiv ℝ (fun y => reInner (ψ y) (M *ᵥ ψ y)) x v = 2 * reInner (M *ᵥ ψ x) (fderiv ℝ ψ x v) := by
  obtain ⟨h1, h2⟩ := hasFDerivAt_mulVec M hψ
  obtain ⟨h3, h4⟩ := hasFDerivAt_reInner hψ h1
  refine ⟨h3, fun v => ?_⟩
  have h5 : fderiv ℝ (fun y => reInner (ψ y) (M *ᵥ ψ y)) x v =
      reInner (fderiv ℝ ψ x v) (M *ᵥ ψ x) + reInner (ψ x) (fderiv ℝ (fun y => M *ᵥ ψ y) x v) := h4 v
  rw [h5, h2, reInner_symm (fderiv ℝ ψ x v), reInner_mulVec M (ψ x) (fderiv ℝ ψ x v), hM]
  ring

/-- The same along the frame, with the covariant derivative. -/
private lemma fderiv_quad_spin (M : SpinMat) (hM : Mᴴ = M) (e : Fin 3 → E3 → E3) (σ : Fin 3 → E3 → SpinMat) {ψ : E3 → Spinor} {x : E3}
    (hψ : DifferentiableAt ℝ ψ x) (i : Fin 3) (hs : (σ i x)ᴴ = -σ i x) :
    fderiv ℝ (fun y => reInner (ψ y) (M *ᵥ ψ y)) x (e i x) =
      2 * reInner (M *ᵥ ψ x) (spinDeriv e σ i ψ x) + reInner (ψ x) ((σ i x * M - M * σ i x) *ᵥ ψ x) := by
  rw [(fderiv_quad M hM hψ).2]
  have h := comm_term M (σ i x) hM hs (ψ x)
  unfold spinDeriv
  rw [reInner_add']
  linarith

/-- The second part of the vector field: its derivative. -/
private lemma second_deriv (a : Fin 3 → E3 → ℝ) (t b : E3 → ℝ) (q : Fin 3 → E3 → ℝ) (p q₀ : E3 → ℝ) {x : E3}
    (ha : ∀ j, DifferentiableAt ℝ (a j) x) (ht : DifferentiableAt ℝ t x) (hb : DifferentiableAt ℝ b x)
    (hq : ∀ j, DifferentiableAt ℝ (q j) x) (hp : DifferentiableAt ℝ p x) (hq₀ : DifferentiableAt ℝ q₀ x) :
    DifferentiableAt ℝ (fun y => ∑ j, 1 / 2 * a j y * q j y - 1 / 2 * t y * p y + b y * q₀ y) x ∧
      ∀ v, fderiv ℝ (fun y => ∑ j, 1 / 2 * a j y * q j y - 1 / 2 * t y * p y + b y * q₀ y) x v =
        ∑ j, (1 / 2 * fderiv ℝ (a j) x v * q j x + 1 / 2 * a j x * fderiv ℝ (q j) x v) -
          (1 / 2 * fderiv ℝ t x v * p x + 1 / 2 * t x * fderiv ℝ p x v) + (fderiv ℝ b x v * q₀ x + b x * fderiv ℝ q₀ x v) := by
  have h1 : ∀ j, HasFDerivAt (fun y => 1 / 2 * a j y * q j y) ((1 / 2 * a j x) • fderiv ℝ (q j) x + q j x • ((1 / 2 : ℝ) • fderiv ℝ (a j) x)) x :=
    fun j => ((ha j).hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_mul (hq j).hasFDerivAt
  have h2 : HasFDerivAt (fun y => 1 / 2 * t y * p y) ((1 / 2 * t x) • fderiv ℝ p x + p x • ((1 / 2 : ℝ) • fderiv ℝ t x)) x :=
    (ht.hasFDerivAt.const_mul (1 / 2 : ℝ)).fun_mul hp.hasFDerivAt
  have h3 : HasFDerivAt (fun y => b y * q₀ y) (b x • fderiv ℝ q₀ x + q₀ x • fderiv ℝ b x) x := hb.hasFDerivAt.fun_mul hq₀.hasFDerivAt
  have h0 : HasFDerivAt (fun y => ∑ j, 1 / 2 * a j y * q j y)
      (∑ j, ((1 / 2 * a j x) • fderiv ℝ (q j) x + q j x • ((1 / 2 : ℝ) • fderiv ℝ (a j) x))) x := HasFDerivAt.fun_sum fun j _ => h1 j
  have h4 : HasFDerivAt (fun y => ∑ j, 1 / 2 * a j y * q j y - 1 / 2 * t y * p y + b y * q₀ y) _ x := (h0.fun_sub h2).fun_add h3
  refine ⟨h4.differentiableAt, fun v => ?_⟩
  rw [h4.fderiv]
  simp only [Fin.sum_univ_three, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma frameDiv_congr_add (e : Fin 3 → E3 → E3) (Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ) {W U V : Fin 3 → E3 → ℝ} {x : E3}
    (h : ∀ i, W i =ᶠ[𝓝 x] fun y => U i y + V i y) (hU : ∀ i, DifferentiableAt ℝ (U i) x) (hV : ∀ i, DifferentiableAt ℝ (V i) x) :
    frameDiv e Γ W x = frameDiv e Γ U x + frameDiv e Γ V x := by
  unfold frameDiv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (W i) x = fderiv ℝ (U i) x + fderiv ℝ (V i) x := by
    rw [(h i).fderiv_eq]
    exact fderiv_fun_add (hU i) (hV i)
  have h2 : W i x = U i x + V i x := (h i).eq_of_nhds
  rw [h1, h2, _root_.add_apply]
  ring

private lemma spinDeriv_differentiableAt {Ω : Set E3} (hΩ : IsOpen Ω) {e : Fin 3 → E3 → E3} {σ : Fin 3 → E3 → SpinMat}
    (he : ∀ i, ContDiffOn ℝ 1 (e i) Ω) (hσ : ∀ i a b, ContDiffOn ℝ 1 (fun y => σ i y a b) Ω) {ψ : E3 → Spinor} (hψ : ContDiffOn ℝ 2 ψ Ω)
    {x : E3} (hx : x ∈ Ω) (i : Fin 3) : DifferentiableAt ℝ (fun y => spinDeriv e σ i ψ y) x := by
  have hn : Ω ∈ 𝓝 x := hΩ.mem_nhds hx
  have h1 : ContDiffAt ℝ 2 ψ x := hψ.contDiffAt hn
  have h2 : DifferentiableAt ℝ (fderiv ℝ ψ) x := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ ψ) x := h1.fderiv_right (by norm_num)
    exact h.differentiableAt one_ne_zero
  have h3 : DifferentiableAt ℝ (e i) x := ((he i).contDiffAt hn).differentiableAt one_ne_zero
  have h4 : DifferentiableAt ℝ ψ x := h1.differentiableAt two_ne_zero
  have h5 : ∀ a b, DifferentiableAt ℝ (fun y => σ i y a b) x := fun a b => ((hσ i a b).contDiffAt hn).differentiableAt one_ne_zero
  have h6 : DifferentiableAt ℝ (fun y => σ i y *ᵥ ψ y) x := by
    refine differentiableAt_pi.2 fun a => ?_
    have h7 : ∀ b, DifferentiableAt ℝ (fun y => ψ y b) x := fun b => differentiableAt_pi.1 h4 b
    have h8 : DifferentiableAt ℝ (fun y => ∑ b, σ i y a b * ψ y b) x := DifferentiableAt.fun_sum fun b _ => (h5 a b).fun_mul (h7 b)
    exact h8
  have h9 := (h2.clm_apply h3).fun_add h6
  exact h9

theorem prove_lemma_witten {Ω : Set E3} {c : Fin 3 → SpinMat} {c₀ : SpinMat} {e : Fin 3 → E3 → E3} {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} {σ : Fin 3 → E3 → SpinMat}
    {R : E3 → ℝ} (hframe : IsSpinFrame Ω c c₀ e Γ σ) (hSL : SchrodingerLichnerowicz Ω c e Γ σ R) (he : ∀ i, ContDiffOn ℝ 1 (e i) Ω)
    (hσ : ∀ i a b, ContDiffOn ℝ 1 (fun y => σ i y a b) Ω) {K : Fin 3 → Fin 3 → E3 → ℝ} (hK : ∀ i j, ContDiffOn ℝ 1 (K i j) Ω) (hsymm : ∀ i j, ∀ x ∈ Ω, K i j x = K j i x)
    {F : Fin 3 → E3 → ℝ} (hF : ∀ i, ContDiffOn ℝ 1 (F i) Ω) {ψ : E3 → Spinor} (hψ : ContDiffOn ℝ 2 ψ Ω) {x : E3} (hx : x ∈ Ω) :
    frameDiv e Γ (fun i y => reInner (ψ y) (hatDeriv c c₀ e σ K F i ψ y + c i *ᵥ hatDirac c c₀ e σ K F ψ y)) x =
      ∑ i, reInner (hatDeriv c c₀ e σ K F i ψ x) (hatDeriv c c₀ e σ K F i ψ x) - reInner (hatDirac c c₀ e σ K F ψ x) (hatDirac c c₀ e σ K F ψ x) +
        reInner (ψ x) (wittenV c c₀ e Γ K F R x *ᵥ ψ x) := by
  have hc := hframe.clifford
  have hn : Ω ∈ 𝓝 x := hframe.isOpen.mem_nhds hx
  have dψ : DifferentiableAt ℝ ψ x := (hψ.contDiffAt hn).differentiableAt two_ne_zero
  have dK : ∀ i j, DifferentiableAt ℝ (K i j) x := fun i j => ((hK i j).contDiffAt hn).differentiableAt one_ne_zero
  have dF : ∀ i, DifferentiableAt ℝ (F i) x := fun i => ((hF i).contDiffAt hn).differentiableAt one_ne_zero
  have dt : DifferentiableAt ℝ (traceK K) x := by
    have h : DifferentiableAt ℝ (fun y => ∑ i, K i i y) x := DifferentiableAt.fun_sum fun i _ => dK i i
    exact h
  have dS := spinDeriv_differentiableAt hframe.isOpen he hσ hψ hx
  have dD : DifferentiableAt ℝ (fun y => dirac c e σ ψ y) x := by
    have h : DifferentiableAt ℝ (fun y => ∑ i, c i *ᵥ spinDeriv e σ i ψ y) x :=
      DifferentiableAt.fun_sum fun i _ => (hasFDerivAt_mulVec (c i) (dS i)).1
    exact h
  -- the first part
  have dU : ∀ i, DifferentiableAt ℝ (fun y => reInner (ψ y) (spinDeriv e σ i ψ y + c i *ᵥ dirac c e σ ψ y)) x := fun i =>
    (hasFDerivAt_reInner dψ ((dS i).fun_add (hasFDerivAt_mulVec (c i) dD).1)).1
  -- the second part
  have hq := fun j => fderiv_quad (c j * c₀) (cliff_herm hc j) dψ
  have hq₀ := fderiv_quad c₀ hc.herm dψ
  have hV := fun i => second_deriv (fun j => K i j) (traceK K) (F i) (fun j y => reInner (ψ y) ((c j * c₀) *ᵥ ψ y))
    (fun y => reInner (ψ y) ((c i * c₀) *ᵥ ψ y)) (fun y => reInner (ψ y) (c₀ *ᵥ ψ y)) (dK i) dt (dF i) (fun j => (hq j).1) (hq i).1 hq₀.1
  have key := frameDiv_congr_add e Γ
    (W := fun i y => reInner (ψ y) (hatDeriv c c₀ e σ K F i ψ y + c i *ᵥ hatDirac c c₀ e σ K F ψ y))
    (U := fun i y => reInner (ψ y) (spinDeriv e σ i ψ y + c i *ᵥ dirac c e σ ψ y))
    (V := fun i y => ∑ j, 1 / 2 * K i j y * reInner (ψ y) ((c j * c₀) *ᵥ ψ y) - 1 / 2 * traceK K y * reInner (ψ y) ((c i * c₀) *ᵥ ψ y) +
      F i y * reInner (ψ y) (c₀ *ᵥ ψ y)) (x := x)
    (fun i => by
      filter_upwards [hn] with y hy
      exact field_split hc e σ K F ψ y (fun i j => hsymm i j y hy) i) dU (fun i => (hV i).1)
  rw [key, hSL ψ hψ x hx]
  -- derivatives of the quadratic forms along the frame
  have eq : ∀ i j, fderiv ℝ (fun y => reInner (ψ y) ((c j * c₀) *ᵥ ψ y)) x (e i x) =
      2 * reInner ((c j * c₀) *ᵥ ψ x) (spinDeriv e σ i ψ x) + ∑ l, Γ i j l x * reInner (ψ x) ((c l * c₀) *ᵥ ψ x) := fun i j => by
    rw [fderiv_quad_spin (c j * c₀) (cliff_herm hc j) e σ dψ i (hframe.skew i x hx)]
    have h : σ i x * (c j * c₀) - c j * c₀ * σ i x = ∑ l, (Γ i j l x : ℂ) • (c l * c₀) := by
      rw [Matrix.mul_assoc (c j) c₀, ← hframe.commutes₀ i x hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.sub_mul,
        hframe.commutes i j x hx, Matrix.sum_mul]
      simp only [Matrix.smul_mul]
    rw [h, Matrix.sum_mulVec]
    simp only [Fin.sum_univ_three, Matrix.smul_mulVec, ofReal_smul_spinor, reInner_add', reInner_smul']
  have eq₀ : ∀ i, fderiv ℝ (fun y => reInner (ψ y) (c₀ *ᵥ ψ y)) x (e i x) = 2 * reInner (c₀ *ᵥ ψ x) (spinDeriv e σ i ψ x) := fun i => by
    rw [fderiv_quad_spin c₀ hc.herm e σ dψ i (hframe.skew i x hx), hframe.commutes₀ i x hx, sub_self, Matrix.zero_mulVec]
    have h : reInner (ψ x) 0 = 0 := by simp [reInner]
    rw [h, add_zero]
  -- the divergence of the second part
  have hdiv : frameDiv e Γ (fun i y => ∑ j, 1 / 2 * K i j y * reInner (ψ y) ((c j * c₀) *ᵥ ψ y) -
      1 / 2 * traceK K y * reInner (ψ y) ((c i * c₀) *ᵥ ψ y) + F i y * reInner (ψ y) (c₀ *ᵥ ψ y)) x =
      1 / 2 * ∑ j, currentJ e Γ K j x * reInner (ψ x) ((c j * c₀) *ᵥ ψ x) + frameDiv e Γ F x * reInner (ψ x) (c₀ *ᵥ ψ x) +
        2 * ∑ i, (∑ j, 1 / 2 * K i j x * reInner ((c j * c₀) *ᵥ ψ x) (spinDeriv e σ i ψ x) -
          1 / 2 * traceK K x * reInner ((c i * c₀) *ᵥ ψ x) (spinDeriv e σ i ψ x) + F i x * reInner (c₀ *ᵥ ψ x) (spinDeriv e σ i ψ x)) := by
    have hs := scalar_div (fun i j => K i j x) (fun i j l => fderiv ℝ (K j l) x (e i x)) (fun i => fderiv ℝ (traceK K) x (e i x)) (traceK K x)
      (fun i => F i x) (fun i => fderiv ℝ (F i) x (e i x)) (fun i j l => Γ i j l x) (fun i j l => hframe.metric i j l x hx)
      (fun j => reInner (ψ x) ((c j * c₀) *ᵥ ψ x)) (reInner (ψ x) (c₀ *ᵥ ψ x))
      (fun j i => reInner ((c j * c₀) *ᵥ ψ x) (spinDeriv e σ i ψ x)) (fun i => reInner (c₀ *ᵥ ψ x) (spinDeriv e σ i ψ x))
    refine Eq.trans ?_ hs
    unfold frameDiv
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hV i).2 (e i x)]
    simp only [eq, eq₀]
  rw [hdiv, wittenV_form]
  -- the squares
  have hquad := abs_quad reInner reInner_add reInner_smul reInner_symm (fun i v => c i *ᵥ v) (fun i a b => Matrix.mulVec_add (c i) a b)
    (fun i r a => mulVec_rsmul (c i) r a) (cliff_skew hc) (cliff_sq hc) (cliff_anti hc) (fun i j => K i j x) (fun i j => hsymm i j x hx)
    (fun i => F i x) (c₀ *ᵥ ψ x) (fun i => spinDeriv e σ i ψ x) (fun i => wittenA c c₀ K F i x *ᵥ ψ x)
    (fun i => wittenA_mulVec c c₀ K F i x (ψ x))
  have hquad' : ∑ i, reInner (hatDeriv c c₀ e σ K F i ψ x) (hatDeriv c c₀ e σ K F i ψ x) -
      reInner (hatDirac c c₀ e σ K F ψ x) (hatDirac c c₀ e σ K F ψ x) =
      ∑ i, reInner (spinDeriv e σ i ψ x) (spinDeriv e σ i ψ x) - reInner (dirac c e σ ψ x) (dirac c e σ ψ x) +
        2 * ∑ i, (∑ j, 1 / 2 * K i j x * reInner (c j *ᵥ (c₀ *ᵥ ψ x)) (spinDeriv e σ i ψ x) -
          1 / 2 * traceK K x * reInner (c i *ᵥ (c₀ *ᵥ ψ x)) (spinDeriv e σ i ψ x) + F i x * reInner (c₀ *ᵥ ψ x) (spinDeriv e σ i ψ x)) +
        (∑ i, ∑ j, K i j x ^ 2 + 2 * ∑ i, F i x ^ 2 - traceK K x ^ 2) / 4 * reInner (c₀ *ᵥ ψ x) (c₀ *ᵥ ψ x) := hquad
  rw [cliff_norm₀ hc] at hquad'
  simp only [Matrix.mulVec_mulVec] at hquad'
  rw [hquad']
  unfold wittenScalar
  ring

end MagneticThreshold

end
