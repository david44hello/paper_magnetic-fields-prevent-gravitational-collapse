/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.Lichnerowicz
public import MagneticThreshold.Proofs.WittenIdentity

/-! # Lemma 2 for the Levi-Civita connection of a frame -/

@[expose] public section

open MeasureTheory Filter Topology Set Matrix
open scoped ContDiff ComplexConjugate

noncomputable section

namespace MagneticThreshold

/-- The commutator of a product of two Clifford matrices with a third one. -/
private theorem wf_comm_three {c : Fin 3 → SpinMat} (h : ∀ i j, c i * c j + c j * c i = if i = j then -2 else 0) (a b j : Fin 3) :
    c a * c b * c j - c j * (c a * c b) = (if a = j then (2 : ℂ) else 0) • c b - (if b = j then (2 : ℂ) else 0) • c a := by
  have e : c a * c b * c j - c j * (c a * c b) = c a * (c b * c j + c j * c b) - (c a * c j + c j * c a) * c b := by
    simp only [mul_add, add_mul, mul_assoc]
    abel
  have two : (2 : SpinMat) = 1 + 1 := one_add_one_eq_two.symm
  rw [e, h b j, h a j]
  split_ifs <;>
    simp only [two, two_smul, zero_smul, mul_zero, zero_mul, mul_neg, neg_mul, mul_add, add_mul, mul_one, one_mul] <;>
    abel

private theorem wf_sum_three (c : Fin 3 → SpinMat) (G : Fin 3 → Fin 3 → ℂ) (hG : ∀ a b, G a b = -G b a) (j : Fin 3) :
    (1 / 4 : ℂ) • ∑ a, ∑ b, G a b • ((if a = j then (2 : ℂ) else 0) • c b - (if b = j then (2 : ℂ) else 0) • c a) = ∑ k, G j k • c k := by
  have e1 : ∑ a, ∑ b, G a b • ((if a = j then (2 : ℂ) else 0) • c b) = (2 : ℂ) • ∑ k, G j k • c k := by
    rw [Finset.sum_eq_single j]
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [if_pos rfl, smul_comm]
    · intro a _ ha
      refine Finset.sum_eq_zero fun b _ => ?_
      simp only [if_neg ha, zero_smul, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have e2 : ∑ a, ∑ b, G a b • ((if b = j then (2 : ℂ) else 0) • c a) = -((2 : ℂ) • ∑ k, G j k • c k) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl, hG a j, neg_smul, smul_comm]
    · intro b _ hb
      simp only [if_neg hb, zero_smul, smul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  have e3 : ∑ a, ∑ b, G a b • ((if a = j then (2 : ℂ) else 0) • c b - (if b = j then (2 : ℂ) else 0) • c a) =
      ∑ a, ∑ b, G a b • ((if a = j then (2 : ℂ) else 0) • c b) - ∑ a, ∑ b, G a b • ((if b = j then (2 : ℂ) else 0) • c a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => smul_sub _ _ _
  have q : (1 / 4 : ℂ) * (2 + 2) = 1 := by norm_num
  rw [e3, e1, e2, sub_neg_eq_add, ← add_smul, smul_smul, q, one_smul]

private theorem wf_comm_sum {c : Fin 3 → SpinMat} (h : ∀ i j, c i * c j + c j * c i = if i = j then -2 else 0)
    (G : Fin 3 → Fin 3 → ℂ) (hG : ∀ a b, G a b = -G b a) (j : Fin 3) :
    ((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b)) * c j - c j * ((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b)) = ∑ k, G j k • c k := by
  rw [← wf_sum_three c G hG j, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, wf_comm_three h a b j]

private theorem wf_skew_sum {c : Fin 3 → SpinMat} (h : ∀ i, (c i)ᴴ = -c i)
    (G : Fin 3 → Fin 3 → ℂ) (hG : ∀ a b, G a b = -G b a) (hs : ∀ a b, star (G a b) = G a b) :
    ((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b))ᴴ = -((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b)) := by
  have q : star (1 / 4 : ℂ) = 1 / 4 := by simp
  rw [Matrix.conjTranspose_smul, q, ← smul_neg]
  congr 1
  simp only [Matrix.conjTranspose_sum]
  refine Finset.sum_comm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, h a, h b, neg_mul_neg, hs, hG b a, neg_smul]

private theorem wf_comm_zero_sum {c : Fin 3 → SpinMat} {c₀ : SpinMat} (h : ∀ i, c₀ * c i = -(c i * c₀))
    (G : Fin 3 → Fin 3 → ℂ) :
    ((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b)) * c₀ = c₀ * ((1 / 4 : ℂ) • ∑ a, ∑ b, G a b • (c a * c b)) := by
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : c a * c b * c₀ = c₀ * (c a * c b) := by
    rw [← mul_assoc c₀ (c a) (c b), h a, neg_mul, mul_assoc (c a) c₀ (c b), h b, mul_neg, neg_neg, mul_assoc]
  rw [smul_mul_assoc, mul_smul_comm, e]

/-- The spin connection that belongs to the coefficients of a metric connection respects the frame. -/
theorem spinConn_isSpinFrame {Ω : Set E3} {c : Fin 3 → SpinMat} {c₀ : SpinMat} {e : Fin 3 → E3 → E3}
    {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} (hΩ : IsOpen Ω) (hc : IsClifford c c₀) (hΓ : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x)
    (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x) :
    IsSpinFrame Ω c c₀ e Γ (spinConn c Γ) := by
  have hG : ∀ i, ∀ x ∈ Ω, ∀ a b, ((Γ i a b x : ℝ) : ℂ) = -((Γ i b a x : ℝ) : ℂ) := by
    intro i x hx a b
    rw [← Complex.ofReal_neg]
    exact congrArg Complex.ofReal (hΓ i a b x hx)
  have hs : ∀ i x a b, star ((Γ i a b x : ℝ) : ℂ) = ((Γ i a b x : ℝ) : ℂ) := by
    intro i x a b
    rw [Complex.star_def, Complex.conj_ofReal]
  refine
    { isOpen := hΩ
      clifford := hc
      metric := hΓ
      skew := ?_
      commutes := ?_
      commutes₀ := ?_
      frame := hfr
      torsion_free := htor }
  · intro i x hx
    unfold spinConn
    exact wf_skew_sum hc.skew (fun a b => ((Γ i a b x : ℝ) : ℂ)) (hG i x hx) (hs i x)
  · intro i j x hx
    unfold spinConn
    exact wf_comm_sum hc.anti (fun a b => ((Γ i a b x : ℝ) : ℂ)) (hG i x hx) j
  · intro i x _
    unfold spinConn
    exact wf_comm_zero_sum hc.anti₀ (fun a b => ((Γ i a b x : ℝ) : ℂ))

private theorem wf_contDiffOn_spinConn {Ω : Set E3} (c : Fin 3 → SpinMat) {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ}
    (hΓ₁ : ∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) (i : Fin 3) (a b : Fin 4) :
    ContDiffOn ℝ 1 (fun y => spinConn c Γ i y a b) Ω := by
  have heq : (fun y => spinConn c Γ i y a b) =
      fun y => (1 / 4 : ℂ) * ∑ p, ∑ q, ((Γ i p q y : ℝ) : ℂ) * (c p * c q) a b := by
    funext y
    simp only [spinConn, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have h1 : ∀ p q, ContDiffOn ℝ 1 (fun y => ((Γ i p q y : ℝ) : ℂ)) Ω := fun p q =>
    (ContinuousLinearMap.contDiff Complex.ofRealCLM).comp_contDiffOn (hΓ₁ i p q)
  have h2 : ∀ p q, ContDiffOn ℝ 1 (fun y => ((Γ i p q y : ℝ) : ℂ) * (c p * c q) a b) Ω := fun p q =>
    (h1 p q).mul contDiffOn_const
  have h3 : ContDiffOn ℝ 1 (fun y => ∑ p, ∑ q, ((Γ i p q y : ℝ) : ℂ) * (c p * c q) a b) Ω :=
    ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => h2 p q
  rw [heq]
  exact contDiffOn_const.mul h3

/-- Lemma 2, the identity. For an orthonormal frame with its Levi-Civita connection, the spin connection that belongs to it and the scalar curvature `R` of the metric; `K` symmetric, `F` a vector field:
the vector field `Uᵢ = Re ⟨ψ, ∇̂ᵢ ψ + cᵢ 𝒟̂ ψ⟩` has the divergence `|∇̂ψ|² - |𝒟̂ψ|² + ⟨ψ, V ψ⟩`. -/
theorem prove_lemma_witten_frame {Ω : Set E3} {c : Fin 3 → SpinMat} {c₀ : SpinMat} {e : Fin 3 → E3 → E3}
    {Γ : Fin 3 → Fin 3 → Fin 3 → E3 → ℝ} (hΩ : IsOpen Ω) (hc : IsClifford c c₀) (hΓ : ∀ i j k, ∀ x ∈ Ω, Γ i j k x = -Γ i k j x)
    (hfr : ∀ x ∈ Ω, LinearIndependent ℝ fun i => e i x)
    (htor : ∀ i j, ∀ x ∈ Ω, fderiv ℝ (e j) x (e i x) - fderiv ℝ (e i) x (e j x) = ∑ k, (Γ i j k x - Γ j i k x) • e k x)
    (he : ∀ i, ContDiffOn ℝ 2 (e i) Ω) (hΓ₁ : ∀ i j k, ContDiffOn ℝ 1 (Γ i j k) Ω) {K : Fin 3 → Fin 3 → E3 → ℝ} (hK : ∀ i j, ContDiffOn ℝ 1 (K i j) Ω)
    (hsymm : ∀ i j, ∀ x ∈ Ω, K i j x = K j i x) {F : Fin 3 → E3 → ℝ} (hF : ∀ i, ContDiffOn ℝ 1 (F i) Ω) {ψ : E3 → Spinor} (hψ : ContDiffOn ℝ 2 ψ Ω) {x : E3} (hx : x ∈ Ω) :
    frameDiv e Γ (fun i y => reInner (ψ y) (hatDeriv c c₀ e (spinConn c Γ) K F i ψ y + c i *ᵥ hatDirac c c₀ e (spinConn c Γ) K F ψ y)) x =
      ∑ i, reInner (hatDeriv c c₀ e (spinConn c Γ) K F i ψ x) (hatDeriv c c₀ e (spinConn c Γ) K F i ψ x) -
          reInner (hatDirac c c₀ e (spinConn c Γ) K F ψ x) (hatDirac c c₀ e (spinConn c Γ) K F ψ x) +
        reInner (ψ x) (wittenV c c₀ e Γ K F (frameScalar e Γ) x *ᵥ ψ x) := by
  have hframe : IsSpinFrame Ω c c₀ e Γ (spinConn c Γ) := spinConn_isSpinFrame hΩ hc hΓ hfr htor
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by
    first
      | exact one_le_two
      | norm_num
  exact prove_lemma_witten hframe (schrodingerLichnerowiczFormula Ω c c₀ e Γ hframe he hΓ₁) (fun i => (he i).of_le h12)
    (fun i a b => wf_contDiffOn_spinConn c hΓ₁ i a b) hK hsymm hF hψ hx

end MagneticThreshold

end
