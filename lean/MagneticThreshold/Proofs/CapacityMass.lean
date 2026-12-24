/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.Energy

/-! # Capacity and the mass in a set -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma IsTest.hasDirichletGrad {ψ : E3 → ℝ} (hψ : IsTest ψ) :
    HasDirichletGrad ψ (gradient ψ) := by
  refine ⟨fun _ => ψ, fun _ => hψ, ?_, ?_⟩
  · have h0 : (fun x => ψ x - ψ x) = 0 := funext fun x => sub_self _
    simp only [h0, eLpNorm_zero]
    exact tendsto_const_nhds
  · have h0 : (fun x => gradient ψ x - gradient ψ x) = 0 := funext fun x => sub_self _
    simp only [h0, eLpNorm_zero]
    exact tendsto_const_nhds

private lemma norm_gradient_eq (ψ : E3 → ℝ) (x : E3) :
    ‖gradient ψ x‖ = ‖fderiv ℝ ψ x‖ := by
  unfold gradient
  exact LinearIsometryEquiv.norm_map _ _

private lemma IsTest.continuous_gradient {ψ : E3 → ℝ} (hψ : IsTest ψ) :
    Continuous (gradient ψ) := by
  have hfd : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by (try norm_cast) <;> simp)
  exact (InnerProductSpace.toDual ℝ E3).symm.continuous.comp hfd

private lemma exists_test_ge_one {A : Set E3} (hA : IsCompact A) :
    ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ A, 1 ≤ φ x) := by
  obtain ⟨R₀, hR₀⟩ := hA.isBounded.subset_closedBall (0 : E3)
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hA_sub : A ⊆ Metric.closedBall (0 : E3) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let f : ContDiffBump (0 : E3) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := lt_add_one R }
  refine ⟨f, ⟨f.contDiff, f.hasCompactSupport⟩, fun _ => f.nonneg, fun x hx => ?_⟩
  exact (f.one_of_mem_closedBall (hA_sub hx)).ge

theorem mass_le_test {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {φ : E3 → ℝ} (hφ : IsTest φ) (h₀ : ∀ x, 0 ≤ φ x)
    {A : Set E3} (hA : MeasurableSet A) (h₁ : ∀ x ∈ A, 1 ≤ φ x) :
    ∫ x in A, ρ x ≤ √(1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * |gravEnergy G ρ| / G) := by
  let g : E3 → E3 := gravField G ρ
  let V : E3 → E3 := gradient φ
  let m : ℝ := ∫ x in A, ρ x
  let M : ℝ := ∫ x, ρ x * φ x
  let D : ℝ := ∫ x, ‖fderiv ℝ φ x‖ ^ 2
  let I_g : ℝ := ∫ x, ‖g x‖ ^ 2
  let B : ℝ := ∫ x, ⟪g x, V x⟫
  let W : ℝ := |gravEnergy G ρ|
  have hm0 : 0 ≤ m := integral_nonneg fun x => hρ.nonneg x
  have hD0 : 0 ≤ D := integral_nonneg fun x => sq_nonneg _
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG0 : G ≠ 0 := hG.ne'
  have hpair := grav_pairing G hρ.integrable hρ.memLp hφ.hasDirichletGrad
    hφ.1.continuous.aestronglyMeasurable hφ.continuous_gradient.aestronglyMeasurable
  have hint : Integrable (fun x => ρ x * φ x) := hpair.1
  have hpair_eq : B = 4 * Real.pi * G * M := hpair.2
  have hmM : m ≤ M := by
    calc m = ∫ x in A, ρ x := rfl
      _ ≤ ∫ x in A, ρ x * φ x :=
        setIntegral_mono_on hρ.integrable.integrableOn hint.integrableOn hA fun x hx =>
          le_mul_of_one_le_right (hρ.nonneg x) (h₁ x hx)
      _ ≤ M :=
        setIntegral_le_integral hint (ae_of_all _ fun x => mul_nonneg (hρ.nonneg x) (h₀ x))
  have hg_memLp : MemLp g 2 volume := gravField_memLp G hρ.integrable hρ.memLp
  have hV_memLp : MemLp V 2 volume :=
    (hφ.hasDirichletGrad.memLp hφ.1.continuous.aestronglyMeasurable
      hφ.continuous_gradient.aestronglyMeasurable).2
  have hg_sq : Integrable (fun x => ‖g x‖ ^ 2) := hg_memLp.norm.integrable_sq
  have hV_sq : Integrable (fun x => ‖V x‖ ^ 2) := hV_memLp.norm.integrable_sq
  have hinner_int : Integrable (fun x => ⟪g x, V x⟫) :=
    (hφ.hasDirichletGrad.integral_eq hφ.1.continuous.aestronglyMeasurable
      hφ.continuous_gradient.aestronglyMeasurable hg_memLp
      (hρ.memLp.const_mul (-(4 * Real.pi * G))) (gravField_weakDiv G hρ.integrable)).1
  have hVD : ∫ x, ‖V x‖ ^ 2 = D := by
    congr 1
    ext x
    rw [norm_gradient_eq]
  have hquad_pt : ∀ t : ℝ, ∀ x : E3,
      0 ≤ ‖g x‖ ^ 2 - 2 * t * ⟪g x, V x⟫ + t ^ 2 * ‖V x‖ ^ 2 := by
    intro t x
    have hnn : 0 ≤ ‖g x - t • V x‖ ^ 2 := sq_nonneg _
    have hexp : ‖g x - t • V x‖ ^ 2 = ‖g x‖ ^ 2 - 2 * t * ⟪g x, V x⟫ + t ^ 2 * ‖V x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq (g x - t • V x)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      simp only [real_inner_self_eq_norm_sq]
      have hcomm : ⟪V x, g x⟫ = ⟪g x, V x⟫ := real_inner_comm _ _
      rw [hcomm]
      ring
    linarith
  have hquad : ∀ t : ℝ, 0 ≤ I_g - 2 * t * B + t ^ 2 * D := by
    intro t
    have h1 : 0 ≤ ∫ x, (‖g x‖ ^ 2 - 2 * t * ⟪g x, V x⟫ + t ^ 2 * ‖V x‖ ^ 2) :=
      integral_nonneg (hquad_pt t)
    have hint_sub : Integrable (fun x => ‖g x‖ ^ 2 - 2 * t * ⟪g x, V x⟫) :=
      hg_sq.sub (hinner_int.const_mul (2 * t))
    have hint_rhs : Integrable (fun x => t ^ 2 * ‖V x‖ ^ 2) :=
      hV_sq.const_mul (t ^ 2)
    rw [integral_add hint_sub hint_rhs, integral_sub hg_sq (hinner_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul, hVD] at h1
    exact h1
  have hcs : B ^ 2 ≤ I_g * D := by
    by_cases hD : D = 0
    · have hB0 : B = 0 := by
        by_contra hB
        have h1 := hquad ((I_g + 1) / (2 * B))
        rw [hD, mul_zero, add_zero] at h1
        have h2 : 2 * ((I_g + 1) / (2 * B)) * B = I_g + 1 := by
          field_simp <;> ring
        linarith
      rw [hB0, hD]
      simp
    · have hD_pos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hD)
      have h1 := hquad (B / D)
      have h2 : I_g - 2 * (B / D) * B + (B / D) ^ 2 * D = I_g - B ^ 2 / D := by
        field_simp <;> ring
      rw [h2] at h1
      have h3 : B ^ 2 / D ≤ I_g := by linarith
      exact (div_le_iff₀ hD_pos).mp h3
  have hIg_eq : I_g = 8 * Real.pi * G * W := by
    have hW := abs_gravEnergy hG ρ
    change W = 1 / (8 * Real.pi * G) * I_g at hW
    rw [hW]
    field_simp <;> ring
  have hM_sq : M ^ 2 ≤ 1 / (2 * Real.pi) * D * W / G := by
    rw [hpair_eq, hIg_eq] at hcs
    have hpos : 0 < (4 * Real.pi * G) ^ 2 := by positivity
    have h1 : (4 * Real.pi * G) ^ 2 * M ^ 2 ≤ (4 * Real.pi * G) ^ 2 * (1 / (2 * Real.pi) * D * W / G) := by
      have hl : (4 * Real.pi * G * M) ^ 2 = (4 * Real.pi * G) ^ 2 * M ^ 2 := by ring
      have hr : 8 * Real.pi * G * W * D = (4 * Real.pi * G) ^ 2 * (1 / (2 * Real.pi) * D * W / G) := by
        field_simp <;> ring
      linarith
    exact le_of_mul_le_mul_left h1 hpos
  have hm_sq : m ^ 2 ≤ 1 / (2 * Real.pi) * D * W / G := by
    have hm2 : m ^ 2 ≤ M ^ 2 := by nlinarith
    linarith
  exact Real.le_sqrt_of_sq_le hm_sq

theorem mass_le_capacity {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ : IsDensity ρ) {A : Set E3} (hA : IsCompact A) :
    ∫ x in A, ρ x ≤ √(2 * newtonCapacity A * |gravEnergy G ρ| / G) := by
  let S : Set ℝ :=
    {c : ℝ | ∃ φ : E3 → ℝ, IsTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x ∈ A, 1 ≤ φ x) ∧ c = ∫ x, ‖fderiv ℝ φ x‖ ^ 2}
  have hcap : newtonCapacity A = 1 / (4 * Real.pi) * sInf S := rfl
  have hS_ne : S.Nonempty := by
    obtain ⟨φ, hφ, h₀, h₁⟩ := exists_test_ge_one hA
    exact ⟨∫ x, ‖fderiv ℝ φ x‖ ^ 2, φ, hφ, h₀, h₁, rfl⟩
  let m : ℝ := ∫ x in A, ρ x
  let W : ℝ := |gravEnergy G ρ|
  have hm0 : 0 ≤ m := integral_nonneg fun x => hρ.nonneg x
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hG0 : G ≠ 0 := hG.ne'
  have htest : ∀ c ∈ S, m ^ 2 ≤ 1 / (2 * Real.pi) * c * W / G := by
    rintro c ⟨φ, hφ, h₀, h₁, rfl⟩
    have hle := mass_le_test hG hρ hφ h₀ hA.measurableSet h₁
    have hnn : 0 ≤ 1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * W / G := by
      have hD : 0 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
      have hW : 0 ≤ W := abs_nonneg _
      positivity
    calc m ^ 2
        ≤ (√(1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * W / G)) ^ 2 := by
          nlinarith [hm0, hle, Real.sqrt_nonneg (1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * W / G)]
      _ = 1 / (2 * Real.pi) * (∫ x, ‖fderiv ℝ φ x‖ ^ 2) * W / G := Real.sq_sqrt hnn
  have hm_sq : m ^ 2 ≤ 2 * newtonCapacity A * W / G := by
    by_cases hW : W = 0
    · obtain ⟨c, hc⟩ := hS_ne
      have h1 := htest c hc
      simp only [hW, mul_zero, zero_div] at h1 ⊢
      exact h1
    · have hW_pos : 0 < W := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hW)
      have h2piG : 0 < 2 * Real.pi * G := by positivity
      have hinf : m ^ 2 * (2 * Real.pi * G) / W ≤ sInf S := by
        apply le_csInf hS_ne
        intro c hc
        have h1 := htest c hc
        have heq : 1 / (2 * Real.pi) * c * W / G = c * W / (2 * Real.pi * G) := by
          field_simp <;> ring
        rw [heq] at h1
        have h2 : m ^ 2 * (2 * Real.pi * G) ≤ c * W := (le_div_iff₀ h2piG).mp h1
        exact (div_le_iff₀ hW_pos).mpr h2
      have h3 : m ^ 2 * (2 * Real.pi * G) ≤ sInf S * W := (div_le_iff₀ hW_pos).mp hinf
      have h4 : m ^ 2 ≤ sInf S * W / (2 * Real.pi * G) := (le_div_iff₀ h2piG).mpr h3
      have heq : sInf S * W / (2 * Real.pi * G) = 2 * newtonCapacity A * W / G := by
        rw [hcap]
        field_simp <;> ring
      exact h4.trans_eq heq
  exact Real.le_sqrt_of_sq_le hm_sq

end MagneticThreshold

end
