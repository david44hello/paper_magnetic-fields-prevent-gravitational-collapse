/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further

/-! # The algebra of Theorem 11 -/

@[expose] public section

open MeasureTheory Filter Topology Set Manifold
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M]

private lemma metric_self_nonneg {g : BilinField M} (hg : IsMetric g) (x : M)
    (u : TangentSpace (𝓡 3) x) : 0 ≤ g x u u := by
  by_cases hu : u = 0
  · subst hu; simp
  · exact ((hg x).2 u hu).le

private lemma metric_cauchy_schwarz {g : BilinField M} (hg : IsMetric g) (x : M)
    (u w : TangentSpace (𝓡 3) x) :
    g x u w ^ 2 ≤ g x u u * g x w w := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hww : 0 < g x w w := (hg x).2 w hw
    have hnn : 0 ≤ g x (g x w w • u - g x u w • w) (g x w w • u - g x u w • w) :=
      metric_self_nonneg hg x _
    have hsym : g x w u = g x u w := (hg x).1 w u
    simp only [map_sub, map_smul, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, hsym] at hnn
    have hprod : 0 ≤ g x w w * (g x u u * g x w w - g x u w ^ 2) :=
      hnn.trans_eq (by ring)
    have hdiff : 0 ≤ g x u u * g x w w - g x u w ^ 2 :=
      nonneg_of_mul_nonneg_right hprod hww
    linarith

private lemma metric_abs_le {g : BilinField M} (hg : IsMetric g) (x : M)
    (u w : TangentSpace (𝓡 3) x) :
    |g x u w| ≤ √(g x u u) * √(g x w w) := by
  have hcs := metric_cauchy_schwarz hg x u w
  have hu := metric_self_nonneg hg x u
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hu]
  exact Real.sqrt_le_sqrt hcs

private lemma metric_sqrt_add_le {g : BilinField M} (hg : IsMetric g) (x : M)
    (u w : TangentSpace (𝓡 3) x) :
    √(g x (u + w) (u + w)) ≤ √(g x u u) + √(g x w w) := by
  have hu := metric_self_nonneg hg x u
  have hw := metric_self_nonneg hg x w
  have hle : g x u w ≤ √(g x u u) * √(g x w w) :=
    (le_abs_self _).trans (metric_abs_le hg x u w)
  have hsym : g x w u = g x u w := (hg x).1 w u
  have hexp : g x (u + w) (u + w) = g x u u + 2 * g x u w + g x w w := by
    simp only [map_add, ContinuousLinearMap.add_apply, hsym]
    ring
  have hsq : g x (u + w) (u + w) ≤ (√(g x u u) + √(g x w w)) ^ 2 := by
    rw [hexp, add_sq, Real.sq_sqrt hu, Real.sq_sqrt hw, mul_assoc]
    linarith
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma coNorm_metric_bounds {g : BilinField M} (hg : IsMetric g) (x : M)
    (a : TangentSpace (𝓡 3) x) :
    0 ≤ coNorm g x (g x a) ∧ coNorm g x (g x a) ≤ √(g x a a) := by
  unfold coNorm
  have h0 : (0 : ℝ) ∈ {r | ∃ w, g x w w ≤ 1 ∧ r = g x a w} := ⟨0, by simp, by simp⟩
  have hub : ∀ r ∈ {r | ∃ w, g x w w ≤ 1 ∧ r = g x a w}, r ≤ √(g x a a) := by
    rintro r ⟨w, hw, rfl⟩
    calc g x a w ≤ |g x a w| := le_abs_self _
      _ ≤ √(g x a a) * √(g x w w) := metric_abs_le hg x a w
      _ ≤ √(g x a a) * √1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hw) (Real.sqrt_nonneg _)
      _ = √(g x a a) := by simp
  exact ⟨le_csSup ⟨√(g x a a), hub⟩ h0, csSup_le ⟨0, h0⟩ hub⟩

private lemma fluid_part_le {e p r V γ : ℝ} (hV0 : 0 ≤ V) (hV1 : V < 1) (he : 0 ≤ e)
    (h2 : r ^ 2 + p ^ 2 ≤ e ^ 2) (hγ_mul : γ ^ 2 * (1 - V) = 1) :
    √(((e + p) * γ ^ 2) ^ 2 * V + (γ * r) ^ 2) ≤ (e + p) * γ ^ 2 - p := by
  have h1V_pos : 0 < 1 - V := by linarith
  have hpe : |p| ≤ e := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq he]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
  have h_epV : 0 ≤ e + p * V := by
    have hp_neg : -e ≤ p := (abs_le.mp hpe).1
    have h1 : 0 ≤ (p + e) * V + (1 - V) * e :=
      add_nonneg (mul_nonneg (by linarith) hV0) (mul_nonneg h1V_pos.le he)
    exact h1.trans_eq (by ring)
  have hεf_nn : 0 ≤ (e + p) * γ ^ 2 - p := by
    have hεf_eq : (e + p) * γ ^ 2 - p = γ ^ 2 * (e + p * V) := by
      calc (e + p) * γ ^ 2 - p
          = (e + p) * γ ^ 2 - p * (γ ^ 2 * (1 - V)) := by rw [hγ_mul, mul_one]
        _ = γ ^ 2 * (e + p * V) := by ring
    rw [hεf_eq]
    exact mul_nonneg (sq_nonneg γ) h_epV
  have hfluid_id : ((e + p) * γ ^ 2 - p) ^ 2 - ((e + p) * γ ^ 2) ^ 2 * V =
      γ ^ 2 * (e ^ 2 - p ^ 2) + p ^ 2 := by
    calc ((e + p) * γ ^ 2 - p) ^ 2 - ((e + p) * γ ^ 2) ^ 2 * V
        = (e + p) ^ 2 * γ ^ 2 * (γ ^ 2 * (1 - V)) - 2 * p * (e + p) * γ ^ 2 + p ^ 2 := by ring
      _ = (e + p) ^ 2 * γ ^ 2 * 1 - 2 * p * (e + p) * γ ^ 2 + p ^ 2 := by rw [hγ_mul]
      _ = γ ^ 2 * (e ^ 2 - p ^ 2) + p ^ 2 := by ring
  have hfluid_ineq : ((e + p) * γ ^ 2) ^ 2 * V + (γ * r) ^ 2 ≤ ((e + p) * γ ^ 2 - p) ^ 2 := by
    have h1 : γ ^ 2 * r ^ 2 ≤ γ ^ 2 * (e ^ 2 - p ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg γ)
    have h3 : (γ * r) ^ 2 = γ ^ 2 * r ^ 2 := by ring
    linarith [sq_nonneg p]
  rw [← Real.sqrt_sq hεf_nn]
  exact Real.sqrt_le_sqrt hfluid_ineq

private lemma field_part_le {b S h : ℝ} (hb_nn : 0 ≤ b) (hS_nn : 0 ≤ S)
    (hh : |h| ≤ 1 - √S / √b) :
    (4 * Real.pi)⁻¹ * √(b * S) ≤ (S + (1 - h ^ 2) * b) / (8 * Real.pi) := by
  have hfield_core : 2 * √(b * S) ≤ S + (1 - h ^ 2) * b := by
    by_cases hb0 : b = 0
    · rw [hb0, zero_mul, Real.sqrt_zero, mul_zero, mul_zero, add_zero]
      exact hS_nn
    · have hb_pos : 0 < b := lt_of_le_of_ne hb_nn (Ne.symm hb0)
      let q : ℝ := √S / √b
      have hq_def : q = √S / √b := rfl
      have hsqrtb_ne : √b ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
      have hq_mul_b : q * b = √(b * S) := by
        calc q * b = (√S / √b) * (√b * √b) := by rw [hq_def, Real.mul_self_sqrt hb_nn]
          _ = (√S / √b) * √b * √b := (mul_assoc _ _ _).symm
          _ = √S * √b := by rw [div_mul_cancel₀ _ hsqrtb_ne]
          _ = √b * √S := mul_comm _ _
          _ = √(b * S) := (Real.sqrt_mul hb_nn S).symm
      have hq_sq_b : q ^ 2 * b = S := by
        calc q ^ 2 * b = √S ^ 2 / √b ^ 2 * b := by rw [hq_def, div_pow]
          _ = S / b * b := by rw [Real.sq_sqrt hS_nn, Real.sq_sqrt hb_nn]
          _ = S := div_mul_cancel₀ S hb_pos.ne'
      have hq_le : |h| ≤ 1 - q := hh
      have h1q_nn : 0 ≤ 1 - q := (abs_nonneg h).trans hq_le
      have hh_sq : h ^ 2 ≤ (1 - q) ^ 2 := by
        have h1 : 0 ≤ (1 - q - |h|) * (1 - q + |h|) :=
          mul_nonneg (sub_nonneg.mpr hq_le) (add_nonneg h1q_nn (abs_nonneg h))
        have h2 : (1 - q) ^ 2 - |h| ^ 2 = (1 - q - |h|) * (1 - q + |h|) := by ring
        linarith [sq_abs h]
      have h2q : 2 * q ≤ q ^ 2 + (1 - h ^ 2) := by
        have h3 : (1 - q) ^ 2 = 1 - 2 * q + q ^ 2 := by ring
        linarith
      have h2qb : 2 * (q * b) ≤ q ^ 2 * b + (1 - h ^ 2) * b := by
        calc 2 * (q * b) = (2 * q) * b := by ring
          _ ≤ (q ^ 2 + (1 - h ^ 2)) * b := mul_le_mul_of_nonneg_right h2q hb_nn
          _ = q ^ 2 * b + (1 - h ^ 2) * b := by ring
      rwa [hq_mul_b, hq_sq_b] at h2qb
  have h8pi : 0 < 8 * Real.pi := by linarith [Real.pi_pos]
  have h4pi_ne : 4 * Real.pi ≠ 0 := (show 0 < 4 * Real.pi by linarith [Real.pi_pos]).ne'
  have h4pi : (4 * Real.pi)⁻¹ * √(b * S) = 2 * √(b * S) / (8 * Real.pi) := by
    rw [eq_div_iff h8pi.ne']
    calc (4 * Real.pi)⁻¹ * √(b * S) * (8 * Real.pi)
        = (4 * Real.pi)⁻¹ * (4 * Real.pi) * (2 * √(b * S)) := by ring
      _ = 1 * (2 * √(b * S)) := by rw [inv_mul_cancel₀ h4pi_ne]
      _ = 2 * √(b * S) := one_mul _
  rw [h4pi]
  exact div_le_div_of_nonneg_right hfield_core h8pi.le

private lemma sqrt_triangle_le {c a b D : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ √a + √b) (ha : 0 ≤ a) :
    √(c ^ 2 + D ^ 2) ≤ √(a + D ^ 2) + √b := by
  have hc_sq : c ^ 2 ≤ (√a + √b) ^ 2 := by
    have hdiff : 0 ≤ (√a + √b - c) * (√a + √b + c) :=
      mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (hc0.trans hc) hc0)
    have hid : (√a + √b) ^ 2 - c ^ 2 = (√a + √b - c) * (√a + √b + c) := by ring
    linarith
  have htri : (√a + √b) ^ 2 + D ^ 2 ≤ (√(a + D ^ 2) + √b) ^ 2 := by
    have ha_sq : √a ^ 2 = a := Real.sq_sqrt ha
    have haD_sq : √(a + D ^ 2) ^ 2 = a + D ^ 2 := Real.sq_sqrt (add_nonneg ha (sq_nonneg D))
    have hle : √a ≤ √(a + D ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg D))
    have hmul : √a * √b ≤ √(a + D ^ 2) * √b :=
      mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg b)
    calc (√a + √b) ^ 2 + D ^ 2
        = √a ^ 2 + 2 * (√a * √b) + √b ^ 2 + D ^ 2 := by ring
      _ = (a + D ^ 2) + 2 * (√a * √b) + √b ^ 2 := by rw [ha_sq]; ring
      _ ≤ (a + D ^ 2) + 2 * (√(a + D ^ 2) * √b) + √b ^ 2 := by linarith
      _ = √(a + D ^ 2) ^ 2 + 2 * (√(a + D ^ 2) * √b) + √b ^ 2 := by rw [haD_sq]
      _ = (√(a + D ^ 2) + √b) ^ 2 := by ring
  calc √(c ^ 2 + D ^ 2)
      ≤ √((√a + √b) ^ 2 + D ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ ≤ √((√(a + D ^ 2) + √b) ^ 2) := Real.sqrt_le_sqrt htri
    _ = √(a + D ^ 2) + √b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- The energy that remains after the part of the field `h B` is taken away dominates the momentum and the rest mass. -/
theorem fluid_dominant {g : BilinField M} (hg : IsMetric g) {v B : ∀ x : M, TangentSpace (𝓡 3) x} {en p ρ₀ : M → ℝ} {h : M → ℝ} (x : M)
    (hv : g x (v x) (v x) < 1) (hi₁ : 0 ≤ en x) (hi₂ : ρ₀ x ^ 2 + p x ^ 2 ≤ en x ^ 2) (hh : |h x| ≤ 1 - perpSpeed g v B x) :
    √(coNorm g x (fluidMomentum g v B en p x) ^ 2 + restDensity g v ρ₀ x ^ 2) ≤
      fluidEnergy g v B en p x - g x (h x • B x) (h x • B x) / (8 * Real.pi) := by
  let V : ℝ := g x (v x) (v x)
  let b : ℝ := g x (B x) (B x)
  let s : ℝ := g x (v x) (B x)
  let S : ℝ := electricSq g v B x
  let γ : ℝ := lorentz g v x
  let jf : TangentSpace (𝓡 3) x := ((en x + p x) * γ ^ 2) • v x
  let jm : TangentSpace (𝓡 3) x := (4 * Real.pi)⁻¹ • (b • v x - s • B x)
  have hV_nn : 0 ≤ V := metric_self_nonneg hg x (v x)
  have hb_nn : 0 ≤ b := metric_self_nonneg hg x (B x)
  have hv' : V < 1 := hv
  have h1V_pos : 0 < 1 - V := by linarith
  have hS_nn : 0 ≤ S := by
    have hS_def : S = V * b - s ^ 2 := rfl
    have hcs : s ^ 2 ≤ V * b := metric_cauchy_schwarz hg x (v x) (B x)
    linarith
  have hγ_mul : γ ^ 2 * (1 - V) = 1 := by
    have hγ_sq : γ ^ 2 = (1 - V)⁻¹ := by
      change (√(1 - V))⁻¹ ^ 2 = (1 - V)⁻¹
      rw [inv_pow, Real.sq_sqrt h1V_pos.le]
    rw [hγ_sq, inv_mul_cancel₀ h1V_pos.ne']
  have hjf_sq : g x jf jf = ((en x + p x) * γ ^ 2) ^ 2 * V := by
    have hV : g x (v x) (v x) = V := rfl
    simp only [jf, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hV]
    ring
  have hA_le : √(g x jf jf + restDensity g v ρ₀ x ^ 2) ≤ (en x + p x) * γ ^ 2 - p x := by
    rw [hjf_sq]
    change √(((en x + p x) * γ ^ 2) ^ 2 * V + (γ * ρ₀ x) ^ 2) ≤ (en x + p x) * γ ^ 2 - p x
    exact fluid_part_le hV_nn hv' hi₁ hi₂ hγ_mul
  have hjm_sq : g x jm jm = (4 * Real.pi)⁻¹ ^ 2 * (b * S) := by
    have hV : g x (v x) (v x) = V := rfl
    have hb : g x (B x) (B x) = b := rfl
    have hs : g x (v x) (B x) = s := rfl
    have hsym : g x (B x) (v x) = s := (hg x).1 (B x) (v x)
    have hS_def : S = V * b - s ^ 2 := rfl
    rw [hS_def]
    simp only [jm, map_smul, map_sub, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sub_apply, smul_eq_mul, hV, hb, hs, hsym]
    ring
  have hNm_le : √(g x jm jm) ≤ (S + (1 - h x ^ 2) * b) / (8 * Real.pi) := by
    have h4pi_nn : 0 ≤ (4 * Real.pi)⁻¹ := inv_nonneg.mpr (by linarith [Real.pi_pos])
    rw [hjm_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h4pi_nn]
    exact field_part_le hb_nn hS_nn (show |h x| ≤ 1 - √S / √b from hh)
  have henergy_eq :
      fluidEnergy g v B en p x - g x (h x • B x) (h x • B x) / (8 * Real.pi) =
        ((en x + p x) * γ ^ 2 - p x) + (S + (1 - h x ^ 2) * b) / (8 * Real.pi) := by
    have hhB_sq : g x (h x • B x) (h x • B x) = h x ^ 2 * b := by
      have hb : g x (B x) (B x) = b := rfl
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, hb]
      ring
    rw [hhB_sq]
    change (en x + p x) * γ ^ 2 - p x + (S + b) / (8 * Real.pi) - h x ^ 2 * b / (8 * Real.pi) =
      ((en x + p x) * γ ^ 2 - p x) + (S + (1 - h x ^ 2) * b) / (8 * Real.pi)
    ring
  have hmom_eq : fluidMomentum g v B en p x = g x (jf + jm) := by
    change ((en x + p x) * γ ^ 2) • g x (v x) + (4 * Real.pi)⁻¹ • (b • g x (v x) - s • g x (B x)) =
      g x (((en x + p x) * γ ^ 2) • v x + (4 * Real.pi)⁻¹ • (b • v x - s • B x))
    simp only [map_add, map_sub, map_smul]
  have hco := coNorm_metric_bounds hg x (jf + jm)
  have hco_nn : 0 ≤ coNorm g x (fluidMomentum g v B en p x) := by
    rw [hmom_eq]
    exact hco.1
  have hco_le : coNorm g x (fluidMomentum g v B en p x) ≤ √(g x jf jf) + √(g x jm jm) := by
    rw [hmom_eq]
    exact hco.2.trans (metric_sqrt_add_le hg x jf jm)
  calc √(coNorm g x (fluidMomentum g v B en p x) ^ 2 + restDensity g v ρ₀ x ^ 2)
      ≤ √(g x jf jf + restDensity g v ρ₀ x ^ 2) + √(g x jm jm) :=
        sqrt_triangle_le hco_nn hco_le (metric_self_nonneg hg x jf)
    _ ≤ ((en x + p x) * γ ^ 2 - p x) + (S + (1 - h x ^ 2) * b) / (8 * Real.pi) :=
        add_le_add hA_le hNm_le
    _ = fluidEnergy g v B en p x - g x (h x • B x) (h x • B x) / (8 * Real.pi) :=
        henergy_eq.symm

theorem prove_electric_field_formulas (v B : Fin 3 → ℝ) :
    (-(crossProduct v B)) ⬝ᵥ (-(crossProduct v B)) = (v ⬝ᵥ v) * (B ⬝ᵥ B) - (v ⬝ᵥ B) ^ 2 ∧
      crossProduct (-(crossProduct v B)) B = (B ⬝ᵥ B) • v - (v ⬝ᵥ B) • B := by
  constructor
  · simp [dotProduct, Fin.sum_univ_three, crossProduct, Matrix.cons_val]
    ring
  · ext i
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_three, crossProduct, Matrix.cons_val] <;>
      ring

theorem prove_ideal_gas_condition {Γ ρ₀ p : ℝ} (hΓ₁ : 1 < Γ) (hΓ₂ : Γ ≤ 2) (hρ : 0 ≤ ρ₀) (hp : 0 ≤ p) :
    0 ≤ ρ₀ + p / (Γ - 1) ∧ ρ₀ ^ 2 + p ^ 2 ≤ (ρ₀ + p / (Γ - 1)) ^ 2 := by
  have hd : 0 < Γ - 1 := by linarith
  have hq_nn : 0 ≤ p / (Γ - 1) := div_nonneg hp hd.le
  have hq_mul : p / (Γ - 1) * (Γ - 1) = p := div_mul_cancel₀ p hd.ne'
  have hp_le : p ≤ p / (Γ - 1) := by
    have h1 : 0 ≤ p / (Γ - 1) * (2 - Γ) := mul_nonneg hq_nn (by linarith)
    nlinarith
  refine ⟨by linarith, ?_⟩
  have h1 : 0 ≤ ρ₀ * (p / (Γ - 1)) := mul_nonneg hρ hq_nn
  have h2 : 0 ≤ (p / (Γ - 1) - p) * (p / (Γ - 1) + p) :=
    mul_nonneg (sub_nonneg.mpr hp_le) (add_nonneg hq_nn hp)
  nlinarith

end MagneticThreshold

end
