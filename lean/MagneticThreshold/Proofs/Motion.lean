/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.NoGather
public import MagneticThreshold.Proofs.Static
public import MagneticThreshold.Proofs.Outer
public import MagneticThreshold.Proofs.Frozen

/-! # Theorems 3 and 4: bounds at all times -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private theorem motion_magEnergy_nonneg (B : E3 → E3) : 0 ≤ magEnergy B := by
  unfold magEnergy
  exact mul_nonneg (by positivity) (integral_nonneg fun x => sq_nonneg ‖B x‖)

private theorem motion_one_sub_sq_pos {l : ℝ} (h₀ : 0 ≤ l) (h₁ : l < 1) : 0 < 1 - l ^ 2 := by
  nlinarith [mul_nonneg h₀ (sub_nonneg.2 h₁.le)]

/-- An essential bound from the essential supremum. -/
private theorem motion_ae_bound {h : E3 → ℝ} {c : ℝ} (hc : 0 ≤ c) (hs : eLpNorm h ∞ volume = ENNReal.ofReal c) :
    ∀ᵐ x, |h x| ≤ c := by
  have h₁ : ∀ᵐ x, ‖h x‖ₑ ≤ eLpNormEssSup h volume := ae_le_eLpNormEssSup
  filter_upwards [h₁] with x hx
  have h₂ : ENNReal.ofReal ‖h x‖ ≤ ENNReal.ofReal c := by
    rw [ofReal_norm, ← hs]
    exact hx.trans eLpNormEssSup_le_eLpNorm_top
  have h₃ : ‖h x‖ ≤ c := (ENNReal.ofReal_le_ofReal_iff hc).mp h₂
  rwa [Real.norm_eq_abs] at h₃

/-- The loading function that is carried along. -/
private theorem motion_loading {G : ℝ} {X Y : E3 → E3} (hX : IsDeformation X Y) {ρ₀ ρ : E3 → ℝ} {B₀ B : E3 → E3}
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) (hρ : CarriesDensity X ρ₀ ρ) (hB : CarriesField X B₀ B)
    {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ B₀ h₀) :
    IsLoading G ρ B (fun x => h₀ (Y x)) ∧ eLpNorm (fun x => h₀ (Y x)) ∞ volume = eLpNorm h₀ ∞ volume := by
  have hcomp : ∀ᵐ a, (fun x => h₀ (Y x)) (X a) = h₀ a :=
    Eventually.of_forall fun a => congrArg h₀ (hX.left_inv a)
  have hfr := (prove_proposition_frozen (G := G) hX hρ₀ hB₀ hρ hB).1 h₀ (fun x => h₀ (Y x)) hcomp
  exact ⟨hfr.1.mp hh, hfr.2⟩

/-- Theorem 1 in the form that is used here. -/
private theorem motion_static {G lam : ℝ} (hG : 0 < G) (hlam : 0 ≤ lam) {B : E3 → E3} (hB₂ : MemLp B 2 volume)
    {ρ : E3 → ℝ} (hρ : IsDensity ρ) {h : E3 → ℝ} (hh : IsLoading G ρ B h)
    (hsup : eLpNorm h ∞ volume = ENNReal.ofReal (√G * lam)) :
    |gravEnergy G ρ| ≤ lam ^ 2 * magEnergy B := by
  obtain ⟨-, h₁, h₂⟩ := prove_static_identity hG hlam hB₂ hρ hh hsup
  have h₃ : 0 ≤ 8 * Real.pi * G * (lam ^ 2 * magEnergy B - |gravEnergy G ρ|) := h₂.trans_eq h₁.symm
  have hpos : 0 < 8 * Real.pi * G := by positivity
  have h₄ : 0 ≤ lam ^ 2 * magEnergy B - |gravEnergy G ρ| := (mul_nonneg_iff_of_pos_left hpos).mp h₃
  exact sub_nonneg.mp h₄

/-- The arithmetic of Theorem 3. -/
private theorem motion_arith {l E k u m w W : ℝ} (hd : 0 < 1 - l ^ 2) (hk : 0 ≤ k) (hu : 0 ≤ u) (hm : 0 ≤ m) (hW : -w ≤ W)
    (hw : w ≤ l ^ 2 * m) (hE : k + u + m + W ≤ E) :
    k + u ≤ E ∧ m ≤ E / (1 - l ^ 2) ∧ w ≤ l ^ 2 * E / (1 - l ^ 2) := by
  have h₁ : 0 ≤ (1 - l ^ 2) * m := mul_nonneg hd.le hm
  have h₂ : m ≤ E / (1 - l ^ 2) := by
    rw [le_div_iff₀ hd]
    linarith
  refine ⟨by linarith, h₂, ?_⟩
  calc w ≤ l ^ 2 * m := hw
    _ ≤ l ^ 2 * (E / (1 - l ^ 2)) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg l)
    _ = l ^ 2 * E / (1 - l ^ 2) := (mul_div_assoc _ _ _).symm

/-- The last inequality of Theorem 3. -/
private theorem motion_sqrt {G l E R w d : ℝ} (hG : 0 < G) (hl : 0 ≤ l) (hR : 0 < R) (hw : w ≤ l ^ 2 * E / d) :
    √(2 * R * w / G) ≤ l * √(2 * E * R / (d * G)) := by
  have h₁ : 2 * R * w / G ≤ 2 * R * (l ^ 2 * E / d) / G := by gcongr
  have h₂ : 2 * R * (l ^ 2 * E / d) / G = l ^ 2 * (2 * E * R / (d * G)) := by ring
  calc √(2 * R * w / G) ≤ √(l ^ 2 * (2 * E * R / (d * G))) := Real.sqrt_le_sqrt (h₁.trans_eq h₂)
    _ = l * √(2 * E * R / (d * G)) := by rw [Real.sqrt_mul (sq_nonneg l), Real.sqrt_sq hl]

/-- The arithmetic of Theorem 4. -/
private theorem motion_arith_outer {l E C k u m w W : ℝ} (hd : 0 < 1 - l ^ 2) (hk : 0 ≤ k) (hu : 0 ≤ u) (hW : -w ≤ W)
    (hw : w ≤ l ^ 2 * m + C) (hE : k + u + m + W ≤ E) : w ≤ l ^ 2 / (1 - l ^ 2) * (E + C) + C := by
  have h₁ : m ≤ (E + C) / (1 - l ^ 2) := by
    rw [le_div_iff₀ hd]
    linarith
  have h₂ : l ^ 2 * m ≤ l ^ 2 * ((E + C) / (1 - l ^ 2)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg l)
  have h₃ : l ^ 2 / (1 - l ^ 2) * (E + C) = l ^ 2 * ((E + C) / (1 - l ^ 2)) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
  rw [h₃]
  linarith

theorem prove_theorem_time {G lam E₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 ≤ lam) (hlam : lam < 1) {I : Set ℝ} {ρ₀ : E3 → ℝ} {B₀ : E3 → E3}
    {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {B : ℝ → E3 → E3} (hmove : IsFrozenMotion I ρ₀ B₀ X Y ρ B)
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ B₀ h₀)
    (hsup : eLpNorm h₀ ∞ volume = ENNReal.ofReal (√G * lam)) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hB₂ : ∀ t ∈ I, MemLp (B t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (B t) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (B t) + gravEnergy G (ρ t) ≤ E₀) :
    ∀ t ∈ I, K t + U t ≤ E₀ ∧ magEnergy (B t) ≤ E₀ / (1 - lam ^ 2) ∧
      |gravEnergy G (ρ t)| ≤ lam ^ 2 * E₀ / (1 - lam ^ 2) ∧
      (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
      ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G) ∧
        √(2 * R * |gravEnergy G (ρ t)| / G) ≤ lam * √(2 * E₀ * R / ((1 - lam ^ 2) * G)) := by
  intro t ht
  have hload := motion_loading (G := G) (hmove.deformation t ht) hρ₀ hB₀ (hmove.density t ht) (hmove.field t ht) hh
  have hW : |gravEnergy G (ρ t)| ≤ lam ^ 2 * magEnergy (B t) :=
    motion_static hG hlam₀ (hB₂ t ht) (hρ t ht) hload.1 (hload.2.trans hsup)
  obtain ⟨h₁, h₂, h₃⟩ := motion_arith (motion_one_sub_sq_pos hlam₀ hlam) (hK t ht) (hU t ht)
    (motion_magEnergy_nonneg (B t)) (neg_abs_le (gravEnergy G (ρ t))) hW (hE t ht)
  exact ⟨h₁, h₂, h₃, fun A hA => mass_le_capacity hG (hρ t ht) hA,
    fun x R hR => ⟨mass_ball_le hG (hρ t ht) x hR, motion_sqrt hG hlam₀ hR h₃⟩⟩

theorem prove_theorem_time_no_collapse {G lam E₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 ≤ lam) (hlam : lam < 1) {I : Set ℝ} {ρ₀ : E3 → ℝ}
    {B₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {B : ℝ → E3 → E3} (hmove : IsFrozenMotion I ρ₀ B₀ X Y ρ B)
    (hρ₀ : LocallyIntegrable ρ₀) (hB₀ : LocallyIntegrable B₀) {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ B₀ h₀)
    (hsup : eLpNorm h₀ ∞ volume = ENNReal.ofReal (√G * lam)) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hB₂ : ∀ t ∈ I, MemLp (B t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (B t) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (B t) + gravEnergy G (ρ t) ≤ E₀) : NoGathering I ρ := by
  have hbound : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤ lam ^ 2 * E₀ / (1 - lam ^ 2) := fun t ht =>
    (prove_theorem_time hG hlam₀ hlam hmove hρ₀ hB₀ hh hsup hρ hB₂ hdiv hK hU hE t ht).2.2.1
  exact noGathering_of_bound hG hρ hbound

theorem prove_theorem_outertime {G lam E₀ B₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 ≤ lam) (hB₀ : 0 ≤ B₀) {I : Set ℝ} {ρ₀ : E3 → ℝ}
    {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3}
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x))
    (hρ₀ : Integrable ρ₀) (hF₀ : LocallyIntegrable F₀) {h₀ : E3 → ℝ} (hh : IsLoading G ρ₀ F₀ h₀)
    (hsup : eLpNorm h₀ ∞ volume = ENNReal.ofReal (√G * lam)) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hU : ∀ t ∈ I, 0 ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀) :
    (lam ≤ 1 → ∀ t ∈ I, K t + U t + (1 - lam ^ 2) * magEnergy (b t) ≤ E₀ + outerConst G lam B₀ (∫ x, ρ₀ x)) ∧
    (lam < 1 → (∀ t ∈ I, |gravEnergy G (ρ t)| ≤
          lam ^ 2 / (1 - lam ^ 2) * (E₀ + outerConst G lam B₀ (∫ x, ρ₀ x)) + outerConst G lam B₀ (∫ x, ρ₀ x) ∧
        (∀ A : Set E3, IsCompact A → ∫ x in A, ρ t x ≤ √(2 * newtonCapacity A * |gravEnergy G (ρ t)| / G)) ∧
        ∀ (x : E3) (R : ℝ), 0 < R → ∫ y in Metric.closedBall x R, ρ t y ≤ √(2 * R * |gravEnergy G (ρ t)| / G)) ∧
      NoGathering I ρ) := by
  have hW : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤ lam ^ 2 * magEnergy (b t) + outerConst G lam B₀ (∫ x, ρ₀ x) := by
    intro t ht
    have hfield : CarriesField (X t) F₀ (fun x => Bext t x + b t x) := hmove.field t ht
    have hload := motion_loading (G := G) (hmove.deformation t ht) hρ₀.locallyIntegrable hF₀ (hmove.density t ht) hfield hh
    have hc : 0 ≤ √G * lam := mul_nonneg (Real.sqrt_nonneg G) hlam₀
    have hbd : ∀ᵐ x, |h₀ (Y t x)| ≤ √G * lam := motion_ae_bound hc (hload.2.trans hsup)
    have hmass : ∫ x, ρ t x = ∫ x, ρ₀ x := frozen_mass (hmove.deformation t ht) (hmove.density t ht)
    have hout := prove_theorem_outer hG hlam₀ hB₀ (hmeas t ht) (hext t ht) (hb t ht) (hρ t ht) hload.1 hbd
    rwa [hmass] at hout
  refine ⟨fun _ t ht => ?_, fun hlam => ?_⟩
  · have h₁ := hW t ht
    have h₂ := hE t ht
    have h₃ := neg_abs_le (gravEnergy G (ρ t))
    linarith
  · have hbound : ∀ t ∈ I, |gravEnergy G (ρ t)| ≤
        lam ^ 2 / (1 - lam ^ 2) * (E₀ + outerConst G lam B₀ (∫ x, ρ₀ x)) + outerConst G lam B₀ (∫ x, ρ₀ x) := fun t ht =>
      motion_arith_outer (motion_one_sub_sq_pos hlam₀ hlam) (hK t ht) (hU t ht)
        (neg_abs_le (gravEnergy G (ρ t))) (hW t ht) (hE t ht)
    exact ⟨fun t ht => ⟨hbound t ht, fun A hA => mass_le_capacity hG (hρ t ht) hA,
      fun x R hR => mass_ball_le hG (hρ t ht) x hR⟩, noGathering_of_bound hG hρ hbound⟩

end MagneticThreshold

end
