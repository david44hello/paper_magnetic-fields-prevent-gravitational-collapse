/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.NoGather
public import MagneticThreshold.Proofs.Outer
public import MagneticThreshold.Proofs.Frozen
public import MagneticThreshold.Proofs.Chandra
public import MagneticThreshold.Proofs.ExcessFormula
public import MagneticThreshold.Proofs.SharpSobolev

/-! # Theorem 8 and Proposition 3: pressure -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

open Real renaming rpow_nonneg → r0, rpow_le_rpow → rle, rpow_mul → rm, mul_rpow → mr,
 rpow_pos_of_pos → rp, norm_of_nonneg → non

local notation "W" => gravEnergy
local notation "π" => Real.pi
local notation "oR" => ENNReal.ofReal
local notation "ID" => IsDensity
local notation "𝓑" => magEnergy
local notation "𝓢" => keptShare
local notation "𝕒" => (6 / 5 : ℝ)
local notation "𝕓" => (5 / 3 : ℝ)
local notation "𝕔" => (4 / 3 : ℝ)
local notation "𝕕" => (2 / 3 : ℝ)
local macro "nn" : term => `(by norm_num)

private lemma ex (a : ℝ) : ∃ x, x = a := ⟨a, rfl⟩
private lemma ml {a b c : ℝ} (h : b ≤ c) (k : 0 ≤ a) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h k
private lemma m1 {a b : ℝ} (h : 0 ≤ b) (k : a ≤ 1) : a * b ≤ b := mul_le_of_le_one_left h k
private lemma mn {a b : ℝ} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := mul_nonneg h k
private lemma an (a : ℝ) : 0 ≤ |a| := abs_nonneg a
private lemma aa {p : E3 → Prop} (h : ∀ x, p x) : ∀ᵐ x, p x := ae_of_all _ h
private lemma i0 {f : E3 → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ ∫ x, f x := integral_nonneg h

private lemma share01 (G l : ℝ) (ρ : E3 → ℝ) (Ψ : ℝ → E3 → E3) (x : E3) : 0 ≤ 𝓢 G l ρ Ψ x ∧ 𝓢 G l ρ Ψ x ≤ 1 := by
 unfold keptShare
 refine ⟨ENNReal.toReal_nonneg, ?_⟩
 have h := ENNReal.toReal_mono ENNReal.one_ne_top
  (min_le_left (1 : ℝ≥0∞) (oR (l * muCrit G) / massPerFlux ρ Ψ x))
 rwa [ENNReal.toReal_one] at h
private lemma mag0 (b : E3 → E3) : 0 ≤ 𝓑 b := by
 unfold magEnergy
 exact mn (by positivity) (i0 fun x => sq_nonneg ‖b x‖)
private lemma grav_ae (G : ℝ) {f g : E3 → ℝ} (h : f =ᵐ[volume] g) : W G f = W G g := by
 have h1 : gravField G f = gravField G g := by
  funext x
  unfold gravField
  exact congrArg (fun v : E3 => -G • v) (integral_congr_ae (h.mono fun y hy => by simp only [hy]))
 unfold gravEnergy
 rw [h1]
private lemma dens_le {f ρ : E3 → ℝ} (hρ : ID ρ) (hm : AEStronglyMeasurable f volume)
  (h : ∀ x, 0 ≤ f x ∧ f x ≤ ρ x) : ID f where
 nonneg x := (h x).1
 integrable := by
  refine hρ.2.mono' hm (aa fun x => ?_)
  rw [non (h x).1]
  exact (h x).2
 memLp := by
  refine hρ.3.of_le hm (aa fun x => ?_)
  rw [non (h x).1, non (hρ.1 x)]
  exact (h x).2
private lemma carried {X Y : E3 → E3} (hX : IsDeformation X Y) {r₀ r : E3 → ℝ}
  (hc : CarriesDensity X r₀ r) (hi : Integrable r₀) : Integrable r := by
 have hc' : ∀ᵐ a, r (X a) = r₀ a / (fderiv ℝ X a).det := hc
 refine (deformation_integral hX r).1.2 (hi.congr ?_)
 filter_upwards [hc', hX.det_pos] with a h1 h2
 show r₀ a = (fderiv ℝ X a).det • r (X a)
 rw [h1, smul_eq_mul, mul_comm, div_mul_cancel₀ _ h2.ne']

section

variable {X Y : E3 → E3} (hX : IsDeformation X Y) {ρ₀ ρ θ ϑ : E3 → ℝ}
  (hd : CarriesDensity X ρ₀ ρ) (hρ₀ : ID ρ₀) (hρ : ID ρ)
  (hm : AEStronglyMeasurable (fun x => ϑ x * ρ₀ x) volume) (h01 : ∀ x, 0 ≤ ϑ x ∧ ϑ x ≤ 1)
  (hθ : ∀ᵐ a, θ (X a) = ϑ a)

include hX hd hρ₀ hρ hm h01 hθ
private lemma kept :
  ID (fun x => ϑ x * ρ₀ x) ∧ CarriesDensity X (fun a => ϑ a * ρ₀ a) (fun x => θ x * ρ x) ∧
  ∃ σ : E3 → ℝ, ID σ ∧ (σ =ᵐ[volume] fun x => θ x * ρ x) ∧ (∀ x, 0 ≤ σ x ∧ σ x ≤ ρ x) ∧
   ∫ x, σ x = ∫ x, ϑ x * ρ₀ x := by
 have hc : CarriesDensity X (fun a => ϑ a * ρ₀ a) (fun x => θ x * ρ x) := by
  have hd' : ∀ᵐ a, ρ (X a) = ρ₀ a / (fderiv ℝ X a).det := hd
  have h : ∀ᵐ a, θ (X a) * ρ (X a) = ϑ a * ρ₀ a / (fderiv ℝ X a).det := by
   filter_upwards [hθ, hd'] with a h1 h2
   rw [h1, h2, mul_div_assoc]
  exact h
 have d₀ : ID (fun x => ϑ x * ρ₀ x) := dens_le hρ₀ hm fun x =>
  ⟨mn (h01 x).1 (hρ₀.1 x), m1 (hρ₀.1 x) (h01 x).2⟩
 have hi : Integrable fun x => θ x * ρ x := carried hX hc d₀.2
 have hθ01 : ∀ᵐ x, 0 ≤ θ x ∧ θ x ≤ 1 := by
  refine (deformation_ae hX (p := fun x => 0 ≤ θ x ∧ θ x ≤ 1)).2 ?_
  filter_upwards [hθ] with a ha
  show 0 ≤ θ (X a) ∧ θ (X a) ≤ 1
  rw [ha]
  exact h01 a
 obtain ⟨σ, hσ⟩ : ∃ σ : E3 → ℝ, ∀ x, σ x = max 0 (min (θ x * ρ x) (ρ x)) := ⟨_, fun _ => rfl⟩
 have hae : σ =ᵐ[volume] fun x => θ x * ρ x := by
  filter_upwards [hθ01] with x hx
  show σ x = θ x * ρ x
  rw [hσ x, min_eq_left (m1 (hρ.1 x) hx.2),
   max_eq_right (mn hx.1 (hρ.1 x))]
 have hb : ∀ x, 0 ≤ σ x ∧ σ x ≤ ρ x := fun x => by
  rw [hσ x]
  exact ⟨le_max_left _ _, max_le (hρ.1 x) (min_le_right _ _)⟩
 exact ⟨d₀, hc, σ, dens_le hρ (hi.1.congr hae.symm) hb, hae, hb,
  (integral_congr_ae hae).trans (frozen_mass hX hc)⟩
private lemma rest {G : ℝ} (hG : 0 < G) :
  ∃ τ : E3 → ℝ, ID τ ∧ (∀ x, τ x ≤ ρ x) ∧ (∫ x, τ x = ∫ x, (1 - ϑ x) * ρ₀ x) ∧
   (∀ s : ℝ, (∀ᵐ a, 1 - ϑ a ≤ s) → ∀ᵐ x, τ x ≤ s * ρ x) ∧
   √|W G ρ| ≤ √|W G fun x => θ x * ρ x| + √|W G τ| := by
 obtain ⟨d₀, hc, σ, dσ, hae, hb, hi⟩ := kept hX hd hρ₀ hρ hm h01 hθ
 have d2 : ID (fun x => ρ x - σ x) :=
  dens_le hρ (hρ.2.sub' dσ.2).aestronglyMeasurable
   fun x => ⟨sub_nonneg.2 (hb x).2, sub_le_self _ (hb x).1⟩
 refine ⟨fun x => ρ x - σ x, d2, fun x => sub_le_self _ (hb x).1, ?_, fun s hs => ?_, ?_⟩
 ·
  rw [integral_sub hρ.2 dσ.2, hi, frozen_mass hX hd,
   ← integral_sub hρ₀.2 d₀.2]
  refine integral_congr_ae (aa fun x => ?_)
  show ρ₀ x - ϑ x * ρ₀ x = (1 - ϑ x) * ρ₀ x
  ring
 ·
  have h1 : ∀ᵐ x, 1 - θ x ≤ s := by
   refine (deformation_ae hX (p := fun x => 1 - θ x ≤ s)).2 ?_
   filter_upwards [hs, hθ] with a h1 h2
   show 1 - θ (X a) ≤ s
   rwa [h2]
  filter_upwards [h1, hae] with x h2 h3
  have h4 : σ x = θ x * ρ x := h3
  have h5 := mul_le_mul_of_nonneg_right h2 (hρ.1 x)
  show ρ x - σ x ≤ s * ρ x
  rw [h4]
  linarith
 ·
  have h : √|W G fun x => σ x + (ρ x - σ x)| ≤ √|W G σ| + √|W G fun x => ρ x - σ x| :=
   sqrt_gravEnergy_add hG dσ.2 dσ.3 d2.2 d2.3
  have e : (fun x => σ x + (ρ x - σ x)) = ρ := by
   funext x
   ring
  rwa [e, grav_ae G hae] at h

end
private lemma pow_int {f ρ : E3 → ℝ} (hf : ID f) (h : ∀ x, f x ≤ ρ x) {p : ℝ}
  (hp : 0 ≤ p) (hi : Integrable fun x => ρ x ^ p) :
  (Integrable fun x => f x ^ p) ∧ ∫ x, f x ^ p ≤ ∫ x, ρ x ^ p := by
 have hle : ∀ x, f x ^ p ≤ ρ x ^ p := fun x => rle (hf.1 x) (h x) hp
 have h1 : Integrable fun x => f x ^ p := by
  refine hi.mono' (hf.2.1.aemeasurable.pow_const p).aestronglyMeasurable
   (aa fun x => ?_)
  rw [non (r0 (hf.1 x) p)]
  exact hle x
 exact ⟨h1, integral_mono h1 hi hle⟩
private lemma pr0 {ρ : E3 → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {c p U : ℝ} (hc : 0 ≤ c) (h : c * ∫ x, ρ x ^ p ≤ U) :
  0 ≤ U := by
 have h1 : 0 ≤ ∫ x, ρ x ^ p := i0 fun x => r0 (hρ x) _
 exact (mn hc h1).trans h
private lemma le_sq {w a : ℝ} (hw : 0 ≤ w) (hs : √w ≤ a) : w ≤ a ^ 2 :=
 calc w = √w ^ 2 := (Real.sq_sqrt hw).symm
  _ ≤ a ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
private lemma alg1 {w u v E U C l q : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (hE : 0 ≤ E) (hU : 0 ≤ U)
  (hC : 0 ≤ C) (hs : √|w| ≤ √|u| + √|v|) (h1 : |u| ≤ l ^ 2 * E + C) (h2 : |v| ≤ q * U) :
  |w| ≤ (l ^ 2 + q) * (E + U + C / l ^ 2) := by
 have hl2 : 0 < l ^ 2 := pow_pos hl 2
 obtain ⟨P, hP⟩ := ex (E + C / l ^ 2)
 have hP0 : 0 ≤ P := by rw [hP]; exact add_nonneg hE (div_nonneg hC hl2.le)
 have hp : √|u| ^ 2 ≤ l ^ 2 * P := by rw [Real.sq_sqrt (an u), hP, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hl2.ne']; exact h1
 have hr : √|v| ^ 2 ≤ q * U := by rwa [Real.sq_sqrt (an v)]
 have h5 := mul_le_mul hp hr (sq_nonneg _) (mn hl2.le hP0)
 have h4 : (2 * (√|u| * √|v|)) ^ 2 ≤ (l ^ 2 * U + q * P) ^ 2 := by
  nlinarith [h5, sq_nonneg (l ^ 2 * U - q * P)]
 have h6 := le_of_sq_le_sq h4 (add_nonneg (mn hl2.le hU) (mn hq hP0))
 calc |w| ≤ (√|u| + √|v|) ^ 2 := le_sq (an w) hs
  _ = √|u| ^ 2 + 2 * (√|u| * √|v|) + √|v| ^ 2 := by ring
  _ ≤ l ^ 2 * P + (l ^ 2 * U + q * P) + q * U := add_le_add (add_le_add hp h6) hr
  _ = (l ^ 2 + q) * (E + U + C / l ^ 2) := by rw [hP]; ring
private lemma alg2 {w u v E Z C l : ℝ} (hl : 0 < l) (hl1 : l < 1) (hs : √|w| ≤ √|u| + √|v|)
  (h1 : |u| ≤ l ^ 2 * E + C) (h2 : |v| ≤ (1 - l) * Z) : |w| ≤ l * E + C / l + Z := by
 have h1l : 0 < 1 - l := sub_pos.2 hl1
 obtain ⟨P, hP⟩ := ex (l * E + C / l)
 have hP1 : l * P = l ^ 2 * E + C := by rw [hP, mul_add, mul_div_assoc', mul_div_cancel_left₀ _ hl.ne']; ring
 have hp : √|u| ^ 2 ≤ l * P := by rwa [Real.sq_sqrt (an u), hP1]
 have hr : √|v| ^ 2 ≤ (1 - l) * Z := by rwa [Real.sq_sqrt (an v)]
 have h3 : l * (1 - l) * (√|u| + √|v|) ^ 2 ≤ l * (1 - l) * (P + Z) := by
  nlinarith [ml hp h1l.le, ml hr hl.le, sq_nonneg ((1 - l) * √|u| - l * √|v|)]
 rw [← hP]
 exact (le_sq (an w) hs).trans (le_of_mul_le_mul_left h3 (mul_pos hl h1l))

theorem prove_kept_part_energy {G lam₁ B₀ : ℝ} (hG : 0 < G) (hlam₀ : 0 < lam₁) (hB₀ : 0 ≤ B₀)
    {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : E3 → E3} {ρ θ : E3 → ℝ} {Bext b : E3 → E3} (hX : IsDeformation X Y)
    (hd : CarriesDensity X ρ₀ ρ) (hf : CarriesField X F₀ fun x => Bext x + b x) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hθ : ∀ᵐ a, θ (X a) = keptShare G lam₁ ρ₀ Ψ a) (hρ : IsDensity ρ)
    (hmeas : AEStronglyMeasurable Bext volume) (hext : ∀ᵐ x, ‖Bext x‖ ≤ B₀) (hb : MemLp b 2 volume)
    (hdiv : HasWeakDiv (fun x => Bext x + b x) 0) :
    |gravEnergy G fun x => θ x * ρ x| ≤ lam₁ ^ 2 * magEnergy b + outerConst G lam₁ B₀ (∫ x, ρ₀ x) := by
 obtain ⟨hm, hle, h₀, hload, hbd⟩ := kept_isLightPart hG hlam₀ hF₀ hΨ hρ₀
 obtain ⟨d₀, hc, σ, dσ, hae, -, hi⟩ :=
  kept (ϑ := 𝓢 G lam₁ ρ₀ Ψ) hX hd hρ₀ hρ hm (share01 G lam₁ ρ₀ Ψ) hθ
 have hl1 :=
  ((prove_proposition_frozen (G := G) hX d₀.2.locallyIntegrable hF₀.div_eq.1 hc hf).1 h₀
   (fun x => h₀ (Y x)) (aa fun a => congrArg h₀ (hX.left_inv a))).1.1 hload
 have hl2 : IsLoading G σ (fun x => Bext x + b x) (fun x => h₀ (Y x)) := by
  refine ⟨hl1.bounded, ?_⟩
  obtain ⟨h1, -, h3⟩ := hl1.div_eq
  refine ⟨h1, (dσ.2.const_mul (4 * π * G)).locallyIntegrable, fun φ hφ => ?_⟩
  refine (h3 φ hφ).trans (congrArg Neg.neg (integral_congr_ae ?_))
  filter_upwards [hae] with x hx
  have hx' : σ x = θ x * ρ x := hx
  show 4 * π * G * (θ x * ρ x) * φ x = 4 * π * G * σ x * φ x
  rw [hx']
 have hbd2 : ∀ᵐ x, |h₀ (Y x)| ≤ √G * lam₁ := by
  refine (deformation_ae hX (p := fun x => |h₀ (Y x)| ≤ √G * lam₁)).2 ?_
  filter_upwards [hbd] with a ha
  show |h₀ (Y (X a))| ≤ √G * lam₁
  rwa [hX.left_inv a]
 have h1 := prove_theorem_outer hG hlam₀.le hB₀ hmeas hext hb dσ hl2 hbd2
 rw [grav_ae G hae] at h1
 refine h1.trans (add_le_add le_rfl ?_)
 have hm0 : 0 ≤ ∫ x, σ x := i0 dσ.1
 have hm1 : ∫ x, σ x ≤ ∫ x, ρ₀ x := by
  rw [hi]
  exact integral_mono d₀.2 hρ₀.2 fun x => (hle x).2
 unfold outerConst
 exact ml (rle hm0 hm1 nn) (by positivity)

theorem prove_theorem_excess {G κ lam₁ E₀ B₀ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hlam₀ : 0 < lam₁) (hlam₁ : lam₁ < 1) (hB₀ : 0 ≤ B₀)
    {I : Set ℝ} {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3}
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x)) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hint : ∀ t ∈ I, Integrable fun x => ρ t x ^ (4 / 3 : ℝ))
    (hU : ∀ t ∈ I, 3 * κ * ∫ x, ρ t x ^ (4 / 3 : ℝ) ≤ U t)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀)
    (hα : lam₁ ^ 2 + (essSup (fun x => 1 - keptShare G lam₁ ρ₀ Ψ x) volume) ^ (4 / 3 : ℝ) *
      ((∫ x, (1 - keptShare G lam₁ ρ₀ Ψ x) * ρ₀ x) / chandraMass G κ) ^ (2 / 3 : ℝ) < 1) :
    (∃ C : ℝ, ∀ t ∈ I, K t ≤ C ∧ U t ≤ C ∧ magEnergy (b t) ≤ C ∧ |gravEnergy G (ρ t)| ≤ C) ∧ NoGathering I ρ := by
 have h01 := share01 G lam₁ ρ₀ Ψ
 obtain ⟨hm, -, -⟩ := kept_isLightPart hG hlam₀ hF₀ hΨ hρ₀
 obtain ⟨hMp, -, hCh⟩ := prove_chandrasekhar hG hκ
 obtain ⟨s, hs⟩ := ex (essSup (fun x => 1 - 𝓢 G lam₁ ρ₀ Ψ x) volume)
 obtain ⟨M, hM⟩ := ex (∫ x, (1 - 𝓢 G lam₁ ρ₀ Ψ x) * ρ₀ x)
 rw [← hs, ← hM] at hα
 have hsa : ∀ᵐ a, 1 - 𝓢 G lam₁ ρ₀ Ψ a ≤ s := by
  rw [hs]
  exact _root_.ae_le_essSup (isBoundedUnder_of
   ⟨1, fun x => show 1 - 𝓢 G lam₁ ρ₀ Ψ x ≤ 1 from sub_le_self _ (h01 x).1⟩)
 have hs0 : 0 ≤ s := by
  obtain ⟨x, hx⟩ := hsa.exists
  linarith [(h01 x).2]
 have hM0 : 0 ≤ M := by rw [hM]; exact i0 fun x => mn (sub_nonneg.2 (h01 x).2) (hρ₀.1 x)
 have hr0 : 0 ≤ (M / chandraMass G κ) ^ 𝕕 := r0 (div_nonneg hM0 hMp.le) _
 obtain ⟨q, hq⟩ := ex (s ^ 𝕔 * (M / chandraMass G κ) ^ 𝕕)
 have hq0 : 0 ≤ q := by rw [hq]; exact mn (r0 hs0 _) hr0
 rw [← hq] at hα
 obtain ⟨C, hC⟩ := ex (outerConst G lam₁ B₀ (∫ x, ρ₀ x))
 have hC0 : 0 ≤ C := by
  rw [hC]
  unfold outerConst
  exact mn (by positivity) (r0 (i0 hρ₀.1) _)
 have h3κ : 0 ≤ 3 * κ := by positivity
 have key : ∀ t ∈ I, 0 ≤ U t ∧ |W G (ρ t)| ≤ (lam₁ ^ 2 + q) * (𝓑 (b t) + U t + C / lam₁ ^ 2) := by
  intro t ht
  have hX := hmove.deformation t ht
  have hdt := hmove.density t ht
  have hθ : ∀ᵐ a, (fun x => 𝓢 G lam₁ ρ₀ Ψ (Y t x)) (X t a) = 𝓢 G lam₁ ρ₀ Ψ a :=
   aa fun a => congrArg (𝓢 G lam₁ ρ₀ Ψ) (hX.left_inv a)
  obtain ⟨τ, dτ, hτ, hi, hle, hadd⟩ := rest (θ := fun x => 𝓢 G lam₁ ρ₀ Ψ (Y t x))
   (ϑ := 𝓢 G lam₁ ρ₀ Ψ) hX hdt hρ₀ (hρ t ht) hm h01 hθ hG
  have hW1 := prove_kept_part_energy (θ := fun x => 𝓢 G lam₁ ρ₀ Ψ (Y t x)) (Bext := Bext t)
   (b := b t) hG hlam₀ hB₀ hX hdt (hmove.field t ht) hρ₀ hF₀ hΨ hθ (hρ t ht)
   (hmeas t ht) (hext t ht) (hb t ht) (hdiv t ht)
  rw [← hC] at hW1
  have hi4 := (pow_int dτ hτ nn (hint t ht)).1
  have hD : ∫ x, τ x ^ 𝕔 ≤ s ^ 𝕔 * ∫ x, ρ t x ^ 𝕔 := by
   rw [← integral_const_mul]
   refine integral_mono_ae hi4 ((hint t ht).const_mul _) ?_
   filter_upwards [hle s hsa] with x hx
   show τ x ^ 𝕔 ≤ s ^ 𝕔 * ρ t x ^ 𝕔
   rw [← mr hs0 ((hρ t ht).1 x)]
   exact rle (dτ.1 x) hx nn
  have hW2 : |W G τ| ≤ q * U t := by
   have h1 := hCh τ dτ hi4
   rw [hi, ← hM] at h1
   have h3 := ml (hU t ht) (r0 hs0 𝕔)
   have h2 := (ml hD h3κ).trans ((mul_left_comm (3 * κ) _ _).le.trans h3)
   refine (h1.trans (ml h2 hr0)).trans (le_of_eq ?_)
   rw [hq]
   ring
  have hU0 := pr0 (hρ t ht).1 h3κ (hU t ht)
  exact ⟨hU0, alg1 hlam₀ hq0 (mag0 _) hU0 hC0 hadd hW1 hW2⟩
 obtain ⟨a, ha⟩ := ex (lam₁ ^ 2 + q)
 obtain ⟨D, hD⟩ := ex (C / lam₁ ^ 2)
 rw [← ha] at hα
 have ha1 : 0 < 1 - a := sub_pos.2 hα
 have hD0 : 0 ≤ D := by rw [hD]; exact div_nonneg hC0 (sq_nonneg _)
 obtain ⟨R, hR⟩ := ex (E₀ + a * D)
 have hR1 : 0 ≤ |R| / (1 - a) := div_nonneg (an _) ha1.le
 have hR2 := an R
 have hR3 := le_abs_self R
 obtain ⟨Z, hZ⟩ := ex (|R| / (1 - a) + |R| + D)
 have bound : ∀ t ∈ I, K t ≤ Z ∧ U t ≤ Z ∧ 𝓑 (b t) ≤ Z ∧ |W G (ρ t)| ≤ Z := by
  intro t ht
  obtain ⟨hU0, hW⟩ := key t ht
  have hEb := mag0 (b t)
  have hK0 := hK t ht
  have hE1 := hE t ht
  have hg := neg_abs_le (W G (ρ t))
  obtain ⟨S, hS⟩ := ex (𝓑 (b t) + U t)
  rw [← ha, ← hD, ← hS] at hW
  have hS0 : 0 ≤ S := by linarith
  have h3 : 0 ≤ S * (1 - a) := mn hS0 ha1.le
  have h4 : S * (1 - a) ≤ |R| := by linarith
  have h5 : S ≤ |R| / (1 - a) := (le_div_iff₀ ha1).2 h4
  have h6 : a * (S + D) ≤ S + D := m1 (add_nonneg hS0 hD0) hα.le
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
 exact ⟨⟨_, bound⟩, noGathering_of_bound hG hρ fun t ht => (bound t ht).2.2.2⟩
private lemma memLp_pow {f : E3 → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hm : AEStronglyMeasurable f volume)
  {a p : ℝ} (hp : 0 < p) (hi : Integrable fun x => f x ^ (a * p)) :
  MemLp (fun x => f x ^ a) (oR p) volume := by
 refine (integrable_norm_rpow_iff (hm.aemeasurable.pow_const a).aestronglyMeasurable
  (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top).1 ?_
 refine hi.congr (aa fun x => ?_)
 show f x ^ (a * p) = ‖f x ^ a‖ ^ (oR p).toReal
 rw [ENNReal.toReal_ofReal hp.le, non (r0 (hf0 x) _),
  ← rm (hf0 x)]
private lemma interp {f : E3 → ℝ} (hf : ID f) {γ s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
  (hsγ : s * (γ - 1) = 1 / 5) (hi : Integrable fun x => f x ^ γ) :
  ∫ x, f x ^ 𝕒 ≤ (∫ x, f x) ^ (1 - s) * (∫ x, f x ^ γ) ^ s := by
 have h1s : 0 < 1 - s := sub_pos.2 hs1
 have hconj : Real.HolderConjugate ((1 - s)⁻¹) (s⁻¹) := by
  rw [Real.holderConjugate_iff]
  refine ⟨(one_lt_inv₀ h1s).2 (by linarith), ?_⟩
  rw [inv_inv, inv_inv]
  ring
 have hm := hf.2.1
 have e1 : (1 - s) * (1 - s)⁻¹ = 1 := mul_inv_cancel₀ h1s.ne'
 have e2 : γ * s * s⁻¹ = γ := by rw [mul_assoc, mul_inv_cancel₀ hs0.ne', mul_one]
 have e3 : (1 - s) + γ * s = 6 / 5 := by linear_combination hsγ
 have n1 : MemLp (fun x => f x ^ (1 - s)) (oR ((1 - s)⁻¹)) volume := by
  refine memLp_pow hf.1 hm (inv_pos.2 h1s) ?_
  rw [e1]
  exact hf.2.congr (aa fun x => (Real.rpow_one (f x)).symm)
 have n2 : MemLp (fun x => f x ^ (γ * s)) (oR (s⁻¹)) volume := by
  refine memLp_pow hf.1 hm (inv_pos.2 hs0) ?_
  rw [e2]
  exact hi
 have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
  (aa fun x => r0 (hf.1 x) (1 - s))
  (aa fun x => r0 (hf.1 x) (γ * s)) n1 n2
 have a1 : ∀ x, f x ^ (1 - s) * f x ^ (γ * s) = f x ^ 𝕒 := fun x => by rw [← Real.rpow_add' (hf.1 x) (show (1 - s) + γ * s ≠ 0 by rw [e3]; norm_num), e3]
 have a2 : ∀ x, (f x ^ (1 - s)) ^ ((1 - s)⁻¹) = f x := fun x => by rw [← rm (hf.1 x), e1, Real.rpow_one]
 have a3 : ∀ x, (f x ^ (γ * s)) ^ (s⁻¹) = f x ^ γ := fun x => by rw [← rm (hf.1 x), e2]
 simp only [a1, a2, a3, one_div, inv_inv] at h
 exact h
private lemma softE {G κ γ s : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hg : 0 < γ - 1)
  (hs0 : 0 < s) (hs1 : s < 1) (hsγ : s * (γ - 1) = 1 / 5) {f ρ : E3 → ℝ} (hf : ID f)
  (hρ : ∀ x, 0 ≤ ρ x) (hle : ∀ x, f x ≤ ρ x) (hi : Integrable fun x => ρ x ^ γ) {U M : ℝ}
  (hU : κ / (γ - 1) * ∫ x, ρ x ^ γ ≤ U) (hM : ∫ x, f x = M) :
  |W G f| ≤ 1.148 * G *
   (M ^ ((1 - s) * (5 / 3)) * (((γ - 1) / κ) ^ (s * (5 / 3)) * U ^ (s * (5 / 3)))) := by
 obtain ⟨hif, hN⟩ := pow_int (p := γ) hf hle (by linarith) hi
 have h1 := gravEnergy_le_hls hG hf
 have h2 := interp hf hs0 hs1 hsγ hif
 rw [hM] at h2
 have hM0 : 0 ≤ M := by rw [← hM]; exact i0 hf.1
 have hT0 : 0 ≤ ∫ x, f x ^ 𝕒 := i0 fun x => r0 (hf.1 x) _
 have hN0 : 0 ≤ ∫ x, f x ^ γ := i0 fun x => r0 (hf.1 x) _
 have hU0 : 0 ≤ U := pr0 hρ (div_nonneg hκ.le hg.le) hU
 have hgk : 0 ≤ (γ - 1) / κ := div_nonneg hg.le hκ.le
 have hNU : ∫ x, f x ^ γ ≤ (γ - 1) / κ * U := by
  refine hN.trans ?_
  have h := ml hU hgk
  have e : (γ - 1) / κ * (κ / (γ - 1)) = 1 := by
   rw [div_mul_div_comm, mul_comm κ (γ - 1), div_self (mul_ne_zero hg.ne' hκ.ne')]
  rwa [← mul_assoc, e, one_mul] at h
 have h3 : (∫ x, f x ^ 𝕒) ^ 𝕓 ≤
   M ^ ((1 - s) * (5 / 3)) * (((γ - 1) / κ) ^ (s * (5 / 3)) * U ^ (s * (5 / 3))) := by
  have h4 : (∫ x, f x ^ 𝕒) ^ 𝕓 ≤ (M ^ (1 - s) * ((γ - 1) / κ * U) ^ s) ^ 𝕓 :=
   rle hT0 (h2.trans (ml
    (rle hN0 hNU hs0.le) (r0 hM0 _))) nn
  rwa [mr (r0 hM0 _) (r0 (mn hgk hU0) _),
   ← rm hM0, ← rm (mn hgk hU0), mr hgk hU0] at h4
 exact h1.trans (ml h3 (by positivity))

theorem prove_proposition_soft {G κ γ lam₁ E₀ C₁ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hγ₀ : 6 / 5 < γ) (hγ₁ : γ < 4 / 3)
    (hlam₀ : 0 < lam₁) (hlam₁ : lam₁ < 1) (hC₁ : 0 ≤ C₁) {I : Set ℝ} (h₀I : (0 : ℝ) ∈ I) (hI : IsPreconnected I)
    {ρ₀ : E3 → ℝ} {F₀ : E3 → E3} {X Y : ℝ → E3 → E3} {ρ θ : ℝ → E3 → ℝ} {Bext b : ℝ → E3 → E3} {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (hmove : IsFrozenMotion I ρ₀ F₀ X Y ρ (fun t x => Bext t x + b t x)) (hρ₀ : IsDensity ρ₀) (hF₀ : IsRegularField F₀)
    {Ψ : ℝ → E3 → E3} (hΨ : IsFlow F₀ Ψ) (hθ : ∀ t ∈ I, ∀ᵐ a, θ t (X t a) = keptShare G lam₁ ρ₀ Ψ a)
    (hρ : ∀ t ∈ I, IsDensity (ρ t))
    (hmeas : ∀ t ∈ I, AEStronglyMeasurable (Bext t) volume) (hext : ∀ t ∈ I, ∀ᵐ x, ‖Bext t x‖ ≤ B₀)
    (hb : ∀ t ∈ I, MemLp (b t) 2 volume) (hdiv : ∀ t ∈ I, HasWeakDiv (fun x => Bext t x + b t x) 0) {K U : ℝ → ℝ}
    (hK : ∀ t ∈ I, 0 ≤ K t) (hint : ∀ t ∈ I, Integrable fun x => ρ t x ^ γ)
    (hU : ∀ t ∈ I, κ / (γ - 1) * ∫ x, ρ t x ^ γ ≤ U t) (hUc : ContinuousOn U I)
    (hE : ∀ t ∈ I, K t + U t + magEnergy (b t) + gravEnergy G (ρ t) ≤ E₀)
    (hC : ∀ t ∈ I, |gravEnergy G fun x => θ t x * ρ t x| ≤ lam₁ ^ 2 * magEnergy (b t) + C₁)
    {M₂ k j A Us : ℝ} (hM₂ : M₂ = ∫ x, (1 - keptShare G lam₁ ρ₀ Ψ x) * ρ₀ x) (hM₂₀ : 0 < M₂)
    (hk : k = 1 / (3 * (γ - 1))) (hj : j = (5 * γ - 6) / (3 * (γ - 1)))
    (hA : A = 1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ k * M₂ ^ j) (hUs : Us = (k * A) ^ (-(1 / (k - 1))))
    (hstart : U 0 < Us) (hE₀ : E₀ + C₁ / lam₁ < (1 - 1 / k) * Us) :
    (∀ t ∈ I, U t < Us) ∧ (∃ C : ℝ, ∀ t ∈ I, K t ≤ C ∧ magEnergy (b t) ≤ C ∧ |gravEnergy G (ρ t)| ≤ C) ∧
      NoGathering I ρ := by
 obtain ⟨hm, -, -⟩ := kept_isLightPart hG hlam₀ hF₀ hΨ hρ₀
 have hg : 0 < γ - 1 := by linarith
 have h3g : 0 < 3 * (γ - 1) := by linarith
 have h5g : 0 < 5 * (γ - 1) := by linarith
 have h1l : 0 < 1 - lam₁ := sub_pos.2 hlam₁
 obtain ⟨s, hs⟩ := ex (1 / (5 * (γ - 1)))
 have hs0 : 0 < s := by rw [hs]; exact one_div_pos.2 h5g
 have hs1 : s < 1 := by
  rw [hs, div_lt_one h5g]
  linarith
 have hsγ : s * (γ - 1) = 1 / 5 := by
  have h : s * (5 * (γ - 1)) = 1 := by rw [hs, div_mul_cancel₀ _ h5g.ne']
  linarith
 have hks : k = s * (5 / 3) := by
  rw [hk, div_eq_iff h3g.ne']
  linear_combination (-5) * hsγ
 have hjs : j = (1 - s) * (5 / 3) := by
  rw [hj, div_eq_iff h3g.ne']
  linear_combination 5 * hsγ
 have hk1 : 1 < k := by
  rw [hk, lt_div_iff₀ h3g]
  linarith
 have hk0 : 0 < k := by linarith
 have hA0 : 0 < A := by
  rw [hA]
  exact mul_pos (mul_pos (div_pos (mul_pos nn hG) h1l)
   (rp (div_pos hg hκ) _)) (rp hM₂₀ _)
 have hlA : (1 - lam₁) * A = 1.148 * G * (((γ - 1) / κ) ^ k * M₂ ^ j) := by
  have h := div_mul_cancel₀ (1.148 * G) h1l.ne'
  rw [hA]
  linear_combination (((γ - 1) / κ) ^ k * M₂ ^ j) * h
 have hkA : 0 < k * A := mul_pos hk0 hA0
 have hUs0 : 0 < Us := by rw [hUs]; exact rp hkA _
 have hUsk : A * Us ^ (k - 1) = 1 / k := by
  have e : -(1 / (k - 1)) * (k - 1) = -1 := by
   rw [neg_mul, div_mul_cancel₀ _ (sub_pos.2 hk1).ne']
  have h : Us ^ (k - 1) = (k * A)⁻¹ := by
   rw [hUs, ← rm hkA.le, e, Real.rpow_neg_one]
  rw [h, mul_inv, mul_left_comm, mul_inv_cancel₀ hA0.ne', mul_one, one_div]
 have hpow : ∀ u : ℝ, 0 ≤ u → u ^ k = u ^ (k - 1) * u := by
  intro u hu
  have h := Real.rpow_add' hu (show (k - 1) + 1 ≠ 0 by rw [sub_add_cancel]; exact hk0.ne')
  rwa [sub_add_cancel, Real.rpow_one] at h
 have key : ∀ t ∈ I, 0 ≤ U t ∧ |W G (ρ t)| ≤ lam₁ * 𝓑 (b t) + C₁ / lam₁ + A * U t ^ k := by
  intro t ht
  obtain ⟨τ, dτ, hτ, hi, -, hadd⟩ := rest (θ := θ t) (ϑ := 𝓢 G lam₁ ρ₀ Ψ)
   (hmove.deformation t ht) (hmove.density t ht) hρ₀ (hρ t ht) hm (share01 G lam₁ ρ₀ Ψ) (hθ t ht) hG
  have hW2 : |W G τ| ≤ (1 - lam₁) * (A * U t ^ k) := by
   have h := softE hG hκ hg hs0 hs1 hsγ dτ (hρ t ht).1 hτ (hint t ht) (hU t ht)
    (hi.trans hM₂.symm)
   rw [← hks, ← hjs] at h
   refine h.trans (le_of_eq ?_)
   linear_combination (-(U t ^ k)) * hlA
  exact ⟨pr0 (hρ t ht).1 (div_nonneg hκ.le hg.le) (hU t ht), alg2 hlam₀ hlam₁ hadd (hC t ht) hW2⟩
 have main : ∀ t ∈ I, K t + (1 - lam₁) * 𝓑 (b t) + U t - A * U t ^ k ≤ E₀ + C₁ / lam₁ := by
  intro t ht
  obtain ⟨-, hW⟩ := key t ht
  have h1 := hE t ht
  have h2 := neg_abs_le (W G (ρ t))
  linarith
 have hlt : ∀ t ∈ I, U t < Us := by
  intro t ht
  rcases lt_or_ge (U t) Us with hcon | hcon
  ·
   exact hcon
  exfalso
  obtain ⟨τ, hτ, hUτ⟩ := hI.intermediate_value h₀I ht hUc ⟨hstart.le, hcon⟩
  have h1 := main τ hτ
  rw [hUτ, hpow Us hUs0.le, ← mul_assoc, hUsk] at h1
  have h3 : 0 ≤ (1 - lam₁) * 𝓑 (b τ) := mn h1l.le (mag0 _)
  have h4 : (1 - 1 / k) * Us = Us - 1 / k * Us := by ring
  rw [h4] at hE₀
  have h5 := hK τ hτ
  linarith
 have hAU : ∀ t ∈ I, A * U t ^ k ≤ U t := by
  intro t ht
  have hU0 := (key t ht).1
  have h1 : U t ^ (k - 1) ≤ Us ^ (k - 1) :=
   rle hU0 (hlt t ht).le (sub_pos.2 hk1).le
  have h2 : A * U t ^ (k - 1) ≤ 1 := by
   refine (ml h1 hA0.le).trans ?_
   rw [hUsk, div_le_one hk0]
   exact hk1.le
  rw [hpow _ hU0, ← mul_assoc]
  exact m1 hU0 h2
 obtain ⟨R, hR⟩ := ex (E₀ + C₁ / lam₁)
 have hR1 : 0 ≤ |R| / (1 - lam₁) := div_nonneg (an _) h1l.le
 have hR2 := an R
 have hR3 := le_abs_self R
 have hC0 : 0 ≤ C₁ / lam₁ := div_nonneg hC₁ hlam₀.le
 obtain ⟨Z, hZ⟩ := ex (|R| / (1 - lam₁) + |R| + C₁ / lam₁ + Us)
 have bound : ∀ t ∈ I, K t ≤ Z ∧ 𝓑 (b t) ≤ Z ∧ |W G (ρ t)| ≤ Z := by
  intro t ht
  obtain ⟨hU0, hW⟩ := key t ht
  have hEb := mag0 (b t)
  have h1 := main t ht
  rw [← hR] at h1
  have h2 := hAU t ht
  have h3 := hlt t ht
  have h4 := hK t ht
  have h5 : 0 ≤ (1 - lam₁) * 𝓑 (b t) := mn h1l.le hEb
  have h6 : 𝓑 (b t) * (1 - lam₁) ≤ |R| := by
   rw [mul_comm]
   linarith
  have h7 : 𝓑 (b t) ≤ |R| / (1 - lam₁) := (le_div_iff₀ h1l).2 h6
  have h8 : lam₁ * 𝓑 (b t) ≤ 𝓑 (b t) := m1 hEb hlam₁.le
  refine ⟨?_, ?_, ?_⟩ <;> linarith
 exact ⟨hlt, ⟨_, bound⟩, noGathering_of_bound hG hρ fun t ht => (bound t ht).2.2⟩

/-- The last claim of Proposition 3: at fixed `λ₁` the height of the barrier tends to `∞` as the excess mass tends to 0. -/
theorem prove_proposition_soft_barrier {G κ γ lam₁ : ℝ} (hG : 0 < G) (hκ : 0 < κ) (hγ₀ : 6 / 5 < γ) (hγ₁ : γ < 4 / 3)
    (hlam₁ : lam₁ < 1) :
    Tendsto (fun M₂ : ℝ => (1 / (3 * (γ - 1)) * (1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ (1 / (3 * (γ - 1))) *
      M₂ ^ ((5 * γ - 6) / (3 * (γ - 1))))) ^ (-(1 / (1 / (3 * (γ - 1)) - 1)))) (𝓝[>] 0) atTop := by
 have hg : 0 < γ - 1 := by linarith
 have h3g : 0 < 3 * (γ - 1) := by linarith
 have h1l : 0 < 1 - lam₁ := sub_pos.2 hlam₁
 have hk1 : 1 < 1 / (3 * (γ - 1)) := by
  rw [lt_div_iff₀ h3g]
  linarith
 have hj0 : 0 < (5 * γ - 6) / (3 * (γ - 1)) := div_pos (by linarith) h3g
 have hD0 : 0 < 1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ (1 / (3 * (γ - 1))) :=
  mul_pos (div_pos (mul_pos nn hG) h1l) (rp (div_pos hg hκ) _)
 generalize 1.148 * G / (1 - lam₁) * ((γ - 1) / κ) ^ (1 / (3 * (γ - 1))) = D at hD0 ⊢
 generalize (5 * γ - 6) / (3 * (γ - 1)) = j at hj0 ⊢
 generalize 1 / (3 * (γ - 1)) = k at hk1 ⊢
 have hk0 : 0 < k := by linarith
 have hin : Tendsto (fun x : ℝ => k * (D * x ^ j)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  ·
   have h1 : Tendsto (fun x : ℝ => x ^ j) (𝓝 0) (𝓝 ((0 : ℝ) ^ j)) :=
    Real.continuousAt_rpow_const 0 j (Or.inr hj0.le)
   rw [Real.zero_rpow hj0.ne'] at h1
   have h2 : Tendsto (fun x : ℝ => k * (D * x ^ j)) (𝓝[>] 0) (𝓝 (k * (D * 0))) :=
    ((h1.const_mul D).const_mul k).mono_left nhdsWithin_le_nhds
   rwa [mul_zero, mul_zero] at h2
  ·
   filter_upwards [self_mem_nhdsWithin] with x hx
   have hx' : (0 : ℝ) < x := hx
   show (0 : ℝ) < k * (D * x ^ j)
   exact mul_pos hk0 (mul_pos hD0 (rp hx' j))
 have hneg : -(1 / (k - 1)) < 0 := neg_lt_zero.2 (one_div_pos.2 (sub_pos.2 hk1))
 exact (tendsto_rpow_neg_nhdsGT_zero hneg).comp hin

end MagneticThreshold

end
