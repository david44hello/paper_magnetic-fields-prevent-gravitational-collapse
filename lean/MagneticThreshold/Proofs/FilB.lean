/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Proofs.FilGas
public import MagneticThreshold.Proofs.SqueezeMap

/-! # Theorem 7 (b): above the critical mass per length -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma filament_total_mass {B₀ : ℝ} {μ : ℝ → ℝ} {ρ : E2 → ℝ} {B X Y : E2 → E2}
    (hμ : Integrable μ) (h : IsFilament B₀ μ ρ B X Y) :
    ∫ x, ρ x = ∫ s, μ s := by
  have hY_cont : Continuous Y := by
    obtain ⟨K, hK⟩ := h.deformation.lipschitz_inv
    exact hK.continuous
  have hcoord : Continuous (fun y : E2 => y 0) := by
    have hlip : LipschitzWith 1 (fun y : E2 => y 0) :=
      lipschitzWith_iff_dist_le_mul.mpr fun y z => by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← PiLp.sub_apply]
        exact PiLp.norm_apply_le (y - z) 0
    exact hlip.continuous
  have hlabel_cont : Continuous (lineLabel B₀ Y) :=
    continuous_const.mul (hcoord.comp hY_cont)
  have hA_meas : ∀ n : ℕ, MeasurableSet {x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)} := fun n =>
    (isClosed_Icc.preimage hlabel_cont).measurableSet
  have hLHS : Tendsto (fun n : ℕ => ∫ x in {x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)}, ρ x)
      atTop (𝓝 (∫ x, ρ x)) := by
    have heq : (fun n : ℕ => ∫ x in {x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)}, ρ x) =
        fun n : ℕ => ∫ x, ({x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)}).indicator ρ x := by
      ext n
      exact (integral_indicator (hA_meas n)).symm
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖ρ x‖)
      (fun n => h.integrable.aestronglyMeasurable.indicator (hA_meas n)) h.integrable.norm ?_ ?_
    · intro n
      refine ae_of_all _ fun x => ?_
      simp only [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · simp
    · refine ae_of_all _ fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge |lineLabel B₀ Y x|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have habs : |lineLabel B₀ Y x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have hmem : x ∈ {x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)} := abs_le.mp habs
      exact (Set.indicator_of_mem hmem ρ).symm
  have hRHS : Tendsto (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), μ s) atTop (𝓝 (∫ s, μ s)) := by
    have heq : (fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), μ s) =
        fun n : ℕ => ∫ s, (Ioc (-(n : ℝ)) (n : ℝ)).indicator μ s := by
      ext n
      rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
        integral_indicator measurableSet_Ioc]
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖μ s‖)
      (fun n => hμ.aestronglyMeasurable.indicator measurableSet_Ioc) hμ.norm ?_ ?_
    · intro n
      refine ae_of_all _ fun s => ?_
      simp only [Set.indicator_apply]
      split_ifs
      · exact le_rfl
      · simp
    · refine ae_of_all _ fun s => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (|s| + 1)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have habs : |s| + 1 ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
      have h1 : -|s| ≤ s ∧ s ≤ |s| := ⟨neg_abs_le s, le_abs_self s⟩
      have hmem : s ∈ Ioc (-(n : ℝ)) (n : ℝ) := ⟨by linarith, by linarith⟩
      simp [Set.indicator_apply, hmem]
  have hmatch : (fun n : ℕ => ∫ x in {x : E2 | lineLabel B₀ Y x ∈ Icc (-(n : ℝ)) (n : ℝ)}, ρ x) =
      fun n : ℕ => ∫ s in (-(n : ℝ))..(n : ℝ), μ s := by
    ext n
    exact h.load (-(n : ℝ)) (n : ℝ) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [hmatch] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

private lemma filamentEnergy_units {G cs Pe ρs ls B₀ : ℝ} (hρs : 0 < ρs) (hls : 0 < ls)
    {μ : ℝ → ℝ} {ρ : E2 → ℝ} {B X Y : E2 → E2} (h : IsFilament B₀ μ ρ B X Y) :
    filamentEnergy G cs Pe ρs ls B₀ ρ B =
      filamentEnergy G cs Pe 1 1 B₀ ρ B - cs ^ 2 * (∫ x, ρ x) * Real.log ρs -
        G * (∫ x, ρ x) ^ 2 * Real.log ls := by
  have htherm : ∫ x, ρ x * Real.log (ρ x / ρs) =
      (∫ x, ρ x * Real.log (ρ x)) - (∫ x, ρ x) * Real.log ρs := by
    have hpt : (fun x => ρ x * Real.log (ρ x / ρs)) =
        fun x => ρ x * Real.log (ρ x) - ρ x * Real.log ρs := by
      ext x
      by_cases hx : ρ x = 0
      · simp [hx]
      · rw [Real.log_div hx hρs.ne', mul_sub]
    rw [hpt, integral_sub h.thermal (h.integrable.mul_const (Real.log ρs)),
      integral_mul_const]
  have hprod_aesm : AEStronglyMeasurable (fun p : E2 × E2 => ρ p.1 * ρ p.2) (volume.prod volume) :=
    (h.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      (h.integrable.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hprod_int : Integrable (fun p : E2 × E2 => ρ p.1 * ρ p.2) (volume.prod volume) := by
    refine (integrable_prod_iff hprod_aesm).mpr ⟨ae_of_all _ fun x => h.integrable.const_mul (ρ x), ?_⟩
    have hnorm : (fun x : E2 => ∫ y : E2, ‖ρ x * ρ y‖) = fun x : E2 => ‖ρ x‖ * ∫ y : E2, ‖ρ y‖ := by
      ext x
      simp_rw [norm_mul]
      exact integral_const_mul ‖ρ x‖ (fun y => ‖ρ y‖)
    rw [hnorm]
    exact h.integrable.norm.mul_const _
  have hprod_val : ∫ p : E2 × E2, ρ p.1 * ρ p.2 ∂(volume.prod volume) = (∫ x, ρ x) ^ 2 := by
    rw [integral_prod _ hprod_int]
    have hinner : (fun x : E2 => ∫ y : E2, ρ x * ρ y) = fun x : E2 => ρ x * ∫ y : E2, ρ y := by
      ext x
      exact integral_const_mul (ρ x) ρ
    rw [hinner, integral_mul_const, sq]
  have hdiag : ∀ᵐ p : E2 × E2 ∂(volume.prod volume), p.1 ≠ p.2 := by
    rw [ae_iff]
    have hset : {p : E2 × E2 | ¬ p.1 ≠ p.2} = {p : E2 × E2 | p.1 = p.2} := by
      ext p; simp
    rw [hset, Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
    have hsec : ∀ x : E2, volume (Prod.mk x ⁻¹' {p : E2 × E2 | p.1 = p.2}) = 0 := fun x => by
      have : Prod.mk x ⁻¹' {p : E2 × E2 | p.1 = p.2} = {x} := by
        ext y; simp [eq_comm]
      rw [this, measure_singleton]
    simp [hsec]
  have hgrav : ∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log (‖p.1 - p.2‖ / ls) ∂(volume.prod volume) =
      (∫ p : E2 × E2, ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ ∂(volume.prod volume)) -
        (∫ x, ρ x) ^ 2 * Real.log ls := by
    have hae : (fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log (‖p.1 - p.2‖ / ls)) =ᵐ[volume.prod volume]
        fun p : E2 × E2 => ρ p.1 * ρ p.2 * Real.log ‖p.1 - p.2‖ - ρ p.1 * ρ p.2 * Real.log ls := by
      filter_upwards [hdiag] with p hp
      have hne : ‖p.1 - p.2‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp)
      rw [Real.log_div hne hls.ne', mul_sub]
    rw [integral_congr_ae hae, integral_sub h.gravity (hprod_int.mul_const (Real.log ls)),
      integral_mul_const, hprod_val]
  unfold filamentEnergy
  simp only [div_one]
  rw [htherm, hgrav]
  ring

theorem prove_theorem_filament_b {G cs Pe ρs ls B₀ : ℝ} (hG : 0 < G) (hcs : 0 < cs) (hPe : 0 ≤ Pe) (hρs : 0 < ρs) (hls : 0 < ls)
    (hB₀ : 0 < B₀) {μ : ℝ → ℝ} (hμ₀ : ∀ q, 0 ≤ μ q) (hμ : Integrable μ) (hadm : IsAdmissibleLoad μ) {p q : ℝ} (hpq : p < q)
    (hbundle : (q - p) ^ 2 / (4 * Real.pi ^ 2) + 2 * cs ^ 2 * bundleMass μ p q < G * bundleMass μ p q ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ : ℝ → E2 → ℝ) (B X Y : ℝ → E2 → E2) (r₀ : ℝ), 0 < r₀ ∧ (∀ r ∈ Ioo 0 r₀, IsFilament B₀ μ (ρ r) (B r) (X r) (Y r)) ∧
      (∀ r ∈ Ioo 0 r₀, ∃ x : E2, bundleMass μ p q - ε ≤
        ∫ y in Metric.closedBall x r ∩ {y | lineLabel B₀ (Y r) y ∈ Icc p q}, ρ r y) ∧
      Tendsto (fun r => filamentEnergy G cs Pe ρs ls B₀ (ρ r) (B r)) (𝓝[>] 0) atBot := by
  set L : ℝ := q - p
  set m : ℝ := (p + q) / 2
  have hL : 0 < L := sub_pos.mpr hpq
  have hmp : m - L / 2 = p := by simp only [m, L]; ring
  have hmq : m + L / 2 = q := by simp only [m, L]; ring
  let μ' : ℝ → ℝ := fun s => max (hμ.aestronglyMeasurable.mk μ s) 0
  have hμ'₀ : ∀ s, 0 ≤ μ' s := fun s => le_max_right _ _
  have hμ'm : Measurable μ' := hμ.aestronglyMeasurable.stronglyMeasurable_mk.measurable.max measurable_const
  have hμ'_ae : μ' =ᵐ[volume] μ := by
    filter_upwards [hμ.aestronglyMeasurable.ae_eq_mk] with s hs
    simp only [μ', ← hs, max_eq_left (hμ₀ s)]
  have hμ'_int : Integrable μ' := hμ.congr hμ'_ae.symm
  have hadm' : IsAdmissibleLoad μ' := by
    refine hadm.congr ?_
    filter_upwards [hμ'_ae] with s hs
    rw [hs]
  have hinterval : ∀ a b : ℝ, a ≤ b → ∫ s in a..b, μ' s = ∫ s in a..b, μ s := fun a b hab => by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_restrict_of_ae hμ'_ae)
  have isFilament_of_ae : ∀ {ρ B X Y}, IsFilament B₀ μ' ρ B X Y → IsFilament B₀ μ ρ B X Y := fun h =>
    { deformation := h.deformation
      field := h.field
      field_sq := h.field_sq
      nonneg := h.nonneg
      integrable := h.integrable
      load := fun a b hab => (h.load a b hab).trans (hinterval a b hab)
      area := h.area
      thermal := h.thermal
      gravity := h.gravity }
  have hmass_eq : bundleMass μ p q = ∫ s in Ioo p q, μ' s := by
    rw [bundleMass, ← hinterval p q hpq.le, intervalIntegral.integral_of_le hpq.le,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    have hq_ae : ∀ᵐ s : ℝ, s ≠ q := by
      rw [ae_iff]
      have : {s : ℝ | ¬ s ≠ q} = {q} := by ext s; simp
      rw [this, measure_singleton]
    filter_upwards [hq_ae] with s hs
    simp only [Set.indicator_apply, mem_Ioc, mem_Ioo]
    have hiff : (p < s ∧ s ≤ q) ↔ (p < s ∧ s < q) :=
      ⟨fun ⟨h1, h2⟩ => ⟨h1, lt_of_le_of_ne h2 hs⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.le⟩⟩
    by_cases h1 : p < s ∧ s ≤ q
    · rw [if_pos h1, if_pos (hiff.mp h1)]
    · rw [if_neg h1, if_neg (mt hiff.mpr h1)]
  let σ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  let K : ℕ → ℝ := fun n => (n : ℝ)
  let T : ℕ → Set ℝ := fun n => {s : ℝ | |s - m| ≤ (1 - σ n) * (L / 2) ∧ μ' s ≤ K n}
  have hσ₀ : ∀ n, 0 < σ n := fun n => by positivity
  have hσ₁ : ∀ n, σ n < 1 := fun n => by
    dsimp only [σ]
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hT_meas : ∀ n, MeasurableSet (T n) := fun n => by
    have h1 : MeasurableSet {s : ℝ | |s - m| ≤ (1 - σ n) * (L / 2)} :=
      (isClosed_Iic.preimage (continuous_id.sub continuous_const).abs).measurableSet
    have h2 : MeasurableSet {s : ℝ | μ' s ≤ K n} := hμ'm measurableSet_Iic
    exact h1.inter h2
  have hT_sub : ∀ n, T n ⊆ Ioo p q := fun n s hs => by
    have hlt : |s - m| < L / 2 := by
      calc |s - m| ≤ (1 - σ n) * (L / 2) := hs.1
        _ < 1 * (L / 2) := mul_lt_mul_of_pos_right (by linarith [hσ₀ n]) (by linarith)
        _ = L / 2 := one_mul _
    rw [abs_lt] at hlt
    exact ⟨by linarith [hmp], by linarith [hmq]⟩
  have hT_tendsto : Tendsto (fun n => ∫ s in T n, μ' s) atTop (𝓝 (bundleMass μ p q)) := by
    rw [hmass_eq, ← integral_indicator measurableSet_Ioo]
    have heq : (fun n => ∫ s in T n, μ' s) = fun n => ∫ s, (T n).indicator μ' s := by
      ext n
      exact (integral_indicator (hT_meas n)).symm
    rw [heq]
    refine tendsto_integral_of_dominated_convergence μ'
      (fun n => hμ'_int.aestronglyMeasurable.indicator (hT_meas n)) hμ'_int ?_ ?_
    · intro n
      refine ae_of_all _ fun s => ?_
      simp only [Set.indicator_apply]
      split_ifs
      · rw [Real.norm_of_nonneg (hμ'₀ s)]
      · simp [hμ'₀ s]
    · refine ae_of_all _ fun s => ?_
      by_cases hs : s ∈ Ioo p q
      · have hlt : |s - m| < L / 2 := abs_lt.mpr ⟨by linarith [hs.1, hmp], by linarith [hs.2, hmq]⟩
        set d : ℝ := L / 2 - |s - m|
        have hd : 0 < d := sub_pos.mpr hlt
        obtain ⟨N, hN⟩ := exists_nat_ge (max ((L / 2) / d) (μ' s))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        have hN_le : max ((L / 2) / d) (μ' s) ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
        have hmem : s ∈ T n := by
          refine ⟨?_, (le_max_right _ _).trans hN_le⟩
          have hn2 : 0 < (n : ℝ) + 2 := by positivity
          have h1 : (L / 2) / d ≤ (n : ℝ) + 2 := by
            linarith [(le_max_left _ _).trans hN_le]
          have h2 : L / 2 ≤ d * ((n : ℝ) + 2) := by
            rw [mul_comm]
            exact (div_le_iff₀ hd).mp h1
          have h3 : σ n * (L / 2) ≤ d := by
            have hrew : σ n * (L / 2) = (L / 2) / ((n : ℝ) + 2) := by dsimp only [σ]; ring
            rw [hrew, div_le_iff₀ hn2]
            exact h2
          rw [sub_mul, one_mul]
          dsimp only [d] at h3
          linarith
        simp [Set.indicator_apply, hs, hmem]
      · have hnot : ∀ n, s ∉ T n := fun n hmem => hs (hT_sub n hmem)
        have hzero : (fun n => (T n).indicator μ' s) = fun _ => (Ioo p q).indicator μ' s := by
          ext n
          simp [Set.indicator_apply, hs, hnot n]
        rw [hzero]
        exact tendsto_const_nhds
  let f : ℝ → ℝ := fun y => 2 * cs ^ 2 * y + L ^ 2 / (4 * Real.pi ^ 2) - G * y ^ 2
  have hf_cont : Continuous f :=
    ((continuous_const.mul continuous_id).add continuous_const).sub
      (continuous_const.mul (continuous_pow 2))
  have hf_neg : f (bundleMass μ p q) < 0 := by
    dsimp only [f]
    linarith
  have hev_neg : ∀ᶠ n in atTop, f (∫ s in T n, μ' s) < 0 :=
    ((hf_cont.tendsto _).comp hT_tendsto).eventually (Iio_mem_nhds hf_neg)
  have hev_mass : ∀ᶠ n in atTop, bundleMass μ p q - ε < ∫ s in T n, μ' s :=
    hT_tendsto.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨N, hN_neg, hN_mass⟩ := (hev_neg.and hev_mass).exists
  obtain ⟨χ, hχ⟩ := exists_switch (div_pos hL (by positivity : (0 : ℝ) < 2 * B₀))
  obtain ⟨C, r₁, hC, hr₁, hsqueezed⟩ :=
    squeezed_filament (m := m) hG hcs hPe hB₀ hL (hσ₀ N) (hσ₁ N) hχ hμ'₀ hμ'm hμ'_int hadm'
      (hT_meas N) (fun _ hs => hs.2) (fun _ hs => hs.1)
  let r₀ : ℝ := C * r₁
  have hr₀ : 0 < r₀ := mul_pos hC hr₁
  let α : ℝ := f (∫ s in T N, μ' s)
  have hα : α < 0 := hN_neg
  have hpick : ∀ r : ℝ, r ∈ Ioo 0 r₀ →
      ∃ st : (E2 → ℝ) × (E2 → E2),
        IsFilament B₀ μ' st.1 (filField B₀ L (r / C) χ) st.2 (filMap B₀ L m (r / C) χ) ∧
        ∫ s in T N, μ' s ≤
          ∫ y in Metric.closedBall 0 r ∩ {y | lineLabel B₀ (filMap B₀ L m (r / C) χ) y ∈ Icc p q}, st.1 y ∧
        filamentEnergy G cs Pe 1 1 B₀ st.1 (filField B₀ L (r / C) χ) ≤
          Real.log (1 / (r / C)) * α + C := by
    intro r hr
    have hr'_pos : 0 < r / C := div_pos hr.1 hC
    have hr'_lt : r / C < r₁ := (div_lt_iff₀ hC).mpr (by rw [mul_comm]; exact hr.2)
    obtain ⟨ρr, Xr, hfil, hmass, henergy⟩ := hsqueezed (r / C) hr'_pos hr'_lt
    refine ⟨(ρr, Xr), hfil, ?_, henergy⟩
    rwa [mul_div_cancel₀ r hC.ne', hmp, hmq] at hmass
  let ρ : ℝ → E2 → ℝ := fun r => if hr : r ∈ Ioo 0 r₀ then (hpick r hr).choose.1 else 0
  let B : ℝ → E2 → E2 := fun r => filField B₀ L (r / C) χ
  let X : ℝ → E2 → E2 := fun r => if hr : r ∈ Ioo 0 r₀ then (hpick r hr).choose.2 else id
  let Y : ℝ → E2 → E2 := fun r => filMap B₀ L m (r / C) χ
  have hfil_all : ∀ r ∈ Ioo 0 r₀, IsFilament B₀ μ (ρ r) (B r) (X r) (Y r) := fun r hr => by
    simp only [ρ, B, X, Y, dif_pos hr]
    exact isFilament_of_ae (hpick r hr).choose_spec.1
  refine ⟨ρ, B, X, Y, r₀, hr₀, hfil_all, ?_, ?_⟩
  · intro r hr
    refine ⟨0, ?_⟩
    simp only [ρ, Y, dif_pos hr]
    exact hN_mass.le.trans (hpick r hr).choose_spec.2.1
  · let D : ℝ := cs ^ 2 * (∫ s, μ s) * Real.log ρs + G * (∫ s, μ s) ^ 2 * Real.log ls
    have hIoo_mem : Ioo (0 : ℝ) r₀ ∈ 𝓝[>] (0 : ℝ) := by
      rw [← Set.Ioi_inter_Iio]
      exact Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr₀))
    have hle : (fun r => filamentEnergy G cs Pe ρs ls B₀ (ρ r) (B r)) ≤ᶠ[𝓝[>] 0]
        fun r => Real.log (C * r⁻¹) * α + (C - D) := by
      filter_upwards [hIoo_mem] with r hr
      have hunits := filamentEnergy_units (G := G) (cs := cs) (Pe := Pe) hρs hls (hfil_all r hr)
      have htot := filament_total_mass hμ (hfil_all r hr)
      have hbd : filamentEnergy G cs Pe 1 1 B₀ (ρ r) (B r) ≤ Real.log (1 / (r / C)) * α + C := by
        simp only [ρ, B, dif_pos hr]
        exact (hpick r hr).choose_spec.2.2
      have hdiv : 1 / (r / C) = C * r⁻¹ := by
        rw [one_div_div, div_eq_mul_inv]
      rw [hdiv] at hbd
      rw [hunits, htot]
      dsimp only [D]
      linarith
    have h_log : Tendsto (fun r : ℝ => Real.log (C * r⁻¹)) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hC)
    have hbound_atBot : Tendsto (fun r : ℝ => Real.log (C * r⁻¹) * α + (C - D)) (𝓝[>] 0) atBot := by
      rw [tendsto_atBot]
      intro b
      have hev := (tendsto_atTop.mp h_log) ((b - (C - D)) / α)
      filter_upwards [hev] with r hr
      have hmul : Real.log (C * r⁻¹) * α ≤ ((b - (C - D)) / α) * α :=
        mul_le_mul_of_nonpos_right hr hα.le
      rw [div_mul_cancel₀ _ hα.ne] at hmul
      linarith
    exact tendsto_atBot_mono' (𝓝[>] 0) hle hbound_atBot

end MagneticThreshold

end
