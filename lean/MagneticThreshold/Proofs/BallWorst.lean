/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import MagneticThreshold.Defs.Further
public import MagneticThreshold.Proofs.GravWeak

/-! # Among sets of given volume the ball is the worst for 1/r² -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace MagneticThreshold

private lemma lintegral_union_disj {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (hd : Disjoint s t) (ht : MeasurableSet t) (f : α → ℝ≥0∞) :
    ∫⁻ a in s ∪ t, f a ∂μ = (∫⁻ a in s, f a ∂μ) + ∫⁻ a in t, f a ∂μ := by
  first
  | exact lintegral_union hd ht
  | exact lintegral_union ht hd

private lemma mem_ball_zero_E3 {x : E3} {r : ℝ} :
    x ∈ Metric.ball (0 : E3) r ↔ ‖x‖ < r := by
  change dist x 0 < r ↔ ‖x‖ < r
  rw [dist_eq_norm, sub_zero]

private lemma volume_ball_E3 (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (4 / 3 * Real.pi * r ^ 3) := by
  rw [EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hr]
  have h3 : (0 : ℝ) < 3 := by norm_num
  have h3' : (0 : ℝ) ≤ 3 := by norm_num
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have hpi : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  simp only [ENNReal.ofReal_mul, ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow,
    hr, hpi, h4, h3, h3', div_nonneg, mul_nonneg, pow_nonneg, ENNReal.ofReal_ofNat]
  simp only [div_eq_mul_inv]
  ring

private lemma lintegral_ball_inv_sq {R : ℝ} (hR : 0 < R) :
    ∫⁻ x in Metric.ball (0 : E3) R, ENNReal.ofReal (1 / ‖x‖ ^ 2) =
      ENNReal.ofReal (4 * Real.pi * R) := by
  let D : Set E3 := Metric.ball (0 : E3) R
  let g : E3 → ℝ := fun x => 1 / ‖x‖ ^ 2
  have hg_meas : Measurable g := measurable_const.div (measurable_norm.pow_const 2)
  let P : Set (E3 × ℝ) := {p | p.2 < g p.1}
  have hP : MeasurableSet P := measurableSet_lt measurable_snd (hg_meas.comp measurable_fst)
  have hlayer (x : E3) :
      ENNReal.ofReal (g x) = ∫⁻ t in Ioi (0 : ℝ), P.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) := by
    have hset : {t : ℝ | (x, t) ∈ P} ∩ Ioi 0 = Ioo 0 (g x) := by
      ext t; simp [P, mem_Ioo, mem_Ioi, and_comm]
    have hmeas_t : MeasurableSet {t : ℝ | (x, t) ∈ P} := by
      have h : {t : ℝ | (x, t) ∈ P} = {t : ℝ | t < g x} := by ext t; simp [P]
      rw [h]
      exact measurableSet_lt measurable_id measurable_const
    calc ENNReal.ofReal (g x)
        = ENNReal.ofReal (g x - 0) := by rw [sub_zero]
      _ = volume (Ioo 0 (g x)) := Real.volume_Ioo.symm
      _ = volume ({t : ℝ | (x, t) ∈ P} ∩ Ioi 0) := by rw [hset]
      _ = (volume.restrict (Ioi (0 : ℝ))) {t : ℝ | (x, t) ∈ P} :=
            (Measure.restrict_apply hmeas_t).symm
      _ = ∫⁻ t in Ioi (0 : ℝ), {t : ℝ | (x, t) ∈ P}.indicator (fun _ => (1 : ℝ≥0∞)) t := by
            rw [lintegral_indicator hmeas_t, setLIntegral_one]
      _ = ∫⁻ t in Ioi (0 : ℝ), P.indicator (fun _ => (1 : ℝ≥0∞)) (x, t) := by
            congr 1
  have hP_aem : AEMeasurable
      (Function.uncurry fun x t => P.indicator (fun _ => (1 : ℝ≥0∞)) (x, t))
      ((volume.restrict D).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (measurable_const.indicator hP).aemeasurable
  have hswap : ∫⁻ x in D, ENNReal.ofReal (g x) =
      ∫⁻ t in Ioi (0 : ℝ), volume (D ∩ {x : E3 | t < g x}) := by
    simp_rw [hlayer]
    rw [lintegral_lintegral_swap hP_aem]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    have hmeas_x : MeasurableSet {x : E3 | t < g x} :=
      measurableSet_lt measurable_const hg_meas
    calc ∫⁻ x in D, P.indicator (fun _ => (1 : ℝ≥0∞)) (x, t)
        = ∫⁻ x in D, {x : E3 | t < g x}.indicator (fun _ => (1 : ℝ≥0∞)) x := by
            congr 1
      _ = (volume.restrict D) {x : E3 | t < g x} := by
            rw [lintegral_indicator hmeas_x, setLIntegral_one]
      _ = volume ({x : E3 | t < g x} ∩ D) := Measure.restrict_apply hmeas_x
      _ = volume (D ∩ {x : E3 | t < g x}) := by rw [inter_comm]
  let a : ℝ := 1 / R ^ 2
  have ha : 0 < a := by positivity
  have hsplit : Ioi (0 : ℝ) = Ioc 0 a ∪ Ioi a := by
    ext t; simp only [mem_union, mem_Ioc, mem_Ioi]
    constructor
    · intro ht
      by_cases hta : t ≤ a
      · exact Or.inl ⟨ht, hta⟩
      · exact Or.inr (lt_of_not_ge hta)
    · rintro (⟨ht, _⟩ | hta)
      · exact ht
      · exact ha.trans hta
  have hdisj : Disjoint (Ioc 0 a) (Ioi a) :=
    Set.disjoint_left.mpr fun t h1 h2 => not_lt_of_ge h1.2 h2
  have hIoc : ∫⁻ t in Ioc 0 a, volume (D ∩ {x : E3 | t < g x}) =
      ENNReal.ofReal (4 / 3 * Real.pi * R) := by
    have hcongr : ∫⁻ t in Ioc 0 a, volume (D ∩ {x : E3 | t < g x}) =
        ∫⁻ _ in Ioc 0 a, ENNReal.ofReal (4 / 3 * Real.pi * R ^ 3) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hset : D ∩ {x : E3 | t < g x} = D \ {0} := by
        ext x
        simp only [mem_inter_iff, mem_setOf_eq, mem_diff, mem_singleton_iff]
        constructor
        · rintro ⟨hxD, htg⟩
          refine ⟨hxD, ?_⟩
          intro hx0
          subst hx0
          simp only [g, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            div_zero] at htg
          linarith [ht.1]
        · rintro ⟨hxD, hx0⟩
          refine ⟨hxD, ?_⟩
          have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have hxR : ‖x‖ < R := mem_ball_zero_E3.mp hxD
          have hsq : ‖x‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith) hxR
          have hinv : a < g x := one_div_lt_one_div_of_lt (sq_pos_of_pos hn) hsq
          exact lt_of_le_of_lt ht.2 hinv
      rw [hset, measure_diff_null (measure_singleton (0 : E3))]
      dsimp only [D]
      exact volume_ball_E3 0 hR.le
    rw [hcongr, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [a]
    have hRne : R ≠ 0 := hR.ne'
    field_simp <;> ring
  have hIoi : ∫⁻ t in Ioi a, volume (D ∩ {x : E3 | t < g x}) =
      ENNReal.ofReal (8 / 3 * Real.pi * R) := by
    have hcongr : ∫⁻ t in Ioi a, volume (D ∩ {x : E3 | t < g x}) =
        ∫⁻ t in Ioi a, ENNReal.ofReal (4 / 3 * Real.pi) * ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hta : 1 / R ^ 2 < t := ht
      have ht0 : 0 < t := ha.trans hta
      have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht0
      have hinv_lt : 1 / √t < R := by
        have h1 : 1 < R ^ 2 * t := by
          rw [mul_comm]
          exact (div_lt_iff₀ (sq_pos_of_pos hR)).mp hta
        have h3 : 1 < R * √t := by
          set X := R * √t
          have hX : 0 < X := mul_pos hR hsqrt_pos
          have hX2 : (1 : ℝ) ^ 2 < X ^ 2 := by
            dsimp [X]
            rw [one_pow, mul_pow, Real.sq_sqrt ht0.le]
            exact h1
          nlinarith
        exact (div_lt_iff₀ hsqrt_pos).mpr h3
      have hset : D ∩ {x : E3 | t < g x} = Metric.ball (0 : E3) (1 / √t) \ {0} := by
        ext x
        simp only [mem_inter_iff, mem_setOf_eq, mem_diff, mem_singleton_iff,
          mem_ball_zero_E3, D]
        constructor
        · rintro ⟨_, htg⟩
          have hx0 : x ≠ 0 := by
            intro hx0
            subst hx0
            simp only [g, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              div_zero] at htg
            linarith
          have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have h1 : t * ‖x‖ ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hn)).mp htg
          have h2 : ‖x‖ * √t < 1 := by
            set X := ‖x‖ * √t
            have hX : 0 ≤ X := mul_nonneg hn.le hsqrt_pos.le
            have hX2 : X ^ 2 < (1 : ℝ) ^ 2 := by
              dsimp [X]
              rw [one_pow, mul_pow, Real.sq_sqrt ht0.le, mul_comm]
              exact h1
            nlinarith
          exact ⟨(lt_div_iff₀ hsqrt_pos).mpr h2, hx0⟩
        · rintro ⟨hx_lt, hx0⟩
          refine ⟨hx_lt.trans hinv_lt, ?_⟩
          have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
          have h2 : ‖x‖ * √t < 1 := (lt_div_iff₀ hsqrt_pos).mp hx_lt
          have h1 : t * ‖x‖ ^ 2 < 1 := by
            have hsq : (‖x‖ * √t) ^ 2 < (1 : ℝ) ^ 2 := by
              set X := ‖x‖ * √t
              have hX : 0 ≤ X := mul_nonneg hn.le hsqrt_pos.le
              nlinarith
            rw [one_pow, mul_pow, Real.sq_sqrt ht0.le, mul_comm] at hsq
            exact hsq
          exact (lt_div_iff₀ (sq_pos_of_pos hn)).mpr h1
      have hrpow : (1 / √t) ^ 3 = t ^ (-(3 / 2 : ℝ)) := by
        rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
          ← Real.rpow_mul ht0.le, ← Real.rpow_neg ht0.le]
        congr 1; norm_num
      rw [hset, measure_diff_null (measure_singleton (0 : E3)),
        volume_ball_E3 0 (by positivity), hrpow, ENNReal.ofReal_mul (by positivity)]
    have hint_rpow : ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) =
        ENNReal.ofReal (2 * R) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_of_lt (by norm_num) ha)
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact Real.rpow_nonneg (ha.trans ht).le _)]
      rw [integral_Ioi_rpow_of_lt (by norm_num) ha]
      congr 1
      have hpow : a ^ (-(3 / 2 : ℝ) + 1) = R := by
        have h1 : -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) := by norm_num
        rw [h1]
        dsimp [a]
        rw [one_div, Real.inv_rpow (sq_nonneg R), Real.rpow_neg (sq_nonneg R), inv_inv,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq hR.le]
      rw [hpow]
      ring
    rw [hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hint_rpow,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  change ∫⁻ x in D, ENNReal.ofReal (g x) = _
  rw [hswap, hsplit, lintegral_union_disj hdisj measurableSet_Ioi, hIoc, hIoi,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma norm_gravIntegrand {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (x y : E3) :
    ‖(ρ y / ‖x - y‖ ^ 3) • (x - y)‖ = ρ y * (1 / ‖x - y‖ ^ 2) := by
  by_cases hxy : x = y
  · subst hxy; simp
  · have hn : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hn' : ‖x - y‖ ≠ 0 := hn.ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hρ₀ y) (by positivity))]
    field_simp <;> ring

theorem lintegral_inv_sq_le {S : Set E3} (hS : MeasurableSet S) {R : ℝ} (hR : 0 < R) (hvol : volume S ≤ volume (Metric.ball (0 : E3) R)) (y : E3) :
    ∫⁻ x in S, ENNReal.ofReal (1 / ‖x - y‖ ^ 2) ≤ ENNReal.ofReal (4 * Real.pi * R) := by
  let T : Set E3 := (fun x => x + y) ⁻¹' S
  have hT : MeasurableSet T := hS.preimage (measurable_add_const y)
  have hvolT : volume T = volume S := by
    calc volume T
        = ∫⁻ _ in T, 1 := (setLIntegral_one T).symm
      _ = ∫⁻ x, T.indicator (fun _ => (1 : ℝ≥0∞)) x := (lintegral_indicator hT _).symm
      _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) (x + y) := by
          congr 1
      _ = ∫⁻ x, S.indicator (fun _ => (1 : ℝ≥0∞)) x := lintegral_add_right_eq_self _ y
      _ = ∫⁻ _ in S, 1 := lintegral_indicator hS _
      _ = volume S := setLIntegral_one S
  have hint_eq : ∫⁻ x in S, ENNReal.ofReal (1 / ‖x - y‖ ^ 2) =
      ∫⁻ x in T, ENNReal.ofReal (1 / ‖x‖ ^ 2) := by
    symm
    calc ∫⁻ x in T, ENNReal.ofReal (1 / ‖x‖ ^ 2)
        = ∫⁻ x, T.indicator (fun x => ENNReal.ofReal (1 / ‖x‖ ^ 2)) x :=
            (lintegral_indicator hT _).symm
      _ = ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (1 / ‖z - y‖ ^ 2)) (x + y) := by
          congr 1; ext x
          by_cases hx : x + y ∈ S <;> simp [T, Set.indicator, hx]
      _ = ∫⁻ x, S.indicator (fun z => ENNReal.ofReal (1 / ‖z - y‖ ^ 2)) x :=
          lintegral_add_right_eq_self _ y
      _ = ∫⁻ x in S, ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := lintegral_indicator hS _
  rw [hint_eq, ← lintegral_ball_inv_sq hR]
  let D : Set E3 := Metric.ball (0 : E3) R
  have hD : MeasurableSet D := Metric.isOpen_ball.measurableSet
  let k : E3 → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / ‖x‖ ^ 2)
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / R ^ 2)
  have hT_eq : T = (T ∩ D) ∪ (T \ D) := (inter_union_diff T D).symm
  have hT_disj : Disjoint (T ∩ D) (T \ D) :=
    disjoint_sdiff_self_right.mono_left inter_subset_right
  have hD_eq : D = (T ∩ D) ∪ (D \ T) := by
    rw [inter_comm]; exact (inter_union_diff D T).symm
  have hD_disj : Disjoint (T ∩ D) (D \ T) :=
    disjoint_sdiff_self_right.mono_left inter_subset_left
  have hvol_T : volume T = volume (T ∩ D) + volume (T \ D) := by
    rw [← measure_union hT_disj (hT.diff hD), inter_union_diff]
  have hvol_D : volume D = volume (T ∩ D) + volume (D \ T) := by
    rw [← measure_union hD_disj (hD.diff hT), inter_comm T D, inter_union_diff]
  have hTD_ne_top : volume (T ∩ D) ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  have hdiff_le : volume (T \ D) ≤ volume (D \ T) := by
    rw [← ENNReal.add_le_add_iff_left hTD_ne_top, ← hvol_T, ← hvol_D, hvolT]
    exact hvol
  have hle_T : ∫⁻ x in T \ D, k x ≤ c * volume (T \ D) := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hT.diff hD)] with x hx
    have hRx : R ≤ ‖x‖ := not_lt.mp (by simpa [D, mem_ball_zero_E3] using hx.2)
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (sq_pos_of_pos hR) (sq_le_sq' (by linarith) hRx)
  have hne : ∀ᵐ x : E3, x ≠ 0 := by
    rw [ae_iff]
    simpa using (measure_singleton (0 : E3))
  have hle_D : c * volume (D \ T) ≤ ∫⁻ x in D \ T, k x := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (hD.diff hT), ae_restrict_of_ae hne] with x hx hx0
    have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hnorm_lt : ‖x‖ < R := mem_ball_zero_E3.mp hx.1
    apply ENNReal.ofReal_le_ofReal
    exact one_div_le_one_div_of_le (sq_pos_of_pos hnorm_pos) (sq_le_sq' (by linarith) hnorm_lt.le)
  have hlint_T : ∫⁻ x in T, k x = (∫⁻ x in T ∩ D, k x) + ∫⁻ x in T \ D, k x := by
    conv_lhs => rw [hT_eq]
    exact lintegral_union_disj hT_disj (hT.diff hD) k
  have hlint_D : ∫⁻ x in D, k x = (∫⁻ x in T ∩ D, k x) + ∫⁻ x in D \ T, k x := by
    conv_lhs => rw [hD_eq]
    exact lintegral_union_disj hD_disj (hD.diff hT) k
  change ∫⁻ x in T, k x ≤ ∫⁻ x in D, k x
  rw [hlint_T, hlint_D]
  refine add_le_add le_rfl ?_
  calc ∫⁻ x in T \ D, k x
      ≤ c * volume (T \ D) := hle_T
    _ ≤ c * volume (D \ T) := by gcongr
    _ ≤ ∫⁻ x in D \ T, k x := hle_D

theorem setIntegral_gravField_le {G : ℝ} (hG : 0 < G) {ρ : E3 → ℝ} (hρ₀ : ∀ x, 0 ≤ ρ x) (hρ : Integrable ρ) {S : Set E3}
    (hS : NullMeasurableSet S volume) {R : ℝ} (hR : 0 < R) (hvol : volume S ≤ volume (Metric.ball (0 : E3) R)) :
    IntegrableOn (gravField G ρ) S ∧ ∫ x in S, ‖gravField G ρ x‖ ≤ 4 * Real.pi * G * (∫ x, ρ x) * R := by
  let _ := hS
  let S₀ : Set E3 := toMeasurable volume S
  have hS₀ : MeasurableSet S₀ := measurableSet_toMeasurable volume S
  have hvol₀ : volume S₀ ≤ volume (Metric.ball (0 : E3) R) := by
    rwa [measure_toMeasurable]
  let ρ' := hρ.aemeasurable.mk ρ
  have hρ'_meas : Measurable ρ' := hρ.aemeasurable.measurable_mk
  have hρ_eq : ρ =ᵐ[volume] ρ' := hρ.aemeasurable.ae_eq_mk
  have hmeas_prod : Measurable (fun p : E3 × E3 =>
      ENNReal.ofReal (ρ' p.2) * ENNReal.ofReal (1 / ‖p.1 - p.2‖ ^ 2)) :=
    (ENNReal.measurable_ofReal.comp (hρ'_meas.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp
        (measurable_const.div (((measurable_fst.sub measurable_snd).norm).pow_const 2)))
  have hprod_aem : AEMeasurable
      (Function.uncurry fun x y : E3 =>
        ENNReal.ofReal (ρ' y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2))
      ((volume.restrict S₀).prod volume) :=
    hmeas_prod.aemeasurable
  have hfin_lint : ∫⁻ x in S, ENNReal.ofReal ‖gravField G ρ x‖ ≤
      ENNReal.ofReal (4 * Real.pi * G * (∫ x, ρ x) * R) := by
    calc ∫⁻ x in S, ENNReal.ofReal ‖gravField G ρ x‖
        ≤ ∫⁻ x in S₀, ENNReal.ofReal ‖gravField G ρ x‖ :=
          lintegral_mono_set (subset_toMeasurable volume S)
      _ ≤ ∫⁻ x in S₀, ENNReal.ofReal G *
            ∫⁻ y, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae (grav_integrable G hρ).2.1] with x hx
          calc ENNReal.ofReal ‖gravField G ρ x‖
              = ENNReal.ofReal (G * ‖∫ y, (ρ y / ‖x - y‖ ^ 3) • (x - y)‖) := by
                  simp only [gravField, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hG]
            _ ≤ ENNReal.ofReal (G * ∫ y, ‖(ρ y / ‖x - y‖ ^ 3) • (x - y)‖) :=
                  ENNReal.ofReal_le_ofReal
                    (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hG.le)
            _ = ENNReal.ofReal G * ENNReal.ofReal (∫ y, ‖(ρ y / ‖x - y‖ ^ 3) • (x - y)‖) :=
                  ENNReal.ofReal_mul hG.le
            _ = ENNReal.ofReal G * ∫⁻ y, ENNReal.ofReal ‖(ρ y / ‖x - y‖ ^ 3) • (x - y)‖ := by
                  rw [ofReal_integral_eq_lintegral_ofReal hx.norm
                    (Eventually.of_forall fun _ => norm_nonneg _)]
            _ = ENNReal.ofReal G *
                  ∫⁻ y, ENNReal.ofReal (ρ y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := by
                  congr 1; apply lintegral_congr; intro y
                  rw [norm_gravIntegrand hρ₀ x y, ENNReal.ofReal_mul (hρ₀ y)]
            _ = ENNReal.ofReal G *
                  ∫⁻ y, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := by
                  congr 1; apply lintegral_congr_ae
                  filter_upwards [hρ_eq] with y hy
                  rw [hy]
      _ = ENNReal.ofReal G *
            ∫⁻ x in S₀, ∫⁻ y, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal G *
            ∫⁻ y, ∫⁻ x in S₀, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := by
          rw [lintegral_lintegral_swap hprod_aem]
      _ = ENNReal.ofReal G *
            ∫⁻ y, ENNReal.ofReal (ρ' y) * ∫⁻ x in S₀, ENNReal.ofReal (1 / ‖x - y‖ ^ 2) := by
          congr 1; apply lintegral_congr; intro y
          exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal G *
            ∫⁻ y, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (4 * Real.pi * R) := by
          gcongr
          exact lintegral_inv_sq_le hS₀ hR hvol₀ y
      _ = ENNReal.ofReal G *
            (ENNReal.ofReal (4 * Real.pi * R) * ∫⁻ y, ENNReal.ofReal (ρ' y)) := by
          congr 1
          calc ∫⁻ y, ENNReal.ofReal (ρ' y) * ENNReal.ofReal (4 * Real.pi * R)
              = ∫⁻ y, ENNReal.ofReal (4 * Real.pi * R) * ENNReal.ofReal (ρ' y) :=
                  lintegral_congr fun y => mul_comm _ _
            _ = ENNReal.ofReal (4 * Real.pi * R) * ∫⁻ y, ENNReal.ofReal (ρ' y) :=
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal G *
            (ENNReal.ofReal (4 * Real.pi * R) * ∫⁻ y, ENNReal.ofReal (ρ y)) := by
          congr 2
          apply lintegral_congr_ae
          filter_upwards [hρ_eq] with y hy
          exact congrArg ENNReal.ofReal hy.symm
      _ = ENNReal.ofReal G *
            (ENNReal.ofReal (4 * Real.pi * R) * ENNReal.ofReal (∫ y, ρ y)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hρ (Eventually.of_forall hρ₀)]
      _ = ENNReal.ofReal (4 * Real.pi * G * (∫ y, ρ y) * R) := by
          have hpiR : 0 ≤ 4 * Real.pi * R := by positivity
          rw [← ENNReal.ofReal_mul hpiR, ← ENNReal.ofReal_mul hG.le]
          congr 1; ring
  have hfin_norm : HasFiniteIntegral (fun x => ‖gravField G ρ x‖) (volume.restrict S) :=
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => norm_nonneg _)).mpr
      (lt_of_le_of_lt hfin_lint ENNReal.ofReal_lt_top)
  have hint : IntegrableOn (gravField G ρ) S :=
    ⟨(grav_integrable G hρ).2.2.2.aestronglyMeasurable.restrict,
      hfin_norm.mono' (Eventually.of_forall fun _ => le_rfl)⟩
  have hRHS_nn : 0 ≤ 4 * Real.pi * G * (∫ x, ρ x) * R := by
    have hI : 0 ≤ ∫ x, ρ x := integral_nonneg hρ₀
    positivity
  have hbound : ∫ x in S, ‖gravField G ρ x‖ ≤ 4 * Real.pi * G * (∫ x, ρ x) * R := by
    rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn,
      ofReal_integral_eq_lintegral_ofReal hint.norm
        (Eventually.of_forall fun _ => norm_nonneg _)]
    exact hfin_lint
  exact ⟨hint, hbound⟩

end MagneticThreshold

end
