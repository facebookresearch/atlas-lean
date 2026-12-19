/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import MathlibExt.Probability.Process.BrownianBridgeBarrierCrossing
import Mathlib.Topology.Order.IsLUB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform error of polygonal interpolation of Brownian motion

On each mesh interval the difference between the path and its chord is a pinned bridge.
The one-sided bridge errors have an exact product law. Upper and lower tails from this law
localize the squared *absolute* uniform error near its logarithmic center; integrating the
tails gives the leading constant for the expected uniform error.
-/

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal ENNReal ProbabilityTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- **Uniform Brownian interpolation error.** For $n\ge1$, this is the supremum of the
absolute difference between the Brownian path on $[0,1]$ and its linear interpolant at the
$n+1$ times $i/n$, including both endpoints.

Source: B. Brown, M. Griebel, F. Kuo and I. Sloan, *On the expected uniform error of Brownian
motion approximated by the Lévy–Ciesielski construction*, [§1, (1.1)–(1.3), p. 2](https://arxiv.org/pdf/1706.00915v3#page=2),
for the dyadic polygonal interpolant; this definition allows any positive mesh count. -/
@[expose] public noncomputable def brownianMeshError (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let h := (1 : ℝ≥0) / n
  ⨆ i : Fin n, ⨆ t : Icc (0 : ℝ≥0) h,
    |B (i.val * h + t) ω - B (i.val * h) ω - ((t.val : ℝ) / h) *
      (B (i.val * h + h) ω - B (i.val * h) ω)|

namespace MeshError
noncomputable section

variable {ω : Ω}

private abbrev K (h : ℝ≥0) := Icc (0 : ℝ≥0) h
private instance (h : ℝ≥0) : Nonempty (K h) := ⟨⟨0, le_rfl, zero_le⟩⟩
private abbrev sample (h : ℝ≥0) := TopologicalSpace.denseSeq (K h)
private def res (B : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (i : ℕ) (t : K h) (ω : Ω) :=
  B (i * h + t) ω - B (i * h) ω - ((t.val : ℝ) / h) * (B (i * h + h) ω - B (i * h) ω)
private def good (B : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (i : ℕ) (x : ℝ) :=
  {ω | ∀ j : ℕ, res B h i (sample h j) ω ≤ x}
private def allGood (B : ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (n : ℕ) (x : ℝ) :=
  {ω | ∀ (i : ℕ), i < n → ω ∈ good B h i x}

omit [MeasurableSpace Ω] in
private lemma cres (hw : Continuous (B · ω)) (h : ℝ≥0) (i : ℕ) : Continuous (res B h i · ω) := by
  dsimp [res]; fun_prop

omit [MeasurableSpace Ω] in
private lemma all_times (hw : Continuous (B · ω)) (h : ℝ≥0) (i : ℕ) (x : ℝ) :
    ω ∈ good B h i x ↔ ∀ u : K h, res B h i u ω ≤ x := by
  refine ⟨fun hg u ↦ ?_, fun hg j ↦ hg _⟩
  exact (TopologicalSpace.denseRange_denseSeq (K h)).induction_on (p := fun t ↦ res B h i t ω ≤ x)
    u (isClosed_le (cres hw h i) continuous_const) hg

private lemma good_null (hB : IsBrownianReal B P) (h : ℝ≥0) (i : ℕ) (x : ℝ) :
    NullMeasurableSet (good B h i x) P := by
  simp only [good, ofPred_forall]; apply NullMeasurableSet.iInter; intro j
  exact nullMeasurableSet_le (((hB.aemeasurable _).sub (hB.aemeasurable _)).sub
    (aemeasurable_const.mul ((hB.aemeasurable _).sub (hB.aemeasurable _)))) aemeasurable_const

private lemma one_cell (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous (B · ω))
    {h : ℝ≥0} (hh : 0 < h) (i : ℕ) {x : ℝ} (hx : 0 < x) :
    P.real (good B h i x) = 1 - exp (-(2 * x ^ 2) / (h : ℝ)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let W (t : ℝ≥0) (ω : Ω) := B (i * h + t) ω - B (i * h) ω
  have hw : IsBrownianReal W P := hB.shift _
  have hwc (ω) : Continuous (W · ω) := by dsimp [W]; fun_prop
  have ht := ((hw.bridge_barrier_crossing hwc).1 h hh 0 0 x hx hx).2.1
  have he : (good B h i x)ᶜ = {ω | x < ⨆ u : K h, res B h i u ω} := by
    ext ω; have hb := (isCompact_range (cres (hc ω) h i)).bddAbove
    simp only [mem_compl_iff, all_times (hc ω), mem_ofPred_eq, ← ciSup_le_iff hb, not_le]
  have ht' : P.real (good B h i x)ᶜ = exp (-(2 * x ^ 2) / (h : ℝ)) := by
    rw [he]; simpa [res, W, pow_two, mul_assoc] using ht
  rw [measureReal_compl₀ (good_null hB h i x), probReal_univ] at ht'; linarith

private lemma cell_law (hB : IsBrownianReal B P) {h : ℝ≥0} (hh : 0 < h) (i : ℕ)
    {x : ℝ} (hx : 0 < x) : P.real (good B h i x) = 1 - exp (-(2 * x ^ 2) / (h : ℝ)) := by
  obtain ⟨s, hs, _, hsc⟩ := hB.cont.exists_measurable_mem
  let W (t : ℝ≥0) := s.indicator (B t)
  have he : ∀ᵐ ω ∂P, ∀ t, W t ω = B t ω :=
    (show ∀ᵐ ω ∂P, ω ∈ s from hs).mono fun ω hw t ↦ indicator_of_mem hw _
  have hc (ω) : Continuous (W · ω) := by
    by_cases hw : ω ∈ s
    · simpa only [W, indicator_of_mem hw] using hsc ω hw
    · simpa only [W, indicator_of_notMem hw] using
        (continuous_const : Continuous (fun _ : ℝ≥0 ↦ (0 : ℝ)))
  have hW : IsBrownianReal W P :=
    ⟨hB.toIsPreBrownianReal.congr (fun t ↦ he.mono fun _ h ↦ (h t).symm), ae_of_all _ hc⟩
  rw [← one_cell hW hc hh i hx]; apply measureReal_congr
  filter_upwards [he] with ω hω; simp only [good, mem_ofPred_eq, res, hω]

private lemma product_law (hB : IsBrownianReal B P) {h : ℝ≥0} (hh : 0 < h) {x : ℝ}
    (hx : 0 < x) (n : ℕ) : P.real (allGood B h n x) = (1 - exp (-(2 * x ^ 2) / (h : ℝ))) ^ n := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  induction n with
  | zero => simp [allGood]
  | succ n ih =>
    let u : ℝ≥0 := n * h
    let F (ω : Ω) (t : ℝ≥0) := B (u + t) ω - B u ω
    let H (ω : Ω) (t : Iic u) := B t ω
    have hf : MeasurableSet[MeasurableSpace.comap F inferInstance] (good B h n x) := by
      simp only [good, ofPred_forall]; apply MeasurableSet.iInter; intro j
      have hm (t : ℝ≥0) := (measurable_pi_apply t).comp (comap_measurable F)
      exact measurableSet_le ((hm (sample h j)).sub (measurable_const.mul (hm h))) measurable_const
    have hp : MeasurableSet[MeasurableSpace.comap H inferInstance] (allGood B h n x) := by
      simp only [allGood, good, ofPred_forall]
      apply MeasurableSet.iInter; intro i; apply MeasurableSet.iInter; intro hi
      apply MeasurableSet.iInter; intro j
      have he : (i : ℝ≥0) * h + h ≤ u := by
        rw [← add_one_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) zero_le
      have hl : (i : ℝ≥0) * h ≤ u := le_trans (le_add_of_nonneg_right zero_le) he
      have ht : (i : ℝ≥0) * h + (sample h j).val ≤ u :=
        le_trans (by gcongr; exact (sample h j).2.2) he
      have hm (t : ℝ≥0) (ht : t ≤ u) : Measurable[MeasurableSpace.comap H inferInstance] (B t) :=
        (measurable_pi_apply (⟨t, ht⟩ : Iic u)).comp (comap_measurable H)
      exact measurableSet_le (((hm _ ht).sub (hm _ hl)).sub (measurable_const.mul
        ((hm _ he).sub (hm _ hl)))) measurable_const
    have hi := (hB.indepFun_shift u).meas_inter hf hp
    have he : allGood B h (n + 1) x = good B h n x ∩ allGood B h n x := by
      ext ω; simp only [allGood, mem_ofPred_eq, mem_inter_iff, Nat.lt_succ_iff]
      exact ⟨fun h ↦ ⟨h n le_rfl, fun i hi ↦ h i hi.le⟩, fun ⟨hn, hp⟩ i hi ↦
        hi.eq_or_lt.elim (fun e ↦ e ▸ hn) (hp i)⟩
    rw [he, measureReal_def, hi, ENNReal.toReal_mul]
    change P.real (good B h n x) * P.real (allGood B h n x) = _
    rw [cell_law hB hh n hx, ih, pow_succ _ n, mul_comm]

omit [MeasurableSpace Ω] in
private lemma uniform_le (hc : Continuous (B · ω)) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    brownianMeshError B n ω ≤ x ↔ ω ∈ allGood B (1 / n) n x ∩ allGood (-B) (1 / n) n x := by
  let h := (1 : ℝ≥0) / n
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he (i : ℕ) : (∀ u : K h, |res B h i u ω| ≤ x) ↔
      ω ∈ good B h i x ∧ ω ∈ good (-B) h i x := by
    rw [all_times hc, all_times hc.neg]
    have hr (u : K h) : res (-B) h i u ω = - res B h i u ω := by dsimp [res]; ring
    simp only [hr, abs_le, neg_le]; constructor
    · intro hh; exact ⟨fun t ↦ (hh t).2, fun t ↦ (hh t).1⟩
    · rintro ⟨h1, h2⟩ t; exact ⟨h2 t, h1 t⟩
  change (⨆ i : Fin n, ⨆ u : K h, |res B h i.val u ω|) ≤ x ↔ _
  rw [ciSup_le_iff (finite_range _).bddAbove]
  simp_rw [ciSup_le_iff (isCompact_range ((cres hc h _).abs)).bddAbove, he]
  exact ⟨fun H ↦ ⟨fun i hi ↦ (H ⟨i, hi⟩).1, fun i hi ↦ (H ⟨i, hi⟩).2⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨h1 i i.2, h2 i i.2⟩⟩

omit [MeasurableSpace Ω] in
private lemma mesh_nonneg (n : ℕ) : 0 ≤ brownianMeshError B n ω :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma all_null (hB : IsBrownianReal B P) (h : ℝ≥0) (n : ℕ) (x : ℝ) :
    NullMeasurableSet (allGood B h n x) P := by
  simp only [allGood, ofPred_forall]; exact .iInter fun i ↦ .iInter fun _ ↦ good_null hB h i x

private lemma tails (hB : IsBrownianReal B P) {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    let Z (ω : Ω) := 2 * (n : ℝ) * (brownianMeshError B n ω) ^ 2
    P.real {ω | y < Z ω} ≤ 2 * n * exp (-y) ∧ P.real {ω | Z ω ≤ y} ≤ (1 - exp (-y)) ^ n := by
  intro Z
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let h := (1 : ℝ≥0) / n
  let x := √(y / (2 * n))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hh : 0 < h := by dsimp [h]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hscale : -(2 * x ^ 2) / (h : ℝ) = -y := by
    rw [show x ^ 2 = y / (2 * n) from Real.sq_sqrt (by positivity)]; simp [h]; field_simp
  let A := allGood B h n x
  let C := allGood (-B) h n x
  have hA : P.real A = (1 - exp (-y)) ^ n := hscale ▸ product_law hB hh hx n
  have hC : P.real C = (1 - exp (-y)) ^ n := hscale ▸ product_law hB.neg hh hx n
  have he : {ω | Z ω ≤ y} =ᵐ[P] A ∩ C := by
    filter_upwards [hB.cont] with ω hc
    rw [← uniform_le hc hn x]
    change 2 * (n : ℝ) * (brownianMeshError B n ω) ^ 2 ≤ y ↔ _
    rw [← le_div_iff₀' (by positivity : (0 : ℝ) < 2 * n),
      ← Real.sqrt_le_sqrt_iff (by positivity : 0 ≤ y / (2 * n)),
      Real.sqrt_sq (mesh_nonneg n)]
  have he' : {ω | y < Z ω} =ᵐ[P] Aᶜ ∪ Cᶜ := by
    filter_upwards [he] with ω hw; change (Z ω ≤ y ↔ _) at hw
    simp only [← not_le, hw, mem_inter_iff, mem_union, mem_compl_iff]; tauto
  constructor
  · rw [measureReal_congr he']; refine (measureReal_union_le (μ := P) Aᶜ Cᶜ).trans ?_
    rw [measureReal_compl₀ (all_null hB h n x), measureReal_compl₀ (all_null hB.neg h n x),
      probReal_univ, hA, hC]
    have hpow : 1 - n * exp (-y) ≤ (1 - exp (-y)) ^ n := by
      have hp := Real.exp_le_one_iff.2 (show -y ≤ 0 by linarith)
      have h := one_add_mul_le_pow (a := -exp (-y)) (by linarith) n
      convert h using 1; ring
    linarith
  · rw [measureReal_congr he]; exact (measureReal_mono inter_subset_left).trans_eq hA

private lemma measurable_error (hB : IsBrownianReal B P) (n : ℕ) :
    AEMeasurable (brownianMeshError B n) P := by
  let h := (1 : ℝ≥0) / n
  let D (i : Fin n) (j : ℕ) (ω : Ω) := |res B h i.val (sample h j) ω|
  have hm (i j) : AEMeasurable (D i j) P :=
    continuous_abs.measurable.comp_aemeasurable (((hB.aemeasurable _).sub (hB.aemeasurable _)).sub
      (aemeasurable_const.mul ((hB.aemeasurable _).sub (hB.aemeasurable _))))
  apply (AEMeasurable.iSup (fun i : Fin n ↦ AEMeasurable.iSup (hm i))).congr
  filter_upwards [hB.cont] with ω hc
  change (⨆ i : Fin n, ⨆ j, D i j ω) = ⨆ i : Fin n, ⨆ t : K h, |res B h i.val t ω|
  congr 1; funext i
  let f (t : K h) := |res B h i.val t ω|
  have hf : Continuous f := (cres hc h _).abs
  exact ((iSup_range' f (sample h)).symm).trans
    ((TopologicalSpace.denseRange_denseSeq (K h)).ciSup' hf)

private lemma centered_tail (hB : IsBrownianReal B P) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    P.real {ω | x < |2 * n * (brownianMeshError B n ω) ^ 2 - log n|} ≤ 3 * exp (-x) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let Z (ω : Ω) := 2 * (n : ℝ) * (brownianMeshError B n ω) ^ 2
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hu := (tails hB hn (add_pos_of_nonneg_of_pos hlog hx)).1
  have hup : P.real {ω | log n + x < Z ω} ≤ 2 * exp (-x) := by
    convert hu using 1; rw [neg_add, Real.exp_add, Real.exp_neg (log (n : ℝ)), Real.exp_log hn']
    field_simp
  have hlo : P.real {ω | Z ω < log n - x} ≤ exp (-x) := by
    by_cases hy : 0 < log (n : ℝ) - x
    · have hlow := (tails hB hn hy).2
      have hle : P.real {ω | Z ω < log n - x} ≤ P.real {ω | Z ω ≤ log n - x} :=
        measureReal_mono (fun ω (h : Z ω < _) ↦ h.le)
      refine (hle.trans hlow).trans ?_
      have he : exp (-(log n - x)) = exp x / n := by
        rw [neg_sub, Real.exp_sub, Real.exp_log hn']
      have hxn : exp x ≤ n := (exp_le_exp.2 (show x ≤ log n by linarith)).trans_eq (exp_log hn')
      rw [he]; exact (one_sub_div_pow_le_exp_neg hxn).trans
        (exp_le_exp.2 (by linarith [add_one_le_exp x]))
    · have he : {ω | Z ω < log n - x} = ∅ := by
        ext ω; simp only [mem_ofPred_eq, notMem_empty, iff_false]
        exact not_lt_of_ge ((not_lt.mp hy).trans (show 0 ≤ Z ω by dsimp [Z]; positivity))
      rw [he, measureReal_empty]; exact exp_nonneg _
  have he : {ω | x < |Z ω - log n|} = {ω | log n + x < Z ω} ∪ {ω | Z ω < log n - x} := by
    ext ω; simp only [mem_ofPred_eq, mem_union, lt_abs]
    constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
  change P.real {ω | x < |Z ω - log n|} ≤ _
  rw [he]; exact (measureReal_union_le (μ := P) _ _).trans (by linarith)

private lemma centered_integral (hB : IsBrownianReal B P) {n : ℕ} (hn : 0 < n) :
    let D (ω : Ω) := |2 * n * (brownianMeshError B n ω) ^ 2 - log n|
    Integrable D P ∧ (∫ ω, D ω ∂P) ≤ 3 := by
  intro D
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hm : AEMeasurable D P := continuous_abs.measurable.comp_aemeasurable
    ((aemeasurable_const.mul ((measurable_error hB n).pow_const 2)).sub_const _)
  have hp : 0 ≤ᵐ[P] D := ae_of_all _ (fun _ ↦ abs_nonneg _)
  have hle : (∫⁻ ω, ENNReal.ofReal (D ω) ∂P) ≤ ENNReal.ofReal 3 := calc
    _ = ∫⁻ x in Ioi (0 : ℝ), P {ω | x < D ω} := lintegral_eq_lintegral_meas_lt P hp hm
    _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (3 * exp (-x)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      exact (ofReal_measureReal (μ := P) (s := {ω | x < D ω})).symm.le.trans
        (ENNReal.ofReal_le_ofReal (centered_tail hB hn hx))
    _ = ENNReal.ofReal 3 := by
      rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi 0).const_mul (3 : ℝ))
        (ae_of_all _ (fun x ↦ by positivity)), integral_const_mul,
        integral_exp_neg_Ioi_zero, mul_one]
  have hi : Integrable D P := ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).2
    (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp] at hle
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff (by norm_num)).1 hle⟩

private lemma relative_bound (hB : IsBrownianReal B P) {n : ℕ} (hn : 1 < n) :
    let a := √(log n / (2 * n))
    let E := brownianMeshError B n
    Integrable E P ∧ (∫ ω, |E ω / a - 1| ∂P) ≤ 3 / log n ∧
      |(∫ ω, E ω ∂P) / a - 1| ≤ 3 / log n := by
  intro a E
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  let D (ω : Ω) := |2 * n * (E ω) ^ 2 - log n|
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := log_pos hn'
  have ha : 0 < a := sqrt_pos.2 (div_pos hl (by positivity))
  have ha2 : a ^ 2 = log n / (2 * n) := Real.sq_sqrt (by positivity)
  obtain ⟨hi, hmean⟩ := centered_integral hB (by omega : 0 < n)
  have hdom : ∀ᵐ ω ∂P, |E ω / a - 1| ≤ D ω / log n := by
    apply ae_of_all; intro ω
    let v := E ω / a
    have hv : 0 ≤ v := div_nonneg (mesh_nonneg n) ha.le
    have he : D ω / log n = |(v - 1) * (v + 1)| := by
      rw [← abs_of_pos hl, ← abs_div]; congr 1
      dsimp [v]
      rw [show (E ω / a - 1) * (E ω / a + 1) = (E ω / a) ^ 2 - 1 by ring, div_pow, ha2]
      field_simp
    rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ v + 1)]
    change |v - 1| ≤ _; nlinarith [mul_nonneg (abs_nonneg (v - 1)) hv]
  have hm : AEMeasurable (fun ω ↦ E ω / a - 1) P :=
    ((measurable_error hB n).div_const a).sub_const 1
  have hiD : Integrable (fun ω ↦ D ω / log n) P := hi.div_const _
  have hiV : Integrable (fun ω ↦ E ω / a - 1) P := hiD.mono' hm.aestronglyMeasurable hdom
  have hV : (∫ ω, |E ω / a - 1| ∂P) ≤ 3 / log n := calc
    _ ≤ ∫ ω, D ω / log n ∂P := integral_mono_ae hiV.abs hiD hdom
    _ ≤ _ := by rw [integral_div]; exact div_le_div_of_nonneg_right hmean hl.le
  have hiE : Integrable E P := by
    convert ((hiV.add (integrable_const (1 : ℝ))).mul_const a) using 1
    funext ω; change E ω = (E ω / a - 1 + 1) * a; field_simp; ring
  refine ⟨hiE, hV, ?_⟩
  have he := abs_integral_le_integral_abs (μ := P) (f := fun ω ↦ E ω / a - 1)
  rw [integral_sub (hiE.div_const _) (integrable_const _), integral_div, integral_const,
    probReal_univ, one_smul] at he
  exact he.trans hV

/-- **One-sided Brownian interpolation error on a uniform mesh.** For standard real Brownian
motion on $[0,1]$, join its values at the $n+1$ times $i/n$ by straight lines, with $n\ge1$.
For $x\ge0$ the probability that the path never exceeds its interpolant by more than $x$ is
$(1-\exp(-2nx^2))^n$.

Source: R. Durrett, *Probability: Theory and Examples*, 5th ed.,
[§8.4, Exercise 8.4.1, p. 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424).
The strict upper-tail law for a single unit bridge is posed as an exercise in this source.
The product law for $n$ mesh intervals is not stated there and is proved here. -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.mesh_chord_upper_law
    (hB : IsBrownianReal B P) {n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) :
    let h := (1 : ℝ≥0) / n
    P.real {ω | ∀ i : Fin n, ∀ t : Icc (0 : ℝ≥0) h,
      B (i.val * h + t) ω - B (i.val * h) ω - ((t.val : ℝ) / h) *
        (B (i.val * h + h) ω - B (i.val * h) ω) ≤ x} = (1 - exp (-(2 * n * x ^ 2))) ^ n := by
  intro h
  have hh : 0 < h := by dsimp [h]; positivity
  let A (z : ℝ) := {ω | ∀ i : Fin n, ∀ t : K h, res B h i.val t ω ≤ z}
  let F (z : ℝ) := (1 - exp (-(2 * n * z ^ 2))) ^ n
  change P.real (A x) = F x
  have pos (z : ℝ) (hz : 0 < z) : P.real (A z) = F z := by
    have hr := product_law hB hh hz n
    have he : -(2 * z ^ 2) / (h : ℝ) = -(2 * n * z ^ 2) := by simp [h]; ring
    rw [he] at hr; refine Eq.trans (measureReal_congr ?_) hr
    filter_upwards [hB.cont] with ω hc
    exact ⟨fun hw i hi ↦ (all_times hc _ _ _).2 (hw ⟨i, hi⟩),
      fun hw i ↦ (all_times hc _ _ _).1 (hw i.val i.2)⟩
  rcases hx.eq_or_lt with rfl | hx
  · have hc : Continuous F := by dsimp [F]; fun_prop
    have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
    refine le_antisymm (ge_of_tendsto (hc.continuousWithinAt (s := Ioi 0) (x := 0)) ?_) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hsub : A 0 ⊆ A z := fun _ hw i t ↦ (hw i t).trans hz.le
      exact (measureReal_mono (μ := P) hsub).trans_eq (pos z hz)
    · simp [F, zero_pow hn.ne']
  · exact pos x hx

private lemma mesh_integrable (hB : IsBrownianReal B P) {n : ℕ} (hn : 0 < n) :
    Integrable (brownianMeshError B n) P := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hi := (centered_integral hB hn).1.add (integrable_const (log (n : ℝ) + 1))
  apply hi.mono' (measurable_error hB n).aestronglyMeasurable
  apply ae_of_all; intro ω
  let e := brownianMeshError B n ω
  change ‖e‖ ≤ |2 * n * e ^ 2 - log n| + (log n + 1)
  have hp : 0 ≤ e := mesh_nonneg n
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [le_abs_self (2 * n * e ^ 2 - log n), mul_nonneg (sub_nonneg.2 hn') (sq_nonneg e),
    sq_nonneg (e - 1)]

/-- **Sharp expected uniform error of Brownian linear interpolation.** For standard real Brownian
motion let $E_n$ be the absolute uniform error on the regular $n$-interval mesh of $[0,1]$.
Then $E_n$ is integrable for $n\ge1$ and
$\mathbb E E_n / \sqrt{\log n/(2n)}\to1$. The normalized error itself converges to $1$ in
mean absolute deviation.

Source: B. Brown, M. Griebel, F. Kuo and I. Sloan, *On the expected uniform error of Brownian
motion approximated by the Lévy–Ciesielski construction*, [§1, (1.3), p. 2](https://arxiv.org/pdf/1706.00915v3#page=2),
which quotes K. Ritter, *Approximation and optimization on the Wiener space*, Theorem 2,
for the sharp mean asymptotic on $n=2^N$ intervals. The limit through all positive integers
and the convergence in mean absolute deviation are proved here, not stated in (1.3). -/
public theorem _root_.ProbabilityTheory.IsBrownianReal.expected_mesh_error
    (hB : IsBrownianReal B P) :
    (∀ n : ℕ, 0 < n → Integrable (brownianMeshError B n) P) ∧
    Tendsto (fun n : ℕ ↦ (∫ ω, brownianMeshError B n ω ∂P) / √(log n / (2 * n))) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦ ∫ ω, |brownianMeshError B n ω / √(log n / (2 * n)) - 1| ∂P)
        atTop (𝓝 0) := by
  refine ⟨fun _ hn ↦ mesh_integrable hB hn, ?_⟩
  have ht : Tendsto (fun n : ℕ ↦ 3 / log (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  constructor
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_gt_atTop 1, ht.eventually (gt_mem_nhds hε)] with n hn h
    exact ((relative_bound hB hn).2.2).trans_lt h
  · apply squeeze_zero' ((Eventually.of_forall fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)) _ ht
    exact (eventually_gt_atTop 1).mono fun n hn ↦ (relative_bound hB hn).2.1

end
end MeshError
end ProbabilityTheory
