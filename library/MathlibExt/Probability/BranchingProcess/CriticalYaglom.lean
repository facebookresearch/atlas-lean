/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.GaltonWatson
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Probability.ConditionalProbability
import MathlibExt.Probability.Weak.ContinuousMappingPolish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Critical Galton–Watson survival and the Yaglom law

The quadratic term at one in the offspring generating function governs both the survival
probability and the conditional distribution of the surviving population.
-/

noncomputable section
namespace MathlibExt.Probability.GaltonWatson.Critical

open ProbabilityTheory MeasureTheory Filter Set Real Topology
open scoped ENNReal NNReal ProbabilityTheory

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- **Positive survival probability in every finite generation.** A Galton–Watson process
started from one ancestor has positive probability of surviving to each finite generation
when its offspring mean is nonzero, even if that mean is infinite.

Source: Derived here from the [mean generation size formula](https://github.com/facebookresearch/atlas-lean/blob/f9e34da2475ade7d9ce7af74a1d17aef8d9713a4/graph/roadmap/Probability/branching-processes/galton-watson-process/lintegral-law.md). -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.survival_pos_of_mean_ne_zero
    (hm : mean ν ≠ 0) (n : ℕ) : 0 < (law ν n).real (Ioi 0) := by
  have h : 0 < ∫⁻ k : ℕ, (k : ℝ≥0∞) ∂law ν n := by
    rw [lintegral_law]; exact pos_iff_ne_zero.mpr (pow_ne_zero _ hm)
  have hs := (lintegral_pos_iff_support (μ := law ν n)
    (f := fun k : ℕ ↦ (k : ℝ≥0∞)) measurable_from_nat).mp h
  have he : Function.support (fun k : ℕ ↦ (k : ℝ≥0∞)) = Ioi 0 := by
    ext k; simp [Function.mem_support, Nat.pos_iff_ne_zero]
  rw [he] at hs
  exact ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)

private abbrev X (k : ℕ) : ℝ := k
private abbrev F := pgf id ν
private abbrev iter (n : ℕ) (s : ℝ) := (F ν)^[n] s
private abbrev c := Var[X; ν]/2
private abbrev q (n : ℕ) := 1 - iter ν n 0
private abbrev surv (n : ℕ) := (law ν n).real (Ioi 0)

private lemma surv_eq (n) : surv ν n = q ν n := by
  have he : Ioi (0 : ℕ) = ({0}:Set ℕ)ᶜ := by ext k; simp; omega
  rw [surv, he, measureReal_compl (measurableSet_singleton _), probReal_univ, law_real_zero]

private def geom (s : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, s ^ i
private def rem (s : ℝ) (k : ℕ) := ∑ i ∈ Finset.range k, geom s i
private abbrev A (s : ℝ) := ∫ k, rem s k ∂ν

private lemma expansion (s : ℝ) (k : ℕ) : (1 - s) ^ 2 * rem s k = s ^ k - 1 + k * (1 - s) := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    rw [rem, Finset.sum_range_succ]; change (1 - s) ^ 2 * (rem s k + geom s k) = _
    have h := geom_sum_mul_neg s k; change geom s k * (1 - s) = 1 - s ^ k at h
    rw [mul_add, ih, pow_succ s k, Nat.cast_add_one]; nlinarith [congrArg (· * (1 - s)) h]

private lemma rem_one (k : ℕ) : rem 1 k = ((k : ℝ) ^ 2 - k) / 2 := by
  induction k with
  | zero => simp [rem]
  | succ k ih =>
    rw [rem, Finset.sum_range_succ]; change rem 1 k + geom 1 k = _
    rw [ih]; simp [geom]; ring

private lemma rem_bound {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ rem s k ∧ rem s k ≤ (k : ℝ) ^ 2 := by
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ pow_nonneg hs.1 _, ?_⟩
  calc rem s k ≤ rem 1 k := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
         simpa using pow_le_one₀ hs.1 hs.2 (n := j)
       _ ≤ _ := by rw [rem_one]; nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)]

variable (h2 : MemLp X 2 ν) (hm : (∫ k, X k ∂ν) = 1)
include h2 hm

private lemma mean_eq_one : mean ν = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal (h2.integrable one_le_two)
    (ae_of_all _ (fun k ↦ Nat.cast_nonneg k))
  change ENNReal.ofReal (∫ k, X k ∂ν) = _ at h
  rw [hm] at h
  simpa [mean, X] using h.symm

private lemma evar : (∫ k, X k ^ 2 ∂ν) = Var[X; ν]+1 := by
  rw [variance_eq_sub h2, hm]; simp

private lemma coeff : Tendsto (A ν) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (c ν)) := by
  have he : (∫ k, rem 1 k ∂ν) = c ν := by
    simp_rw [rem_one]; rw [integral_div, integral_sub h2.integrable_sq (h2.integrable one_le_two)]
    change ((∫ k, X k ^ 2 ∂ν) - ∫ k, X k ∂ν) / 2 = _; rw [evar ν h2 hm, hm]; unfold c; ring
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (F := rem) (μ := ν)
    (fun k : ℕ ↦ (k : ℝ) ^ 2)
  · exact .of_forall fun _ ↦ measurable_from_nat.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs; exact ae_of_all _ fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (rem_bound (Ico_subset_Icc_self hs) k).1]
      exact (rem_bound (Ico_subset_Icc_self hs) k).2
  · exact h2.integrable_sq
  · exact ae_of_all _ fun k ↦ (show Continuous (fun s ↦ rem s k) by
      dsimp [rem, geom]; fun_prop).continuousAt.continuousWithinAt

private lemma frep {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : F ν s = s + (1 - s) ^ 2 * A ν s := by
  have hi := integrable_pow_of_abs_le_one (μ := ν) (X := id) measurable_id
    (by rw [abs_of_nonneg hs.1]; exact hs.2)
  -- Integrate the exact second-order remainder; no third offspring moment is needed.
  have h := integral_const_mul (μ := ν) ((1 - s) ^ 2) (rem s)
  change Integrable (fun k : ℕ ↦ s ^ k) ν at hi
  simp_rw [expansion] at h
  change (∫ k, (s ^ k - 1) + X k * (1 - s) ∂ν) = _ at h
  have hi1 : Integrable (fun k : ℕ ↦ s ^ k - 1) ν := hi.sub (integrable_const _)
  rw [integral_add hi1 ((h2.integrable one_le_two).mul_const _),
    integral_sub hi (integrable_const _), integral_mul_const, hm, integral_const,
    probReal_univ, one_smul] at h
  change (∫ k, s ^ k ∂ν) = _; unfold A; linarith

private lemma fstep {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) : s ≤ F ν s ∧ F ν s < 1 := by
  have hb := iterate_pgf_mem_Icc ν 1 (Ico_subset_Icc_self hs)
  simp only [Function.iterate_one] at hb
  refine ⟨?_, ?_⟩
  · rw [frep ν h2 hm (Ico_subset_Icc_self hs)]
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
      (integral_nonneg fun k ↦ (rem_bound (Ico_subset_Icc_self hs) k).1))
  by_contra! hn
  have hF : F ν s = 1 := le_antisymm hb.2 hn
  have hi := integrable_pow_of_abs_le_one (μ := ν) (X := id) measurable_id
    (by rw [abs_of_nonneg hs.1]; exact hs.2.le)
  change Integrable (fun k : ℕ ↦ s ^ k) ν at hi
  have h0 : (∫ k : ℕ, 1 - s ^ k ∂ν) = 0 := by
    rw [integral_sub (integrable_const _) hi]; change _ - F ν s = _; simp [hF]
  have he := (integral_eq_zero_iff_of_nonneg (fun k ↦ sub_nonneg.2 (pow_le_one₀ hs.1 hs.2.le))
    ((integrable_const _).sub hi)).1 h0
  have hz : X =ᵐ[ν] 0 := he.mono fun k hk ↦ by
    change 1 - s ^ k = 0 at hk; cases k with
    | zero => simp [X]
    | succ k => have hlt : s ^ (k + 1) < 1 := pow_lt_one₀ hs.1 hs.2 (by omega); linarith
  have hh := integral_congr_ae hz; rw [hm] at hh; simp at hh

private lemma itbounds {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (n : ℕ) :
    s ≤ iter ν n s ∧ iter ν n s < 1 := by
  induction n with
  | zero => exact ⟨le_rfl, hs.2⟩
  | succ n ih =>
    rw [iter, Function.iterate_succ_apply']; have h := fstep ν h2 hm ⟨hs.1.trans ih.1, ih.2⟩
    exact ⟨ih.1.trans h.1, h.2⟩

-- In reciprocal survival coordinates, each iteration adds a term approaching half the variance.
private abbrev delta (s : ℝ) := (1 - F ν s)⁻¹ - (1 - s)⁻¹
private lemma delta_lim : Tendsto (delta ν) (𝓝[Ico (0 : ℝ) 1] 1) (𝓝 (c ν)) := by
  have ha := coeff ν h2 hm
  have h := ha.div (tendsto_const_nhds.sub
    ((tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)).mul ha))
    (by norm_num : (1 : ℝ) - (1 - 1) * c ν ≠ 0)
  simp only [sub_self, zero_mul, sub_zero, div_one] at h
  apply h.congr'; filter_upwards [self_mem_nhdsWithin] with s hs
  have hn := (fstep ν h2 hm hs).2
  have he := frep ν h2 hm (Ico_subset_Icc_self hs)
  have hd : 1 - (1 - s) * A ν s ≠ 0 := by intro hh; nlinarith [congrArg (· * (1 - s)) hh]
  have heq : 1 - F ν s = (1 - s) * (1 - (1 - s) * A ν s) := by rw [he]; ring
  change A ν s / (1 - (1 - s) * A ν s) = _; unfold delta; rw [heq, mul_inv_rev]
  set a := 1 - s
  set b := 1 - a * A ν s
  have ha0 : a ≠ 0 := (sub_pos.2 hs.2).ne'
  change A ν s / b = b⁻¹ * a⁻¹ - a⁻¹
  field_simp [ha0, hd]; dsimp [b]; ring


omit [IsProbabilityMeasure ν] h2 hm in
private lemma telescope (s : ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, delta ν (iter ν j s)) = (1 - iter ν n s)⁻¹ - (1 - s)⁻¹ := by
  simpa only [iter, Function.iterate_succ_apply', Function.iterate_zero_apply, delta] using
    Finset.sum_range_sub (fun i ↦ (1 - iter ν i s)⁻¹) n

variable (hv : 0 < Var[X; ν])
include hv

private lemma extinction : extinctionProb ν = 1 := by
  apply (extinctionProb_eq_one_iff ν ?_).2
  · exact (mean_eq_one ν h2 hm).le
  · intro h
    have hall : ∀ᵐ k ∂ν, k = 1 :=
      (ae_iff_measure_eq (measurableSet_singleton (1 : ℕ)).nullMeasurableSet).2 (by simpa using h)
    have he : X =ᵐ[ν] fun _ ↦ (1 : ℝ) := hall.mono fun k hk ↦ by simp [X, hk]
    have hz := variance_congr he
    rw [variance_eq_sub (memLp_const (μ := ν) (1 : ℝ))] at hz; simp at hz; linarith

private lemma kolmogorov : Tendsto (fun n : ℕ ↦ n * q ν n) atTop (𝓝 (c ν)⁻¹) := by
  have h := tendsto_law_real_zero ν; rw [extinction ν h2 hm hv] at h; simp_rw [law_real_zero] at h
  have h' : Tendsto (fun n ↦ iter ν n 0) atTop (𝓝[Ico (0 : ℝ) 1] 1) := tendsto_nhdsWithin_iff.2
    ⟨h, .of_forall fun n ↦ itbounds ν h2 hm (by norm_num : (0 : ℝ) ∈ Ico 0 1) n⟩
  have ha := ((delta_lim ν h2 hm).comp h').cesaro
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have ht := ha.add hinv
  simp only [Function.comp_apply, telescope ν, sub_zero, inv_one, add_zero] at ht
  have hc : c ν ≠ 0 := (half_pos hv).ne'
  apply (ht.inv₀ hc).congr; intro n
  change ((n : ℝ)⁻¹ * ((q ν n)⁻¹ - 1) + (n : ℝ)⁻¹)⁻¹ = _
  rw [show (n : ℝ)⁻¹ * ((q ν n)⁻¹ - 1) + (n : ℝ)⁻¹ = (q ν n * n)⁻¹ by
    rw [mul_inv_rev]; ring, inv_inv, mul_comm]

omit hv in
private lemma average {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ Ico (0 : ℝ) 1)
    (ht : Tendsto s atTop (𝓝 1)) :
    Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range n, delta ν (iter ν j (s n))) / n) atTop (𝓝 (c ν)) := by
  apply Metric.tendsto_nhds.2; intro ε hε
  obtain ⟨δ, hδ, hh⟩ := Metric.tendsto_nhdsWithin_nhds.1 (delta_lim ν h2 hm) (ε / 2) (half_pos hε)
  filter_upwards [hs, Metric.tendsto_nhds.1 ht δ hδ, eventually_gt_atTop 0] with n hn hnδ hnpos
  have hnp : (0 : ℝ) < n := by exact_mod_cast hnpos
  have he (j : ℕ) : |delta ν (iter ν j (s n)) - c ν| ≤ ε / 2 := by
    obtain ⟨hl, hu⟩ := itbounds ν h2 hm hn j
    apply (hh ⟨hn.1.trans hl, hu⟩ ?_).le
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hu.le)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hn.2.le)] at hnδ; linarith
  rw [Real.dist_eq, show (∑ j ∈ Finset.range n, delta ν (iter ν j (s n))) / n - c ν =
      (∑ j ∈ Finset.range n, (delta ν (iter ν j (s n)) - c ν)) / n by
        rw [Finset.sum_sub_distrib]; simp; field_simp,
    abs_div, abs_of_pos hnp]
  apply lt_of_le_of_lt _ (half_lt_self hε); apply (div_le_iff₀ hnp).2
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.range n) (fun j _ ↦ he j)

private abbrev s (a : ℝ) (n : ℕ) := exp (-a / n)

omit h2 hm hv in
private lemma init {a : ℝ} (ha : 0 < a) : Tendsto (fun n : ℕ ↦ n * (1 - s a n)) atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ ↦ -a / (n : ℝ)) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
      (eventually_gt_atTop 0).mono fun n hn ↦
        div_ne_zero (neg_ne_zero.2 ha.ne') (by exact_mod_cast hn.ne')⟩
  have h := ((Real.hasDerivAt_exp 0).tendsto_slope_zero.comp ht).const_mul a
  simp only [exp_zero, zero_add, mul_one] at h
  apply h.congr; intro n; dsimp [s]; field_simp [ha.ne']; ring

private lemma terminal {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ n * (1 - iter ν n (s a n))) atTop (𝓝 ((1 / a + c ν)⁻¹)) := by
  have hs : Tendsto (s a) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ -a / n) atTop (𝓝 (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [s, exp_zero, Function.comp_def] using
      Real.continuous_exp.continuousAt.tendsto.comp h0
  have hmem : ∀ᶠ n in atTop, s a n ∈ Ico (0 : ℝ) 1 := (eventually_gt_atTop 0).mono fun n hn ↦
    ⟨(exp_pos _).le, exp_lt_one_iff.2
      (div_neg_of_neg_of_pos (neg_neg_of_pos ha) (by exact_mod_cast hn))⟩
  have h := ((init ha).inv₀ ha.ne').add (average ν h2 hm hmem hs)
  simp_rw [telescope ν] at h
  have hpos : 0 < 1 / a + c ν := add_pos (one_div_pos.2 ha) (half_pos hv)
  simp only [one_div] at hpos ⊢
  apply (h.inv₀ hpos.ne').congr; intro n
  rw [mul_inv_rev, div_eq_mul_inv, show (1 - s a n)⁻¹ * (n : ℝ)⁻¹ +
      ((1 - iter ν n (s a n))⁻¹ - (1 - s a n)⁻¹) * (n : ℝ)⁻¹ =
        (n * (1 - iter ν n (s a n)))⁻¹ by rw [mul_inv_rev]; ring, inv_inv]

private abbrev Q (n : ℕ) := (law ν n)[|Ioi 0]
private abbrev y (n k : ℕ) := exp (-(k : ℝ) / (c ν * n))

omit h2 hm hv in
private lemma prob (hm₀ : mean ν ≠ 0) (n : ℕ) : IsProbabilityMeasure (Q ν n) := by
  apply cond_isProbabilityMeasure
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
    (survival_pos_of_mean_ne_zero ν hm₀ n).ne'

omit hv in
private lemma cond_pgf (n : ℕ) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    (∫ k : ℕ, z ^ k ∂Q ν n) = 1 - (1 - iter ν n z) / q ν n := by
  let L := law ν n
  have hi : Integrable (fun k : ℕ ↦ z ^ k) L := integrable_pow_of_abs_le_one (X := id) measurable_id
    (by rw [abs_of_nonneg hz.1]; exact hz.2)
  have h := integral_add_compl (measurableSet_singleton (0 : ℕ)) hi
  rw [integral_singleton, pow_zero, smul_eq_mul, mul_one] at h
  have he : ({0}:Set ℕ)ᶜ = Ioi 0 := by ext k; simp
  rw [he] at h; change _ + _ = pgf id (law ν n) z at h; rw [pgf_law ν n hz] at h
  have hpos := survival_pos_of_mean_ne_zero ν (by rw [mean_eq_one ν h2 hm]; exact one_ne_zero) n
  change 0 < surv ν n at hpos; rw [surv_eq] at hpos
  have hn := hpos.ne'
  unfold Q ProbabilityTheory.cond; rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change (surv ν n)⁻¹ * _ = _; rw [surv_eq]; field_simp [hn]
  change L.real {0} + _ = _ at h; rw [law_real_zero] at h; dsimp only [L] at h; linarith

private lemma moments (m : ℕ) :
    Tendsto (fun n ↦ ∫ k, (y ν n k) ^ m ∂Q ν n) atTop (𝓝 (1 / ((m : ℝ) + 1))) := by
  have (n : ℕ) : IsProbabilityMeasure (Q ν n) :=
      prob ν (by rw [mean_eq_one ν h2 hm]; exact one_ne_zero) n
  rcases Nat.eq_zero_or_pos m with rfl | hmp
  · simp
  let a := (m : ℝ) / c ν
  have hc : 0 < c ν := half_pos hv
  have ha : 0 < a := div_pos (by exact_mod_cast hmp) hc
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((terminal ν h2 hm hv ha).div (kolmogorov ν h2 hm hv) (inv_pos.2 hc).ne')
  have hval : 1 - (1 / a + c ν)⁻¹ / (c ν)⁻¹ = 1 / ((m : ℝ) + 1) := by
    dsimp [a]; field_simp [hc.ne', show (m : ℝ) ≠ 0 by exact_mod_cast hmp.ne']; ring
  rw [hval] at ht; apply ht.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  have hnp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hy (k : ℕ) : (y ν n k) ^ m = (s a n) ^ k := by
    simp only [y, s, ← Real.exp_nat_mul]; congr 1; dsimp [a]; ring
  simp_rw [hy]
  rw [cond_pgf ν h2 hm n ⟨(exp_pos _).le, exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha.le) hnp.le)⟩]
  simp only [Pi.div_apply, mul_div_mul_left _ _ hnp.ne']

omit h2 hm hv

private abbrev U : Measure ℝ := volume.restrict (Ico (0 : ℝ) 1)
private instance : IsProbabilityMeasure U := ⟨by simp [U, Real.volume_Ico]⟩

private lemma uniform_moment (k : ℕ) : (∫ x, x ^ k ∂U) = 1 / ((k : ℝ) + 1) := by
  unfold U
  rw [integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]; simp

private lemma compact_moments {L : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (L n)]
    (hs : ∀ n, ∀ᵐ x ∂L n, x ∈ Icc (0 : ℝ) 1)
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x, x ^ k ∂L n) atTop (𝓝 (1 / ((k : ℝ) + 1)))) :
    Tendsto (fun n ↦ (L n).toProbabilityMeasure) atTop (𝓝 U.toProbabilityMeasure) := by
  have hu : ∀ᵐ x ∂U, x ∈ Icc (0 : ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ico).mono fun x hx ↦ Ico_subset_Icc_self hx
  have powi (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
      (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) μ :=
    Integrable.of_bound (by fun_prop) 1 (h.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]; exact pow_le_one₀ hx.1 hx.2)
  have integ (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1)
      (p : Polynomial ℝ) :
      Integrable (fun x ↦ p.eval x) μ ∧ (∫ x, p.eval x ∂μ) =
        ∑ k ∈ Finset.range (p.natDegree + 1), p.coeff k * ∫ x, x ^ k ∂μ := by
    simp_rw [Polynomial.eval_eq_sum_range]
    refine ⟨integrable_finsetSum _ fun k _ ↦ (powi μ h k).const_mul _, ?_⟩
    rw [integral_finsetSum _ (fun k _ ↦ (powi μ h k).const_mul _)]; simp only [integral_const_mul]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2; intro f
  change Tendsto (fun n ↦ ∫ x, f x ∂L n) atTop (𝓝 (∫ x, f x ∂U))
  apply Metric.tendsto_nhds.2; intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f f.continuous.continuousOn
    (ε / 4) (by positivity)
  have bound (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ Icc (0 : ℝ) 1) :
      |(∫ x, p.eval x ∂μ) - ∫ x, f x ∂μ| ≤ ε / 4 := by
    rw [← integral_sub (integ μ h p).1 (f.integrable μ),← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (h.mono fun x hx ↦ (hp x hx).le)
  have hpol : Tendsto (fun n ↦ ∫ x, p.eval x ∂L n) atTop (𝓝 (∫ x, p.eval x ∂U)) := by
    simp_rw [(integ (L _) (hs _) p).2, (integ U hu p).2, uniform_moment]
    exact tendsto_finsetSum _ fun k _ ↦ (hmom k).const_mul _
  filter_upwards [Metric.tendsto_nhds.1 hpol (ε / 4) (by positivity)] with n hn
  rw [Real.dist_eq] at hn ⊢
  have h1 := abs_le.1 (bound (L n) (hs n)); have h2 := abs_le.1 (bound U hu)
  exact abs_lt.2 ⟨by linarith [(abs_lt.1 hn).1], by linarith [(abs_lt.1 hn).2]⟩

private abbrev back (c x : ℝ) := -c * log x

private lemma back_law {b : ℝ} (hb : 0 < b) : U.map (back b) = expMeasure (1 / b) := by
  have hE := isProbabilityMeasure_expMeasure (one_div_pos.2 hb)
  have hbM : Measurable (back b) := Real.measurable_log.const_mul _
  apply Measure.ext_of_Iic; intro x
  rw [Measure.map_apply hbM measurableSet_Iic, U, Measure.restrict_apply (hbM measurableSet_Iic)]
  have he : (back b ⁻¹' Iic x ∩ Ico 0 1) =ᵐ[volume] Ico (exp (-x / b)) 1 := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with u hu
    change (-b * log u ≤ x ∧ 0 ≤ u ∧ u < 1) ↔ exp (-x / b) ≤ u ∧ u < 1
    by_cases hp : 0 < u
    · rw [← Real.le_log_iff_exp_le hp, div_le_iff₀ hb]; constructor <;> rintro ⟨h, h'⟩
      · exact ⟨by linarith, h'.2⟩
      · exact ⟨by linarith, hp.le, h'⟩
    · have hneg : u < 0 := lt_of_le_of_ne (le_of_not_gt hp) hu
      simp [hneg.not_ge, (lt_trans hneg (exp_pos _)).not_ge]
  rw [measure_congr he, Real.volume_Ico, ← ofReal_cdf, cdf_expMeasure_eq (one_div_pos.2 hb)]
  have hx : -(1 / b * x) = -x / b := by ring
  rw [hx]; split_ifs with h
  · rfl
  · rw [ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero]
    have : 0 ≤ -x / b := div_nonneg (by linarith) hb.le
    linarith [Real.one_le_exp_iff.2 this]

include h2 hm hv
private lemma weak :
    have (n : ℕ) : IsProbabilityMeasure (Q ν n) :=
      prob ν (by rw [mean_eq_one ν h2 hm]; exact one_ne_zero) n
    have : IsProbabilityMeasure (expMeasure (1 / c ν)) :=
      isProbabilityMeasure_expMeasure (one_div_pos.2 (half_pos hv))
    TendstoInDistribution (fun (n k : ℕ) ↦ (k : ℝ) / n) atTop id (Q ν) (expMeasure (1 / c ν)) := by
  intro _ _
  -- The exponential transform sends the candidate limit to a uniform on the unit interval.
  let L (n : ℕ) := (Q ν n).map (y ν n)
  have hy (n : ℕ) : Measurable (y ν n) := measurable_from_nat
  have (n : ℕ) : IsProbabilityMeasure (L n) :=
    (Measure.isProbabilityMeasure_map_iff (hy n).aemeasurable).2 inferInstance
  have hL : Tendsto (fun n ↦ (L n).toProbabilityMeasure) atTop (𝓝 U.toProbabilityMeasure) := by
    apply compact_moments
    · intro n; apply (ae_map_iff (hy n).aemeasurable measurableSet_Icc).2
      exact ae_of_all _ fun k ↦ ⟨(exp_pos _).le, exp_le_one_iff.2
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg k))
          (mul_nonneg (half_pos hv).le (Nat.cast_nonneg _)))⟩
    · intro m; apply (moments ν h2 hm hv m).congr; intro n
      change _ = ∫ t, t ^ m ∂(Q ν n).map (y ν n)
      exact (integral_map (hy n).aemeasurable (f := fun x : ℝ ↦ x ^ m) (by fun_prop)).symm
  have hc := half_pos hv
  let R := back (c ν)
  have hr : Measurable R := Real.measurable_log.const_mul _
  have heq (n k : ℕ) : R (y ν n k) = (k : ℝ) / n := by
    dsimp [R, back, y]; rw [log_exp]; field_simp [hc.ne']
  refine ⟨fun n ↦ measurable_from_nat.aemeasurable, measurable_id.aemeasurable, ?_⟩
  have null : U {x | ¬ContinuousAt R x} = 0 := by
    apply measure_mono_null (t := {(0 : ℝ)}) _ (measure_singleton _)
    intro x hx; by_contra h0; exact hx ((Real.continuousAt_log h0).const_mul _)
  have hmap := MathlibExt.Probability.tendsto_map_of_tendsto_of_ae_continuousAt hL hr null
  have hsrc (n) : (L n).toProbabilityMeasure.map R =
      (⟨(Q ν n).map (fun k : ℕ ↦ (k : ℝ) / n), inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply Subtype.ext
    change ((Q ν n).map (y ν n)).map R = _
    rw [Measure.map_map hr (hy n)]; exact congrArg (Measure.map · (Q ν n)) (funext (heq n))
  have hdst : U.toProbabilityMeasure.map R =
      (⟨(expMeasure (1 / c ν)).map id, inferInstance⟩ : ProbabilityMeasure ℝ) := by
    apply Subtype.ext; change U.map R = (expMeasure _).map id
    rw [Measure.map_id]; exact back_law hc
  simpa only [hsrc, hdst] using hmap

omit h2 hm hv

/-- **Kolmogorov's survival estimate for a critical branching process.** From one ancestor,
if the offspring mean is one and its variance $\sigma^2$ is positive and finite, the
probability of survival to generation $n$ is positive, and $n\Pr(Z_n>0)\to 2/\sigma^2$.

Source: The finite-variance form is due to Kesten, Ney and Spitzer (1966), as stated in
Lyons, Pemantle and Peres, *Conceptual Proofs of $L\log L$ Criteria for Mean Behavior of
Branching Processes*, [Theorem C(i), p. 2](https://arxiv.org/pdf/math/0404083v1#page=2).
Kolmogorov (1938) proved the earlier version under a third-moment assumption.
Positivity in every finite generation is proved here. -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.critical_survival_asymptotic
    (hmean : (∫ k : ℕ, (k : ℝ) ∂ν) = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    (∀ n, 0 < (law ν n).real (Ioi 0)) ∧ Tendsto (fun n : ℕ ↦ n * (law ν n).real (Ioi 0)) atTop
      (𝓝 (2 / Var[fun k : ℕ ↦ (k : ℝ); ν])) := by
  have h₂ := memLp_two_of_variance_ne_zero measurable_from_nat.aestronglyMeasurable hvar.ne'
  constructor
  · exact survival_pos_of_mean_ne_zero ν (by rw [mean_eq_one ν h₂ hmean]; exact one_ne_zero)
  · simpa only [← surv_eq, surv, c, inv_div] using kolmogorov ν h₂ hmean hvar

/-- **Yaglom's exponential limit for critical branching.** For a Galton–Watson process started
from one ancestor, suppose the offspring mean is one and its variance $\sigma^2$ is positive
and finite. Conditional on survival to generation $n$, $Z_n/n$ converges in distribution
to the exponential law of mean $\sigma^2/2$.

Source: The finite-variance form is due to Kesten, Ney and Spitzer (1966), as stated in
Lyons, Pemantle and Peres, *Conceptual Proofs of $L\log L$ Criteria for Mean Behavior of
Branching Processes*, [Theorem C(ii), p. 2](https://arxiv.org/pdf/math/0404083v1#page=2).
Yaglom (1947) proved the earlier version under a third-moment assumption. -/
public theorem _root_.MathlibExt.Probability.GaltonWatson.critical_yaglom
    (hmean : (∫ k : ℕ, (k : ℝ) ∂ν) = 1)
    (hvar : 0 < Var[fun k : ℕ ↦ (k : ℝ); ν]) :
    have (n : ℕ) : IsProbabilityMeasure (law ν n)[|Ioi 0] := by
      apply prob
      have h₂ := memLp_two_of_variance_ne_zero measurable_from_nat.aestronglyMeasurable hvar.ne'
      rw [mean_eq_one ν h₂ hmean]; exact one_ne_zero
    have : IsProbabilityMeasure (expMeasure (2 / Var[fun k : ℕ ↦ (k : ℝ); ν])) :=
      isProbabilityMeasure_expMeasure (div_pos (by norm_num) hvar)
    TendstoInDistribution (fun (n k : ℕ) ↦ (k : ℝ) / n) atTop id
      (fun n ↦ (law ν n)[|Ioi 0]) (expMeasure (2 / Var[fun k : ℕ ↦ (k : ℝ); ν])) := by
  intro _ _
  have h₂ := memLp_two_of_variance_ne_zero measurable_from_nat.aestronglyMeasurable hvar.ne'
  simpa only [c, one_div, inv_div, Q, X] using weak ν h₂ hmean hvar

end MathlibExt.Probability.GaltonWatson.Critical
