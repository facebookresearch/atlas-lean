/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Measure.Portmanteau
import MathlibExt.Probability.LindebergFeller
import all MathlibExt.Probability.Distributions.PoissonBinomial

/-!
# Normal limits for coefficients of polynomials with nonpositive real roots

Dividing each linear factor by its value at one gives the probability generating
polynomial of a Bernoulli trial. Independent trials realize the normalized coefficients
as the law of their sum. Each centered trial has absolute value at most one, so growing
row variance implies the Lindeberg condition after standardization.
-/

namespace MetaMathlibExt
namespace BenderCoefficients

open Polynomial Filter Set MeasureTheory ProbabilityTheory Finset Topology
open scoped NNReal

private noncomputable abbrev poly {n} (r : Fin n → ℝ) : ℝ[X] := ∏ i, (X + C (r i))
private noncomputable abbrev total {n} (r : Fin n → ℝ) := ∑ k ∈ range (n + 1), (poly r).coeff k

private lemma normalized_coeff {n} (r : Fin n → ℝ) (hr : ∀ i, 0 ≤ r i) (k : ℕ) :
    (poly r).coeff k / total r = poissonBinomialPMF (fun i => 1 / (1 + r i)) k := by
  let d := ∏ i, (1 + r i)
  have hd : 0 < d := prod_pos (fun i _ => by have := hr i; positivity)
  have hdeg : (poly r).natDegree ≤ n := (natDegree_prod_le _ _).trans (by simp)
  have ht : total r = d := by
    have h := (eval_eq_sum_range' (p := poly r) (Nat.lt_succ_of_le hdeg) (1 : ℝ)).symm
    simpa only [one_pow, mul_one, poly, eval_prod, eval_add, eval_X, eval_C] using h
  have eqn : poly r = C d * pbPoly (fun i => 1 / (1 + r i)) := by
    simp only [d, pbPoly, map_prod, ← prod_mul_distrib]; apply prod_congr rfl
    intro i _; have hi : 1 + r i ≠ 0 := ne_of_gt (by have := hr i; positivity)
    rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_one_div_cancel hi, map_one, one_mul,
      mul_sub, mul_one, mul_one_div_cancel hi, add_sub_cancel_left]
  rw [ht, eqn, coeff_C_mul, coeff_pbPoly]; field_simp

private abbrev Params := ℕ → ℕ → unitInterval
private noncomputable abbrev mean (p : Params) (n : ℕ) : ℝ := ∑ k ∈ range n, (p n k : ℝ)
private noncomputable abbrev varSum (p : Params) (n : ℕ) : ℝ :=
  ∑ k ∈ range n, (p n k : ℝ) * (1 - (p n k : ℝ))
private noncomputable abbrev mass (p : Params) (n : ℕ) :=
  poissonBinomialPMF (fun i : Fin n => (p n i : ℝ))

-- Realize all rows on one probability space, using Boolean coordinates so the height
-- bound is pointwise, including when a factor corresponds to a deterministic trial.
private lemma trials (p : Params) :
    ∃ Ω : Type, ∃ _ : MeasurableSpace Ω, ∃ P : Measure Ω, ∃ B : ℕ → ℕ → Ω → ℕ,
      IsProbabilityMeasure P ∧ (∀ n k, Measurable (B n k)) ∧
      (∀ n k, HasLaw (B n k) (bernoulliMeasure 1 0 (p n k)) P) ∧
      (∀ n, iIndepFun (B n) P) ∧ (∀ n k ω, B n k ω ≤ 1) := by
  obtain ⟨Ω, mΩ, P, X, hM, hX, hI, hP⟩ := exists_hasLaw_indepFun (ι := ℕ × ℕ) (fun _ => Bool)
    (fun i => bernoulliMeasure true false (p i.1 i.2))
  let B (n k : ℕ) := Bool.toNat ∘ X (n, k)
  refine ⟨Ω, mΩ, P, B, hP, fun n k => (measurable_of_countable _).comp (hM _), ?_, ?_, ?_⟩
  · intro n k
    have h : HasLaw Bool.toNat (bernoulliMeasure 1 0 (p n k))
        (bernoulliMeasure true false (p n k)) :=
      ⟨(measurable_of_countable _).aemeasurable, by simp⟩
    exact h.comp (hX (n, k))
  · intro n
    exact (hI.precomp (g := fun k => (n, k)) (fun _ _ h => congrArg Prod.snd h)).comp
      (fun _ => Bool.toNat) (fun _ => measurable_of_countable _)
  · intro n k ω; change (X (n, k) ω).toNat ≤ 1; cases X (n, k) ω <;> decide

section Row
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

private lemma coin_integral {b : Ω → ℕ} {p : unitInterval}
    (hb : HasLaw b (bernoulliMeasure 1 0 p) P) (f : ℕ → ℝ) :
    ∫ ω, f (b ω) ∂P = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 :=
  (hb.integral_comp (measurable_of_countable f).aestronglyMeasurable).trans
    (integral_bernoulliMeasure 1 0 p f)

private lemma coin_integrable {b : Ω → ℕ} {p : unitInterval}
    (hb : HasLaw b (bernoulliMeasure 1 0 p) P) (f : ℕ → ℝ) : Integrable (fun ω => f (b ω)) P :=
  hb.integrable_comp (integrable_bernoulliMeasure 1 0 p f)

private abbrev count (B : ℕ → ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) := ∑ k ∈ range n, B n k ω

variable [IsProbabilityMeasure P]

private lemma count_integral {p : Params} {B : ℕ → ℕ → Ω → ℕ}
    (hm : ∀ n k, Measurable (B n k)) (hb : ∀ n k, HasLaw (B n k) (bernoulliMeasure 1 0 (p n k)) P)
    (hi : ∀ n, iIndepFun (B n) P) (bound : ∀ n k ω, B n k ω ≤ 1) (n : ℕ) (f : ℕ → ℝ) :
    (∫ ω, f (count B n ω) ∂P) = ∑ j ∈ range (n + 1), f j * mass p n j := by
  classical
  let Z := count B n
  have hZ : Measurable Z := (range n).measurable_fun_sum (fun k _ => hm n k)
  have small (ω) : Z ω ≤ n := by simpa using sum_le_sum (s := range n) (fun k _ => bound n k ω)
  have atom (j : ℕ) : P.real (Z ⁻¹' {j}) = mass p n j := by
    have law := bernoulli_sum_pmf (X := fun i : Fin n => B n i)
      (p := fun i : Fin n => (p n i : ℝ)) (fun i => ⟨(p n i).property, hb n i⟩)
      ((hi n).precomp Fin.val_injective) (fun i => hm n i) j
    have e : (fun ω => ∑ i : Fin n, B n i ω) = Z := by
      funext ω; exact Fin.sum_univ_eq_sum_range (fun k => B n k ω) n
    rw [e] at law; exact law
  calc (∫ ω, f (Z ω) ∂P) = ∫ ω, ∑ j ∈ range (n + 1), (Z ⁻¹' {j}).indicator (fun _ => f j) ω ∂P := by
          congr 1; funext ω
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, sum_ite_eq,
            Finset.mem_range, Nat.lt_succ_iff, small, ite_true]
       _ = _ := by
          rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator
            (hZ (measurableSet_singleton j)))]; apply sum_congr rfl; intro j _
          rw [integral_indicator_const _ (hZ (measurableSet_singleton j)), atom]; simp [mul_comm]

omit [IsProbabilityMeasure P] in
private lemma coin_mean {b : Ω → ℕ} {q : unitInterval}
    (hb : HasLaw b (bernoulliMeasure 1 0 q) P) : (∫ ω, (b ω : ℝ) ∂P) = q := by
  simpa using coin_integral hb (fun j => (j : ℝ))

omit [IsProbabilityMeasure P] in
private lemma coin_centered_sq {b : Ω → ℕ} {q : unitInterval}
    (hb : HasLaw b (bernoulliMeasure 1 0 q) P) (a : ℝ) :
    ∫ ω, (((b ω : ℝ) - q) / a) ^ 2 ∂P = (q : ℝ) * (1 - q) / a ^ 2 := by
  rw [coin_integral hb (fun j => (((j : ℝ) - q) / a) ^ 2)]
  simp only [Nat.cast_one, Nat.cast_zero]; ring

private lemma row_moments {p : Params} {B : ℕ → ℕ → Ω → ℕ}
    (hm : ∀ n k, Measurable (B n k)) (hb : ∀ n k, HasLaw (B n k) (bernoulliMeasure 1 0 (p n k)) P)
    (hi : ∀ n, iIndepFun (B n) P) (bound : ∀ n k ω, B n k ω ≤ 1) (n : ℕ) :
    (∑ k ∈ range (n + 1), (k : ℝ) * mass p n k) = mean p n ∧
      (∑ k ∈ range (n + 1), ((k : ℝ) - mean p n) ^ 2 * mass p n k) = varSum p n := by
  let T (k) (ω : Ω) : ℝ := B n k ω
  have he : ∀ k, ∫ ω, T k ω ∂P = p n k := fun k => coin_mean (hb n k)
  have hsum (ω) : (count B n ω : ℝ) = (∑ k ∈ range n, T k) ω := by simp [count, T]
  have hs : (∫ ω, (count B n ω : ℝ) ∂P) = mean p n := by
    simp only [count, Nat.cast_sum, mean]
    rw [integral_finsetSum _ (fun k _ => coin_integrable (hb n k) (fun j => (j : ℝ)))]
    exact sum_congr rfl fun k _ => he k
  constructor
  · exact (count_integral hm hb hi bound n (fun j => (j : ℝ))).symm.trans hs
  · rw [← count_integral hm hb hi bound n (fun j => ((j : ℝ) - mean p n) ^ 2)]
    have hind := (hi n).comp (fun _ j => (j : ℝ)) (fun _ => measurable_of_countable _)
    have ht (k) : Measurable (T k) := (measurable_of_countable _).comp (hm n k)
    have h2 (k) : MemLp (T k) 2 P := (memLp_two_iff_integrable_sq (ht k).aestronglyMeasurable).mpr
      (coin_integrable (hb n k) (fun j => (j : ℝ) ^ 2))
    have hv := IndepFun.variance_sum (s := range n) (X := T) (fun k _ => h2 k)
      (fun _ _ _ _ h => hind.indepFun h)
    have hmeas : Measurable (∑ k ∈ range n, T k) := by
      simpa only [← Finset.sum_apply] using (range n).measurable_fun_sum (fun k _ => ht k)
    rw [variance_eq_integral hmeas.aemeasurable] at hv
    have he' : (∫ ω, (∑ k ∈ range n, T k) ω ∂P) = mean p n := by simpa only [hsum] using hs
    rw [he'] at hv; simp_rw [hsum]
    refine hv.trans (sum_congr rfl fun k _ => ?_)
    rw [variance_eq_integral (ht k).aemeasurable, he k]
    simpa only [div_one, one_pow] using coin_centered_sq (hb n k) 1

private noncomputable abbrev scaled (p : Params) (B : ℕ → ℕ → Ω → ℕ) (n k : ℕ) (ω : Ω) :=
  ((B n k ω : ℝ) - p n k) / √(varSum p n)

omit [IsProbabilityMeasure P] in
private lemma lindeberg {p : Params} {B : ℕ → ℕ → Ω → ℕ} (bound : ∀ n k ω, B n k ω ≤ 1)
    (grow : Tendsto (varSum p) atTop atTop) : LindebergConditionTriangular (scaled p B) P := by
  intro ε hε
  have hg := Real.tendsto_sqrt_atTop.comp grow
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hg.eventually (eventually_gt_atTop (1 / ε))] with n hn
  change 1 / ε < √(varSum p n) at hn
  have hpos : 0 < √(varSum p n) := (one_div_pos.mpr hε).trans hn
  have hle (k ω) : |scaled p B n k ω| ≤ ε := by
    rw [scaled, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    have hb : (B n k ω : ℝ) ≤ 1 := by exact_mod_cast bound n k ω
    have hq := (p n k).property
    have hnonneg : (0 : ℝ) ≤ B n k ω := Nat.cast_nonneg _
    have ha : |(B n k ω : ℝ) - p n k| ≤ 1 := abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩
    exact ha.trans (by linarith [(div_lt_iff₀ hε).mp hn])
  symm; apply sum_eq_zero; intro k _
  have empty : {ω | ε < |scaled p B n k ω|} = ∅ :=
    eq_empty_of_forall_notMem fun ω => (hle k ω).not_gt
  simp [empty]

private lemma weak_limit {p : Params} {B : ℕ → ℕ → Ω → ℕ}
    (hm : ∀ n k, Measurable (B n k)) (hb : ∀ n k, HasLaw (B n k) (bernoulliMeasure 1 0 (p n k)) P)
    (hi : ∀ n, iIndepFun (B n) P) (bound : ∀ n k ω, B n k ω ≤ 1)
    (grow : Tendsto (varSum p) atTop atTop) (x : ℝ) :
    Tendsto (fun n => P.real {ω | ∑ k ∈ range n, scaled p B n k ω ≤ x}) atTop
      (𝓝 (cdf (gaussianReal 0 1) x)) := by
  let Y := scaled p B
  have mY (n k) : Measurable (Y n k) := by
    have mCast := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp (hm n k)
    exact (mCast.sub measurable_const).div_const _
  have hiY (n : ℕ) : iIndepFun ((Finset.range n).restrict (Y n)) P := by
    exact ((hi n).precomp (g := fun i : ↥(Finset.range n) => i.val) Subtype.val_injective).comp
      (fun i j => ((j : ℝ) - p n i.val) / √(varSum p n)) (fun _ => measurable_of_countable _)
  have hmean (n k) : ∫ ω, Y n k ω ∂P = 0 := by
    rw [coin_integral (hb n k) (fun j => ((j : ℝ) - p n k) / √(varSum p n))]
    simp only [Nat.cast_one, Nat.cast_zero]; ring
  have hv : Tendsto (fun n => ∑ k ∈ range n, ∫ ω, (Y n k ω) ^ 2 ∂P) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [grow.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    simp only [Y, scaled, coin_centered_sq (hb n _), ← sum_div, Real.sq_sqrt hn.le, one_pow]
    exact (div_self hn.ne').symm
  let Z (n) (ω : Ω) := ∑ k ∈ range n, Y n k ω
  have mZ (n) : Measurable (Z n) := (range n).measurable_fun_sum (fun k _ => mY n k)
  let law (n) : ProbabilityMeasure ℝ := ⟨P.map (Z n), (Measure.isProbabilityMeasure_map_iff
    (mZ n).aemeasurable).mpr inferInstance⟩
  let normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have conv : Tendsto law atTop (𝓝 normal) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    have h := lindeberg_feller_clt_triangular Y hiY (fun n k _ => mY n k) (fun n k _ => hmean n k)
      (fun n k _ => coin_integrable (hb n k) (fun j => (((j : ℝ) - p n k) / √(varSum p n)) ^ 2))
      1 one_pos hv (lindeberg bound grow)
    have e : (⟨(1 : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = 1 := by ext; norm_num
    rw [e] at h
    intro f
    convert h f using 2 <;> rfl
  have hnull : (normal : Measure ℝ) (frontier (Iic x)) = 0 := by
    change gaussianReal 0 1 _ = 0; rw [frontier_Iic]
    exact (nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero).measure_singleton x
  have port := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' conv hnull
  rw [cdf_eq_real]
  have event (i) : Z i ⁻¹' Iic x = {ω | ∑ k ∈ range i, scaled p B i k ω ≤ x} := rfl
  simpa only [Function.comp_def, law, normal, ProbabilityMeasure.coe_mk,
    Measure.map_apply (mZ _) measurableSet_Iic, event, measureReal_def] using
    (ENNReal.tendsto_toReal (measure_ne_top (normal : Measure ℝ) _)).comp port

private lemma cumulative {p : Params} {B : ℕ → ℕ → Ω → ℕ}
    (hm : ∀ n k, Measurable (B n k)) (hb : ∀ n k, HasLaw (B n k) (bernoulliMeasure 1 0 (p n k)) P)
    (hi : ∀ n, iIndepFun (B n) P) (bound : ∀ n k ω, B n k ω ≤ 1)
    (grow : Tendsto (varSum p) atTop atTop) (x : ℝ) :
    Tendsto (fun n => ∑ k ∈ (range (n + 1)).filter
      (fun k : ℕ => (k : ℝ) ≤ mean p n + x * √(varSum p n)), mass p n k) atTop
        (𝓝 (cdf (gaussianReal 0 1) x)) := by
  classical
  refine (weak_limit hm hb hi bound grow x).congr' ?_
  filter_upwards [grow.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
  let a := mean p n + x * √(varSum p n)
  let E := {ω | (count B n ω : ℝ) ≤ a}
  have ev : {ω | ∑ k ∈ range n, scaled p B n k ω ≤ x} = E := by
    ext ω
    change (∑ k ∈ range n, ((B n k ω : ℝ) - (p n k : ℝ)) / √(varSum p n)) ≤ x ↔ _
    rw [← sum_div, sum_sub_distrib, div_le_iff₀ (Real.sqrt_pos_of_pos hn)]
    change _ ↔ (count B n ω : ℝ) ≤ mean p n + x * √(varSum p n)
    simp only [count, Nat.cast_sum, mean]; constructor <;> intro h <;> linarith
  have mZ : Measurable (count B n) := (range n).measurable_fun_sum fun k _ => hm n k
  have mCast := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp mZ
  have hE : MeasurableSet E := measurableSet_le mCast measurable_const
  rw [ev, ← integral_indicator_one (μ := P) hE]
  have h := count_integral hm hb hi bound n (fun j => if (j : ℝ) ≤ a then 1 else 0)
  simpa only [Set.indicator_apply, E, Set.mem_ofPred_eq, Pi.one_apply, sum_filter,
    ite_mul, one_mul, zero_mul] using h

end Row

private noncomputable def prob (r : ℝ) (hr : 0 ≤ r) : unitInterval :=
  ⟨1 / (1 + r), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

private noncomputable def params (r : (n : ℕ) → Fin n → ℝ) (hr : ∀ n i, 0 ≤ r n i) : Params :=
  fun n k => if hk : k < n then prob (r n ⟨k, hk⟩) (hr ..) else 0

private lemma params_fin {r : (n : ℕ) → Fin n → ℝ} (hr : ∀ n i, 0 ≤ r n i) {n} (i : Fin n) :
    (params r hr n i : ℝ) = 1 / (1 + r n i) := by simp [params, i.isLt, prob]

private lemma means {r : (n : ℕ) → Fin n → ℝ} (hr : ∀ n i, 0 ≤ r n i) (n : ℕ) :
    mean (params r hr) n = ∑ i, 1 / (1 + r n i) := by
  rw [mean, ← Fin.sum_univ_eq_sum_range]; simp only [params_fin]

private lemma variances {r : (n : ℕ) → Fin n → ℝ} (hr : ∀ n i, 0 ≤ r n i) (n : ℕ) :
    varSum (params r hr) n = ∑ i, r n i / (1 + r n i) ^ 2 := by
  rw [varSum, ← Fin.sum_univ_eq_sum_range]; apply sum_congr rfl; intro i _
  rw [params_fin]; field_simp [show (1 + r n i) ≠ 0 by have := hr n i; positivity]; ring

end BenderCoefficients

open Polynomial Filter Topology ProbabilityTheory BenderCoefficients in
/-- **Bender's central limit theorem for polynomials with non-positive real zeros.** For each
natural number $n$ let $r_{n,0}, \dots, r_{n,n-1}$ be non-negative real numbers, and let $a(n,k)$
be the coefficient of $x^k$ in the real polynomial $A_n(x) = \prod_{i<n} (x + r_{n,i})$. Put
$\mu_n = \sum_{i<n} 1/(1 + r_{n,i})$ and $\sigma_n^2 = \sum_{i<n} r_{n,i}/(1 + r_{n,i})^2$, and let
$\sigma_n \ge 0$ be the square root of $\sigma_n^2$. Then for every $n$,
$\sum_{k=0}^{n} k\, a(n,k) / \sum_{k=0}^{n} a(n,k) = \mu_n$ and
$\sum_{k=0}^{n} (k - \mu_n)^2 a(n,k) / \sum_{k=0}^{n} a(n,k) = \sigma_n^2$. Moreover, if
$\sigma_n^2 \to \infty$ as $n \to \infty$, then for every real $x$,
$\sum_{0 \le k \le n,\ k \le \mu_n + x \sigma_n} a(n,k) / \sum_{k=0}^{n} a(n,k)$ tends to $\Phi(x)$
as $n \to \infty$, where $\Phi$ is the distribution function of the standard normal distribution.

Source: Ding and Zeng, *Some New Results on the Minuscule Polynomials of Type A*, Journal of
Integer Sequences 28 (2025), Article 25.1.2, Lemma 12 (Bender, Theorem 2). -/
public theorem bender_asymptotic_normality (r : (n : ℕ) → Fin n → ℝ)
    (hr : ∀ n i, 0 ≤ r n i) :
    let a : ℕ → ℕ → ℝ := fun n k => (∏ i, (X + C (r n i))).coeff k
    let μ : ℕ → ℝ := fun n => ∑ i, 1 / (1 + r n i)
    let σ2 : ℕ → ℝ := fun n => ∑ i, r n i / (1 + r n i) ^ 2
    (∀ n, (∑ k ∈ Finset.range (n + 1), (k : ℝ) * a n k) /
          (∑ k ∈ Finset.range (n + 1), a n k) = μ n ∧
        (∑ k ∈ Finset.range (n + 1), ((k : ℝ) - μ n) ^ 2 * a n k) /
          (∑ k ∈ Finset.range (n + 1), a n k) = σ2 n) ∧
    (Tendsto σ2 atTop atTop → ∀ x : ℝ,
      Tendsto (fun n => (∑ k ∈ (Finset.range (n + 1)).filter
          (fun k : ℕ => (k : ℝ) ≤ μ n + x * √(σ2 n)), a n k) /
          (∑ k ∈ Finset.range (n + 1), a n k))
        atTop (𝓝 (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x))) := by
  let p := params r hr
  obtain ⟨Ω, mΩ, P, B, hP, hm, hb, hi, bound⟩ := trials p
  have norm (n k : ℕ) : (poly (r n)).coeff k / total (r n) = mass p n k := by
    simpa only [p, mass, params_fin] using normalized_coeff (r n) (hr n) k
  constructor
  · intro n
    have h := row_moments hm hb hi bound n
    simpa only [Finset.sum_div, mul_div_assoc, norm, p, means, variances] using h
  · intro hg x
    have grow : Tendsto (varSum p) atTop atTop := by
      change Tendsto (fun n => varSum (params r hr) n) atTop atTop
      simpa only [variances] using hg
    have h := cumulative hm hb hi bound grow x
    simpa only [Finset.sum_div, norm, p, means, variances] using h

end MetaMathlibExt
