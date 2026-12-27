/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk

/-!
# Average the scores or count the votes?

Several judges score two answers, or several searches estimate two moves. One can add the
differences of the scores and take the better answer, or let every judge vote for the answer it
scored higher and take the majority. Which rule is wrong less often? Here the $K$ observations are
independent and normal with the same variance $\sigma^2 = v > 0$ and the mean $\Delta$ or $-\Delta$,
$\Delta > 0$, the sign saying which answer is better; a rule says "first" with a probability
$\varphi(x) \in [0, 1]$, and its average error is the mean of its two error probabilities, for the
mean $\Delta$ and for the mean $-\Delta$.

* `scoresLaw`: the law of $K$ independent normal observations of mean $m$ and variance $v$.
* `scoresLaw_isProbabilityMeasure`: this law is a probability measure.
* `averageError`: the average error of a rule.
* `pooledRule`: the rule that says "first" exactly when the sum of the observations is positive.
* `pooled_rule_optimal`: for $\Delta > 0$ and $v > 0$, no rule has a smaller average error than the
  pooled rule, whose average error is $\Phi(-\sqrt K \Delta/\sigma)$; for $K \ge 1$ both of its
  errors are $\Phi(-\sqrt K \Delta/\sigma)$, so no rule has a smaller maximum of its two errors
  either.
* `pooled_rule_unique`: for $K \ge 1$, $\Delta > 0$ and $v > 0$, a rule whose average error is at
  most that of the pooled rule agrees with the pooled rule almost everywhere.
* `vote_rules_worse`: for $K \ge 2$, $\Delta > 0$ and $v > 0$, every rule that uses only the votes,
  the signs of the observations, has a strictly larger average error, in particular the strict
  majority of positive signs with ties counted for the second answer.

**Reading.** A vote uses only which answer a judge prefers, not by how much. The pooled rule does
not depend on $\Delta$ or $v$, so it is the best rule for every $\Delta > 0$ at once. For $K = 3$
and $\Delta = \sigma$ the majority vote is wrong with probability
$3q^2(1 - q) + q^3 \approx 0.0675$, $q = \Phi(-1)$, against $\Phi(-\sqrt 3) \approx 0.0416$ for the
pooled rule (not formalized). The model needs independent normal noise of the same variance, whose
value need not be known, and the same sign convention for every judge; with outliers or judges on
different scales a vote can be better (not formalized). Nothing is claimed for other noise laws,
judges of different quality, dependent judges, or the size of the loss for many judges.

## References

* M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and
  D. Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent
  non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251,
  doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1 (not read; unverified).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace MathlibExt.Probability.Statistics.PoolOrVote

/-- **Law of $K$ independent normal observations.** For an integer $K \ge 0$, a real $m$ and
$v \ge 0$, the product on $\mathbb{R}^K$ of $K$ copies of the normal law of mean $m$ and variance
$v$ (the point mass at $m$ when $v = 0$).

Source: introduced here. -/
noncomputable def scoresLaw (K : ℕ) (m : ℝ) (v : ℝ≥0) : Measure (Fin K → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal m v

/-- **The law of $K$ independent normal observations is a probability measure.** For an integer
$K \ge 0$, a real $m$ and $v \ge 0$, the product on $\mathbb{R}^K$ of $K$ copies of the normal law
of mean $m$ and variance $v$ has total mass $1$.

Source: derived here. -/
instance scoresLaw_isProbabilityMeasure (K : ℕ) (m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (scoresLaw K m v) := by
  unfold scoresLaw; infer_instance

/-! ### The density of one law with respect to the other -/

-- The ratio of the two normal densities of one score.
private theorem gaussianReal_neg_eq_withDensity (Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal (-Δ) v =
      (gaussianReal Δ v).withDensity fun y ↦ ENNReal.ofReal (exp (-2 * Δ * y / v)) := by
  rw [gaussianReal_of_var_ne_zero _ hv, gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
  congr 1
  funext y
  simp only [Pi.mul_apply, gaussianPDF_def, gaussianPDFReal_def]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc _ (rexp _) (rexp _), ← exp_add]
  congr 3
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  field_simp
  ring

-- The law with mean `-Δ` has density `exp(-2Δ Σ x / v)` with respect to the law with mean `Δ`.
private theorem scoresLaw_neg_eq_withDensity (K : ℕ) (Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    scoresLaw K (-Δ) v = (scoresLaw K Δ v).withDensity fun x ↦
      ENNReal.ofReal (exp (-2 * Δ * (∑ i, x i) / v)) := by
  have h1 := gaussianReal_neg_eq_withDensity Δ hv
  have : ∀ _ : Fin K, SigmaFinite ((gaussianReal Δ v).withDensity
      fun y ↦ ENNReal.ofReal (exp (-2 * Δ * y / v))) := fun _ ↦ by rw [← h1]; infer_instance
  unfold scoresLaw
  simp_rw [h1]
  rw [Measure.pi_withDensity (fun _ ↦ by fun_prop)]
  congr 1
  funext x
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (exp_pos _).le), ← exp_sum]
  congr 2
  rw [Finset.mul_sum, Finset.sum_div]

/-! ### The law of the sum -/

-- The sum of the scores of a set `s` has the normal law of mean `|s| m` and variance `|s| v`.
private theorem map_sum_scoresLaw (K : ℕ) (m : ℝ) (v : ℝ≥0) (s : Finset (Fin K)) :
    (scoresLaw K m v).map (fun x ↦ ∑ i ∈ s, x i) = gaussianReal (s.card * m) (s.card * v) := by
  classical
  have hind : iIndepFun (fun i (x : Fin K → ℝ) ↦ x i) (scoresLaw K m v) :=
    iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) fun _ ↦ measurable_id.aemeasurable
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul,
      gaussianReal_zero_var, Measure.map_const, measure_univ, one_smul]
  | insert j s hj ih =>
    have hfun : (fun x : Fin K → ℝ ↦ ∑ i ∈ insert j s, x i) =
        (fun x ↦ ∑ i ∈ s, x i) + fun x ↦ x j := by
      funext x; simp [Finset.sum_insert hj, add_comm]
    rw [hfun, Finset.card_insert_of_notMem hj]
    have hX : HasLaw (fun x : Fin K → ℝ ↦ ∑ i ∈ s, x i)
        (gaussianReal (s.card * m) (s.card * v)) (scoresLaw K m v) :=
      ⟨(Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).aemeasurable, ih⟩
    have hY : HasLaw (fun x : Fin K → ℝ ↦ x j) (gaussianReal m v) (scoresLaw K m v) :=
      ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
    have hXY : IndepFun (fun x : Fin K → ℝ ↦ ∑ i ∈ s, x i) (fun x ↦ x j) (scoresLaw K m v) := by
      have h := hind.indepFun_finsetSum_of_notMem (fun i ↦ measurable_pi_apply i) hj
      convert h using 1
      funext x
      simp
    rw [gaussianReal_add_gaussianReal_of_indepFun hXY hX hY]
    congr 1
    · push_cast; ring
    · ext; push_cast; ring

-- The probability that a normal variable of mean `m` and variance `w > 0` is at most `0`.
private theorem gaussianReal_Iic_zero (m : ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    (gaussianReal m w).real (Set.Iic 0) = (gaussianReal 0 1).real (Set.Iic (-(m / √w))) := by
  have hw' : (0 : ℝ) < √w := Real.sqrt_pos.2 (by positivity)
  have hmap : gaussianReal m w = ((gaussianReal 0 1).map (√w * ·)).map (· + m) := by
    rw [gaussianReal_map_const_mul, gaussianReal_map_add_const]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg w)]
  rw [hmap, measureReal_def, measureReal_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.map_apply (by fun_prop) (measurableSet_Iic.preimage (by fun_prop))]
  congr 2
  ext z
  simp only [Set.mem_preimage, Set.mem_Iic]
  rw [le_neg, div_le_iff₀ hw']
  constructor <;> intro h <;> linarith

/-! ### Errors of rules -/

/-- **Average error of a rule.** For an integer $K \ge 0$, reals $\Delta$ and $v \ge 0$, and a
function $\varphi$ on $\mathbb{R}^K$, read as the probability of saying "first", let $P_m$ be the
law of $K$ independent normal observations of mean $m$ and variance $v$. The average error is
$$\frac12\Bigl(\int (1 - \varphi)\, dP_\Delta + \int \varphi \, dP_{-\Delta}\Bigr),$$
the mean of the probability of saying "second" when the mean is $\Delta$ and of saying "first" when
it is $-\Delta$.

Source: introduced here. -/
noncomputable def averageError (K : ℕ) (Δ : ℝ) (v : ℝ≥0) (φ : (Fin K → ℝ) → ℝ) : ℝ :=
  ((∫ x, (1 - φ x) ∂scoresLaw K Δ v) + ∫ x, φ x ∂scoresLaw K (-Δ) v) / 2

/-- **Pooled rule.** For an integer $K \ge 0$ and $x \in \mathbb{R}^K$, the value $1$, "first", when
$x_1 + \dots + x_K > 0$, and $0$, "second", otherwise.

Source: introduced here. -/
noncomputable def pooledRule (K : ℕ) (x : Fin K → ℝ) : ℝ := if 0 < ∑ i, x i then 1 else 0

open MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk in
-- The density ratio and the hinge risk of a rule with values in `[0, 1]`.
private theorem hingeRisk_eq (K : ℕ) (Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) {φ : (Fin K → ℝ) → ℝ}
    (hφ01 : ∀ x, φ x ∈ Set.Icc 0 1) :
    hingeRisk (scoresLaw K Δ v) (fun x ↦ exp (-2 * Δ * (∑ i, x i) / v)) (fun _ ↦ 1) 1 1 φ =
      2 * averageError K Δ v φ := by
  have hdens := scoresLaw_neg_eq_withDensity K Δ hv
  have h1 : ∫ x, 1 * φ x * exp (-2 * Δ * (∑ i, x i) / v) ∂scoresLaw K Δ v =
      ∫ x, φ x ∂scoresLaw K (-Δ) v := by
    rw [hdens, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [smul_eq_mul, one_mul, ENNReal.toReal_ofReal (exp_pos _).le]
    ring
  have h2 : ∫ x, max 0 (1 - 1 * φ x) * 1 ∂scoresLaw K Δ v = ∫ x, (1 - φ x) ∂scoresLaw K Δ v := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [one_mul, mul_one]
    exact max_eq_right (by linarith [(hφ01 x).2])
  unfold hingeRisk averageError
  rw [h1, h2]
  ring

-- The likelihood-ratio rule is the pooled rule.
private theorem likelihoodRatioRule_eq (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ≥0} (hv : v ≠ 0) :
    MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk.likelihoodRatioRule
      (fun x : Fin K → ℝ ↦ exp (-2 * Δ * (∑ i, x i) / v)) (fun _ ↦ 1) 1 = pooledRule K := by
  funext x
  have hv' : (0 : ℝ) < v := by positivity
  simp only [MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk.likelihoodRatioRule,
    pooledRule, mul_one]
  congr 1
  rw [Real.exp_lt_one_iff, div_neg_iff]
  apply propext
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact absurd h (not_lt.2 hv'.le)
    · nlinarith
  · intro h
    exact Or.inr ⟨by nlinarith, hv'⟩

-- The pooled rule has values in `[0, 1]`.
private theorem pooledRule_mem (K : ℕ) (x : Fin K → ℝ) : pooledRule K x ∈ Set.Icc 0 1 := by
  unfold pooledRule; split_ifs <;> norm_num

-- The standard normal law is symmetric.
private theorem stdNormal_Iic_neg (t : ℝ) :
    (gaussianReal 0 1).real (Set.Iic (-t)) = 1 - (gaussianReal 0 1).real (Set.Iic t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  have hsym : gaussianReal 0 1 = (gaussianReal 0 1).map (fun x ↦ -x) := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Iic (-t) = Set.Ici t := by
    ext x; simp
  calc (gaussianReal 0 1).real (Set.Iic (-t))
      = ((gaussianReal 0 1).map (fun x ↦ -x)).real (Set.Iic (-t)) := by rw [← hsym]
    _ = (gaussianReal 0 1).real (Set.Ici t) := by
        rw [measureReal_def, measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic,
          hpre]
    _ = (gaussianReal 0 1).real (Set.Ioi t) :=
        (measureReal_congr (Ioi_ae_eq_Ici' (measure_singleton t))).symm
    _ = 1 - (gaussianReal 0 1).real (Set.Iic t) := by
        rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

-- The density ratio: measurable, nonnegative and integrable.
private theorem ratio_props (K : ℕ) (Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measurable (fun x : Fin K → ℝ ↦ exp (-2 * Δ * (∑ i, x i) / v)) ∧
    Integrable (fun x : Fin K → ℝ ↦ exp (-2 * Δ * (∑ i, x i) / v)) (scoresLaw K Δ v) := by
  have hm : Measurable (fun x : Fin K → ℝ ↦ exp (-2 * Δ * (∑ i, x i) / v)) := by fun_prop
  refine ⟨hm, hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le)]
  have h := congrArg (fun μ : Measure (Fin K → ℝ) ↦ μ Set.univ)
    (scoresLaw_neg_eq_withDensity K Δ hv)
  simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  rw [← h]
  exact ENNReal.one_lt_top

open MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk in
-- The pooled rule has the least average error.
private theorem averageError_pooled_le (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ≥0} (hv : v ≠ 0)
    {φ : (Fin K → ℝ) → ℝ} (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Set.Icc 0 1) :
    averageError K Δ v (pooledRule K) ≤ averageError K Δ v φ := by
  obtain ⟨hm, hi⟩ := ratio_props K Δ hv
  have h := hingeRisk_likelihoodRatioRule_le (ρ := scoresLaw K Δ v) (ω := 1) (δ := 1) (K := φ) hm
    measurable_const (Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le) hi
    (integrable_const 1) zero_le_one hφ.aemeasurable
    (Filter.Eventually.of_forall fun x ↦ (hφ01 x).1)
    (hi.mono' (hφ.mul hm).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 x).1, abs_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (exp_pos _).le (hφ01 x).2))
  rw [likelihoodRatioRule_eq K hΔ hv, hingeRisk_eq K Δ hv (pooledRule_mem K),
    hingeRisk_eq K Δ hv hφ01] at h
  linarith

-- The two errors of the pooled rule, for at least one score.
private theorem pooled_errors {K : ℕ} (hK : 1 ≤ K) (Δ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    (scoresLaw K Δ v).real {x | ∑ i, x i ≤ 0} =
        (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) ∧
      (scoresLaw K (-Δ) v).real {x | 0 < ∑ i, x i} =
        (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) := by
  have hK0 : (K : ℝ≥0) * v ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : K ≠ 0)) hv
  have hsq : (K : ℝ) * Δ / √((K : ℝ≥0) * v : ℝ≥0) = √K * Δ / √v := by
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg K)]
    have hs : √(K : ℝ) ≠ 0 := (Real.sqrt_pos.2 hKpos).ne'
    have hv' : √(v : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    rw [div_eq_div_iff (mul_ne_zero hs hv') hv']
    have hKK : √(K : ℝ) * √K = K := Real.mul_self_sqrt (Nat.cast_nonneg K)
    linear_combination (-(Δ * √(v : ℝ))) * hKK
  have hlaw : ∀ m, (scoresLaw K m v).map (fun x ↦ ∑ i, x i) = gaussianReal (K * m) (K * v) := by
    intro m
    have := map_sum_scoresLaw K m v Finset.univ
    simpa using this
  have hmeas : Measurable (fun x : Fin K → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  constructor
  · have h1 : (scoresLaw K Δ v).real {x | ∑ i, x i ≤ 0} =
        (gaussianReal (K * Δ) (K * v)).real (Set.Iic 0) := by
      rw [← hlaw, measureReal_def, measureReal_def, Measure.map_apply hmeas measurableSet_Iic]
      rfl
    rw [h1, gaussianReal_Iic_zero _ hK0, hsq]
  · have h1 : (scoresLaw K (-Δ) v).real {x | 0 < ∑ i, x i} =
        1 - (gaussianReal (K * -Δ) (K * v)).real (Set.Iic 0) := by
      rw [← hlaw, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic, measureReal_def,
        measureReal_def, Measure.map_apply hmeas measurableSet_Ioi]
      rfl
    rw [h1, gaussianReal_Iic_zero _ hK0, mul_neg, neg_div, neg_neg, hsq, stdNormal_Iic_neg]

-- The two errors of the pooled rule as probabilities of half-spaces.
private theorem pooled_error_integrals (K : ℕ) (Δ : ℝ) (v : ℝ≥0) :
    ∫ x, (1 - pooledRule K x) ∂scoresLaw K Δ v = (scoresLaw K Δ v).real {x | ∑ i, x i ≤ 0} ∧
    ∫ x, pooledRule K x ∂scoresLaw K (-Δ) v = (scoresLaw K (-Δ) v).real {x | 0 < ∑ i, x i} := by
  have hmeas : Measurable (fun x : Fin K → ℝ ↦ ∑ i, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  constructor
  · have h : (fun x ↦ 1 - pooledRule K x) = Set.indicator {x : Fin K → ℝ | ∑ i, x i ≤ 0} 1 := by
      funext x
      simp only [pooledRule, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
      split_ifs with h1 h2 h2
      · linarith
      · norm_num
      · norm_num
      · push Not at h1 h2; linarith
    rw [h, integral_indicator_one (measurableSet_le hmeas measurable_const)]
  · have h : pooledRule K = Set.indicator {x : Fin K → ℝ | 0 < ∑ i, x i} 1 := by
      funext x
      simp only [pooledRule, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
    rw [h, integral_indicator_one (measurableSet_lt measurable_const hmeas)]

/-- **For $K \ge 0$ independent normal observations of variance $v > 0$ and mean $\Delta$ or
$-\Delta$ with $\Delta > 0$, no rule has a smaller average error than the pooled rule, which says
"first" when the sum is positive; its average error is $\Phi(-\sqrt K \Delta/\sigma)$,
$\sigma = \sqrt v$; for $K \ge 1$ both of its errors equal $\Phi(-\sqrt K \Delta/\sigma)$, so no
rule has a smaller maximum of its two errors either.** Let $K \ge 0$ be an integer, $\Delta > 0$ and
$\sigma^2 = v > 0$ real numbers. Under $P_m$, for a real $m$, the observations
$x = (x_1, \dots, x_K)$ are independent and normal with mean $m$ and variance $v$. A rule says
"first" with probability $\varphi(x) \in [0, 1]$, where $\varphi$ is measurable; its errors are
$e_+(\varphi) = \int (1 - \varphi)\, dP_\Delta$, the probability of saying "second" when the mean is
$\Delta$, and $e_-(\varphi) = \int \varphi \, dP_{-\Delta}$, the probability of saying "first" when
the mean is $-\Delta$, and its average error is $(e_+(\varphi) + e_-(\varphi))/2$; no prior law is
meant. The pooled rule says "first" exactly when $x_1 + \dots + x_K > 0$, and $\Phi(t) = P(Z \le t)$
for a standard normal $Z$. Then:

1. every rule $\varphi$ has an average error at least that of the pooled rule;
2. the average error of the pooled rule is $\Phi(-\sqrt K \Delta/\sigma)$;
3. if $K \ge 1$, then $P_\Delta(x_1 + \dots + x_K \le 0) = \Phi(-\sqrt K \Delta/\sigma)$ and
   $P_{-\Delta}(x_1 + \dots + x_K > 0) = \Phi(-\sqrt K \Delta/\sigma)$, and every rule $\varphi$ has
   $\max(e_+(\varphi), e_-(\varphi))$ at least the maximum of the two errors of the pooled rule.

Source: derived here, except that item 1 is a case, with the measure $P_\Delta$, the densities
$\exp(-2\Delta(x_1 + \dots + x_K)/v)$ of $P_{-\Delta}$ and $1$ of $P_\Delta$, both weights equal to
$1$ and the score $\varphi$, of the minimization of the hinge risk by the likelihood-ratio rule: M.
Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J. Bi, R. J. O'Neill, Z. Chi and D.
Aguiar, "Deep statistical modelling of nanopore sequencing translocation times reveals latent non-B
DNA structures", Bioinformatics 39 (Suppl. 1) (2023), i242–i251, doi:10.1093/bioinformatics/btad220,
Section 4.2, Proposition 1, Eq. (3) (not read; unverified). -/
theorem pooled_rule_optimal (K : ℕ) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ φ : (Fin K → ℝ) → ℝ, Measurable φ → (∀ x, φ x ∈ Set.Icc 0 1) →
      averageError K Δ v (pooledRule K) ≤ averageError K Δ v φ) ∧
    averageError K Δ v (pooledRule K) = (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) ∧
    (1 ≤ K → (scoresLaw K Δ v).real {x | ∑ i, x i ≤ 0} =
        (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) ∧
      (scoresLaw K (-Δ) v).real {x | 0 < ∑ i, x i} =
        (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) ∧
      ∀ φ : (Fin K → ℝ) → ℝ, Measurable φ → (∀ x, φ x ∈ Set.Icc 0 1) →
        max (∫ x, (1 - pooledRule K x) ∂scoresLaw K Δ v) (∫ x, pooledRule K x ∂scoresLaw K (-Δ) v)
          ≤ max (∫ x, (1 - φ x) ∂scoresLaw K Δ v) (∫ x, φ x ∂scoresLaw K (-Δ) v)) := by
  obtain ⟨hE₁, hE₂⟩ := pooled_error_integrals K Δ v
  have hval : averageError K Δ v (pooledRule K) =
      (gaussianReal 0 1).real (Set.Iic (-(√K * Δ / √v))) := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · -- with no score the pooled rule never says first, and every error averages to `1/2`
      have h0 : pooledRule 0 = fun _ ↦ 0 := by funext x; simp [pooledRule]
      have hhalf := stdNormal_Iic_neg 0
      rw [neg_zero] at hhalf
      simp only [averageError, h0, sub_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
        mul_zero, add_zero, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_div, neg_zero]
      linarith
    · obtain ⟨h₁, h₂⟩ := pooled_errors hK Δ hv
      rw [averageError, hE₁, hE₂, h₁, h₂]
      ring
  refine ⟨fun φ hφ hφ01 ↦ averageError_pooled_le K hΔ hv hφ hφ01, hval, fun hK ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := pooled_errors hK Δ hv
  refine ⟨h₁, h₂, fun φ hφ hφ01 ↦ ?_⟩
  rw [hE₁, hE₂, h₁, h₂, max_self, ← hval]
  have := averageError_pooled_le K hΔ hv hφ hφ01
  unfold averageError at this
  calc _ ≤ ((∫ x, (1 - φ x) ∂scoresLaw K Δ v) + ∫ x, φ x ∂scoresLaw K (-Δ) v) / 2 := this
    _ ≤ _ := by
        rcases le_total (∫ x, (1 - φ x) ∂scoresLaw K Δ v) (∫ x, φ x ∂scoresLaw K (-Δ) v) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]; linarith

open MathlibExt.Probability.Statistics.LikelihoodRatioHingeRisk in
/-- **For $K \ge 1$ independent normal observations of variance $v > 0$ and mean $\Delta$ or
$-\Delta$ with $\Delta > 0$, a rule whose average error is at most that of the pooled rule agrees
with the pooled rule almost everywhere, under both laws.** Let $K \ge 0$ be an integer, $\Delta > 0$
and $\sigma^2 = v > 0$ real numbers. Under $P_m$, for a real $m$, the observations
$x = (x_1, \dots, x_K)$ are independent and normal with mean $m$ and variance $v$. A rule says
"first" with probability $\varphi(x) \in [0, 1]$, where $\varphi$ is measurable; its errors are
$e_+(\varphi) = \int (1 - \varphi)\, dP_\Delta$, the probability of saying "second" when the mean is
$\Delta$, and $e_-(\varphi) = \int \varphi \, dP_{-\Delta}$, the probability of saying "first" when
the mean is $-\Delta$, and its average error is $(e_+(\varphi) + e_-(\varphi))/2$; no prior law is
meant. The pooled rule says "first" exactly when $x_1 + \dots + x_K > 0$, and $\Phi(t) = P(Z \le t)$
for a standard normal $Z$. Let $K \ge 1$ and let $\varphi$ be a rule whose average error is at most
that of the pooled rule. Then $\varphi(x)$ equals the value of the pooled rule at $x$ for
$P_\Delta$-almost every $x$ and for $P_{-\Delta}$-almost every $x$.

Source: derived here, except that the agreement off the set $x_1 + \dots + x_K = 0$ is a case, with
the measure $P_\Delta$, the densities $\exp(-2\Delta(x_1 + \dots + x_K)/v)$ and $1$, both weights
equal to $1$ and the score $\varphi$, of the agreement of the minimizers of the hinge risk with the
likelihood-ratio rule off ties: M. Hosseini, A. Palmer, W. Manka, P. G. S. Grady, V. Patchigolla, J.
Bi, R. J. O'Neill, Z. Chi and D. Aguiar, "Deep statistical modelling of nanopore sequencing
translocation times reveals latent non-B DNA structures", Bioinformatics 39 (Suppl. 1) (2023),
i242–i251, doi:10.1093/bioinformatics/btad220, Section 4.2, Proposition 1, Eq. (3) (not read;
unverified). -/
theorem pooled_rule_unique {K : ℕ} (hK : 1 ≤ K) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ≥0} (hv : v ≠ 0)
    {φ : (Fin K → ℝ) → ℝ} (hφ : Measurable φ) (hφ01 : ∀ x, φ x ∈ Set.Icc 0 1)
    (h : averageError K Δ v φ ≤ averageError K Δ v (pooledRule K)) :
    φ =ᵐ[scoresLaw K Δ v] pooledRule K ∧ φ =ᵐ[scoresLaw K (-Δ) v] pooledRule K := by
  obtain ⟨hm, hi⟩ := ratio_props K Δ hv
  have hle : hingeRisk (scoresLaw K Δ v) (fun x ↦ exp (-2 * Δ * (∑ i, x i) / v)) (fun _ ↦ 1) 1 1
      φ ≤ hingeRisk (scoresLaw K Δ v) (fun x ↦ exp (-2 * Δ * (∑ i, x i) / v)) (fun _ ↦ 1) 1 1
      (likelihoodRatioRule (fun x ↦ exp (-2 * Δ * (∑ i, x i) / v)) (fun _ ↦ 1) 1) := by
    rw [likelihoodRatioRule_eq K hΔ hv, hingeRisk_eq K Δ hv (pooledRule_mem K),
      hingeRisk_eq K Δ hv hφ01]
    linarith
  have hae := ae_min_one_eq_likelihoodRatioRule (ρ := scoresLaw K Δ v) hm measurable_const
    (Filter.Eventually.of_forall fun _ ↦ (exp_pos _).le) hi (integrable_const 1) one_pos
    hφ.aemeasurable (Filter.Eventually.of_forall fun x ↦ (hφ01 x).1)
    (hi.mono' (hφ.mul hm).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ01 x).1, abs_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (exp_pos _).le (hφ01 x).2)) hle
  rw [likelihoodRatioRule_eq K hΔ hv] at hae
  -- the hyperplane where the sum is `0` has probability `0`
  have hnull : ∀ᵐ x ∂scoresLaw K Δ v, ∑ i, x i ≠ 0 := by
    have hK0 : (K : ℝ≥0) * v ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : K ≠ 0)) hv
    have := nullSingletonClass_gaussianReal (μ := K * Δ) hK0
    have hlaw : (scoresLaw K Δ v).map (fun x ↦ ∑ i, x i) = gaussianReal (K * Δ) (K * v) := by
      simpa using map_sum_scoresLaw K Δ v Finset.univ
    rw [ae_iff]
    simp only [ne_eq, not_not]
    have hmeas : Measurable (fun x : Fin K → ℝ ↦ ∑ i, x i) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
    have h0 : (scoresLaw K Δ v) {x | ∑ i, x i = 0} =
        ((scoresLaw K Δ v).map (fun x ↦ ∑ i, x i)) {0} := by
      rw [Measure.map_apply hmeas (measurableSet_singleton 0)]
      rfl
    rw [h0, hlaw]
    exact measure_singleton 0
  have hP : φ =ᵐ[scoresLaw K Δ v] pooledRule K := by
    filter_upwards [hae, hnull] with x hx hx0
    have hne : exp (-2 * Δ * (∑ i, x i) / v) ≠ 1 * 1 := by
      rw [mul_one, Ne, Real.exp_eq_one_iff]
      have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
      field_simp
      intro h0
      apply hx0
      have : Δ * ∑ i, x i = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hΔ.ne'
      · exact h
    rw [← hx hne, min_eq_left (hφ01 x).2]
  refine ⟨hP, ?_⟩
  rw [scoresLaw_neg_eq_withDensity K Δ hv]
  exact (withDensity_absolutelyContinuous _ _).ae_le hP

/-! ### Rules that use only the votes -/

-- A box of positive probability on which the votes are `(+, -, +, …, +)` and the sum is positive,
-- and another one on which the sum is negative.
private theorem two_boxes (k : ℕ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∃ A B : Set (Fin (k + 2) → ℝ), 0 < scoresLaw (k + 2) m v A ∧ 0 < scoresLaw (k + 2) m v B ∧
      (∀ x ∈ A, 0 < ∑ i, x i ∧ ∀ i, (0 < x i ↔ i ≠ 1)) ∧
      (∀ x ∈ B, ∑ i, x i < 0 ∧ ∀ i, (0 < x i ↔ i ≠ 1)) := by
  set loA : Fin (k + 2) → ℝ := Fin.cons ((k : ℝ) + 2) (Fin.cons (-1) fun _ ↦ 0) with hA
  set loB : Fin (k + 2) → ℝ := Fin.cons 0 (Fin.cons (-((k : ℝ) + 3)) fun _ ↦ 0) with hB
  have hbox : ∀ lo : Fin (k + 2) → ℝ,
      0 < scoresLaw (k + 2) m v (Set.univ.pi fun i ↦ Set.Ioo (lo i) (lo i + 1)) := by
    intro lo
    rw [scoresLaw, Measure.pi_pi]
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ ↦ fun h0 ↦ ?_)
    have := gaussianReal_absolutelyContinuous' m hv h0
    simp at this
  -- the sum splits into the first two scores and the others
  have hsum : ∀ x : Fin (k + 2) → ℝ, ∑ i, x i = x 0 + (x 1 + ∑ j : Fin k, x j.succ.succ) := by
    intro x
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    rfl
  have hsigns : ∀ lo : Fin (k + 2) → ℝ, 0 ≤ lo 0 → lo 1 + 1 ≤ 0 →
      (∀ j : Fin k, 0 ≤ lo j.succ.succ) →
      ∀ x ∈ (Set.univ.pi fun i ↦ Set.Ioo (lo i) (lo i + 1)), ∀ i, (0 < x i ↔ i ≠ 1) := by
    intro lo h0 h1 h2 x hx i
    have hxi := fun i ↦ hx i (Set.mem_univ i)
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · refine ⟨fun _ ↦ ?_, fun _ ↦ lt_of_le_of_lt h0 (hxi 0).1⟩
      intro h
      have := congrArg Fin.val h
      simp at this
    · refine ⟨fun h ↦ absurd h (not_lt.2 ((hxi 1).2.le.trans h1)), fun h ↦ absurd rfl h⟩
    · refine ⟨fun _ ↦ ?_, fun _ ↦ lt_of_le_of_lt (h2 j') (hxi j'.succ.succ).1⟩
      intro h
      have := congrArg Fin.val h
      simp at this
  refine ⟨Set.univ.pi fun i ↦ Set.Ioo (loA i) (loA i + 1),
    Set.univ.pi fun i ↦ Set.Ioo (loB i) (loB i + 1), hbox loA, hbox loB, fun x hx ↦ ⟨?_, ?_⟩,
    fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hxi := fun i ↦ hx i (Set.mem_univ i)
    have h0 := (hxi 0).1
    have h1 := (hxi 1).1
    have h2 : 0 ≤ ∑ j : Fin k, x j.succ.succ :=
      Finset.sum_nonneg fun j _ ↦ le_of_lt (by simpa [hA] using (hxi j.succ.succ).1)
    simp only [hA, Fin.cons_zero, Fin.cons_one] at h0 h1
    rw [hsum]
    linarith
  · have h0 : 0 ≤ loA 0 := by
      simp only [hA, Fin.cons_zero]
      positivity
    exact hsigns loA h0 (by simp [hA]) (fun j ↦ by simp [hA]) x hx
  · have hxi := fun i ↦ hx i (Set.mem_univ i)
    have h0 := (hxi 0).2
    have h1 := (hxi 1).2
    have h2 : ∑ j : Fin k, x j.succ.succ ≤ k := by
      calc ∑ j : Fin k, x j.succ.succ ≤ ∑ _j : Fin k, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ le_of_lt (by simpa [hB] using (hxi j.succ.succ).2)
        _ = k := by simp
    simp only [hB, Fin.cons_zero, Fin.cons_one] at h0 h1
    rw [hsum]
    linarith
  · exact hsigns loB (by simp [hB]) (by simp [hB]; linarith) (fun j ↦ by simp [hB]) x hx

/-- **For $K \ge 2$ independent normal observations of variance $v > 0$ and mean $\Delta$ or
$-\Delta$ with $\Delta > 0$, every rule that uses only the signs of the observations, in particular
the strict majority of positive signs with ties counted for the second answer, has a strictly larger
average error than the pooled rule.** Let $K \ge 0$ be an integer, $\Delta > 0$ and
$\sigma^2 = v > 0$ real numbers. Under $P_m$, for a real $m$, the observations
$x = (x_1, \dots, x_K)$ are independent and normal with mean $m$ and variance $v$. A rule says
"first" with probability $\varphi(x) \in [0, 1]$, where $\varphi$ is measurable; its errors are
$e_+(\varphi) = \int (1 - \varphi)\, dP_\Delta$, the probability of saying "second" when the mean is
$\Delta$, and $e_-(\varphi) = \int \varphi \, dP_{-\Delta}$, the probability of saying "first" when
the mean is $-\Delta$, and its average error is $(e_+(\varphi) + e_-(\varphi))/2$; no prior law is
meant. The pooled rule says "first" exactly when $x_1 + \dots + x_K > 0$, and $\Phi(t) = P(Z \le t)$
for a standard normal $Z$. Let $K \ge 2$. Then:

1. for every function $g$ from $\{\text{true}, \text{false}\}^K$ to $[0, 1]$, the rule
   $x \mapsto g(\text{whether } x_1 > 0, \dots, \text{whether } x_K > 0)$ has an average error
   strictly larger than that of the pooled rule;
2. the rule that says "first" exactly when more than $K/2$ of the $x_i$ are positive has an average
   error strictly larger than that of the pooled rule.

Source: derived here. -/
theorem vote_rules_worse {K : ℕ} (hK : 2 ≤ K) {Δ : ℝ} (hΔ : 0 < Δ) {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ g : (Fin K → Bool) → ℝ, (∀ b, g b ∈ Set.Icc 0 1) →
      averageError K Δ v (pooledRule K) <
        averageError K Δ v (fun x ↦ g fun i ↦ decide (0 < x i))) ∧
    averageError K Δ v (pooledRule K) < averageError K Δ v
      (fun x ↦ if K < 2 * (Finset.univ.filter fun i ↦ 0 < x i).card then 1 else 0) := by
  have hgen : ∀ g : (Fin K → Bool) → ℝ, (∀ b, g b ∈ Set.Icc 0 1) →
      averageError K Δ v (pooledRule K) <
        averageError K Δ v (fun x ↦ g fun i ↦ decide (0 < x i)) := by
    intro g hg
    have hsm : Measurable (fun x : Fin K → ℝ ↦ fun i ↦ decide (0 < x i)) := by
      refine Measurable.of_eval fun i ↦ measurable_to_countable' fun b ↦ ?_
      have hm : MeasurableSet {x : Fin K → ℝ | 0 < x i} :=
        measurableSet_lt measurable_const (measurable_pi_apply i)
      cases b
      · convert hm.compl using 1
        ext x; simp
      · convert hm using 1
        ext x; simp
    have hφ : Measurable (fun x : Fin K → ℝ ↦ g fun i ↦ decide (0 < x i)) :=
      (measurable_of_finite g).comp hsm
    refine lt_of_le_of_ne ((pooled_rule_optimal K hΔ hv).1 _ hφ fun x ↦ hg _) fun heq ↦ ?_
    obtain ⟨hP, -⟩ := pooled_rule_unique (by omega) hΔ hv hφ (fun x ↦ hg _) heq.ge
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
    obtain ⟨A, B, hA, hB, hAx, hBx⟩ := two_boxes k Δ hv
    -- on both boxes the votes are the same, so the rule takes one value there
    set s₀ : Fin (k + 2) → Bool := fun i ↦ decide (i ≠ 1)
    have hvotes : ∀ x : Fin (k + 2) → ℝ, (∀ i, (0 < x i ↔ i ≠ 1)) →
        (fun i ↦ decide (0 < x i)) = s₀ := fun x hx ↦ by
      funext i; simp only [s₀, hx i]
    have hbad : ∀ C : Set (Fin (k + 2) → ℝ), C ⊆ {x | (g fun i ↦ decide (0 < x i)) ≠
        pooledRule (k + 2) x} → scoresLaw (k + 2) Δ v C = 0 := fun C hC ↦
      measure_mono_null hC (ae_iff.1 hP)
    by_cases hc : g s₀ = 1
    · refine (hB.ne' (hbad B fun x hx ↦ ?_))
      obtain ⟨hneg, hsg⟩ := hBx x hx
      simp only [Set.mem_ofPred_eq, hvotes x hsg, hc, pooledRule, not_lt.2 hneg.le, ite_false]
      norm_num
    · refine (hA.ne' (hbad A fun x hx ↦ ?_))
      obtain ⟨hpos, hsg⟩ := hAx x hx
      simp only [Set.mem_ofPred_eq, hvotes x hsg, pooledRule, hpos, ite_true]
      exact hc
  refine ⟨hgen, ?_⟩
  have h := hgen (fun b ↦ if K < 2 * (Finset.univ.filter fun i ↦ b i = true).card then 1 else 0)
    (fun b ↦ by split_ifs <;> norm_num)
  convert h using 3
  simp

end MathlibExt.Probability.Statistics.PoolOrVote
