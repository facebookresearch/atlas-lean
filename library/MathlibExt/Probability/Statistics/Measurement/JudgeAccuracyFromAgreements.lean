/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.LatentMoments
public import MathlibExt.Probability.Statistics.Measurement.FactorAnalysis

/-!
# The accuracies of three judges from the rates at which they agree

Judges, human raters or models, label items as yes or no, and the truth is unknown. How good is each
judge, when only the verdicts are seen? This module answers in the model where each judge is right
with the same probability on yes items and on no items, and the verdicts are independent given the
truth.

Let $J$ be a finite set of judges, $\rho$ the law of the truth $z \in \{\text{yes}, \text{no}\}$ of
an item, and $a_j \in [0, 1]$ the accuracy of judge $j$: given $z$, the verdicts are independent and
judge $j$ is right with probability $a_j$, on yes items and on no items alike (on both classes).
Let $A_{ij}$ be the probability that judges $i$ and $j$ agree.

* `verdictLaw`: the law of the verdicts of judges each right with probability $a_j \in [0, 1]$ on
  both classes, independently given the truth.
* `agreement_eq`: for judges each right with probability $a_j \in [0, 1]$ on both classes,
  independently given the truth, every law $\rho$ of the truth and judges $j \ne k$,
  $2 A_{jk} - 1 = (2 a_j - 1)(2 a_k - 1)$.
* `accuracy_from_agreements`: for judges each right with probability $a_j \in [0, 1]$ on both
  classes, independently given the truth, every $\rho$ and distinct judges $j, k, l$ with
  $a_k \ne 1/2$ and $a_l \ne 1/2$, $(2 a_j - 1)^2 = (2 A_{jk} - 1)(2 A_{jl} - 1)/(2 A_{kl} - 1)$, so
  that $a_j = 1/2 + \sqrt{(2 A_{jk} - 1)(2 A_{jl} - 1)/(2 A_{kl} - 1)}/2$ when $a_j \ge 1/2$.
* `verdictLaw_reverse`: for judges each right with probability $a_j \in [0, 1]$ on both classes,
  independently given the truth, and every $\rho$, exchanging yes and no in the law of the truth and
  replacing every accuracy $a_j$ by $1 - a_j$ leaves the law of the verdicts unchanged.
* `two_judges_verdictLaw_eq`: for two judges each right with probability $a_j \in [0, 1]$ on both
  classes, independently given the truth, and a truth that is yes with probability $1/2$, two pairs
  of accuracies with the same $(2 a_0 - 1)(2 a_1 - 1)$ give the same law of the verdicts.
* `majority_of_three`: for three judges with independent verdicts, judge $j$ right with
  probability $a_j \in [0, 1]$, and either truth, the majority is right with probability
  $a_0 a_1 a_2 + a_0 a_1 (1 - a_2) + a_0 (1 - a_1) a_2 + (1 - a_0) a_1 a_2$.

**Reading.** In this model, for three distinct judges $j, k, l$ with $a_k \ne 1/2$ and
$a_l \ne 1/2$, the three agreement probabilities give $(2 a_j - 1)^2$, whatever the share of yes
items, and $a_j$ itself when it is known to be at least $1/2$. For instance, if all three accuracies
are at least $1/2$, the agreements $A_{01} = 7/10$, $A_{02} = 3/5$ and $A_{12} = 9/16$ force the
accuracies $9/10$, $3/4$ and $5/8$ (test). Given either truth, the majority of these three judges is
then right with probability $69/80$, less than the accuracy $9/10$ of the first judge (test). The
law of the verdicts is the same after exchanging yes and no in the truth and replacing every
accuracy $a_j$ by $1 - a_j$, so the agreements are the same for judges better than chance and for
the reversed judges, worse than chance; and for two judges, at an even share of yes items, the pairs
of accuracies $(9/10, 3/4)$ and $(1, 7/10)$ give the same law.

## References

* A. P. Dawid and A. M. Skene, *Maximum Likelihood Estimation of Observer Error-Rates Using the EM
  Algorithm*, Journal of the Royal Statistical Society, Series C (Applied Statistics) 28 (1979).
* T. W. Anderson and H. Rubin, *Statistical Inference in Factor Analysis*, Proceedings of the Third
  Berkeley Symposium on Mathematical Statistics and Probability, Volume 5 (1956).
* T. Bonald and R. Combes, *A Minimax Optimal Algorithm for Crowdsourcing*, NeurIPS 2017.
* D. Fu, M. Chen, F. Sala, S. Hooper, K. Fatahalian and C. Ré, *Fast and Three-rious: Speeding Up
  Weak Supervision with Triplet Methods*, ICML 2020.
-/

@[expose] public section

namespace MathlibExt.Probability.Statistics.Measurement.JudgeAccuracy

open MeasureTheory Finset

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- **Law of the verdicts of judges who are each right with the same probability on yes items and on
no items, independently given the truth.** Let $J$ be a finite set of judges, $\rho$ a probability
law on $\{\text{yes}, \text{no}\}$, the law of the truth of an item, and $a_j \in [0, 1]$ the
accuracy of judge $j$. The truth $z$ is drawn from $\rho$; given $z$, the verdicts are independent,
and judge $j$ says yes with probability $a_j$ if $z$ is yes and $1 - a_j$ if $z$ is no, so that
judge $j$ is right with probability $a_j$ on yes items and on no items. The verdict law is the law
of the vector of verdicts, with yes as true.

Source: the model of A. P. Dawid and A. M. Skene, *Maximum Likelihood Estimation of Observer
Error-Rates Using the EM Algorithm*, Journal of the Royal Statistical Society, Series C (Applied
Statistics) 28 (1979), with one accuracy per judge for both classes; written here as a latent-class
law with the truth as the latent class. -/
noncomputable def verdictLaw (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) : PMF (J → Bool) :=
  ρ.bind fun z => localIndepPMF (fun j => if z then a j else 1 - a j)
    (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])
    (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])

omit [Fintype J] [DecidableEq J] in
-- The probability that judge `j` says yes when the truth is `z`.
private theorem yes_mem_Icc (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (z : Bool)
    (j : J) : 0 ≤ (if z then a j else 1 - a j) ∧ (if z then a j else 1 - a j) ≤ 1 := by
  cases z <;> simp <;> constructor <;> linarith [ha0 j, ha1 j]

-- The verdict law is the latent-class law with the truth as the latent class.
private theorem verdictLaw_eq_bind (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) :
    verdictLaw ρ a ha0 ha1 = ρ.bind fun z =>
      localIndepPMF (fun j => if z then a j else 1 - a j)
        (fun j => (yes_mem_Icc a ha0 ha1 z j).1) (fun j => (yes_mem_Icc a ha0 ha1 z j).2) :=
  rfl

-- The real mass of a verdict vector: a mixture over the truth of products over the judges.
private theorem verdictLaw_toReal_apply (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) (x : J → Bool) :
    (verdictLaw ρ a ha0 ha1 x).toReal = ∑ z : Bool, (ρ z).toReal *
      ∏ j, (if x j then (if z then a j else 1 - a j) else 1 - (if z then a j else 1 - a j)) := by
  rw [verdictLaw_eq_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine sum_congr rfl fun z _ => ?_
  rw [ENNReal.toReal_mul, localIndepPMF_toReal_apply]

/-- **For judges who are each right with the same probability on yes items and on no items,
independently given the truth, two distinct judges $j$ and $k$ agree with a probability $A$ such
that $2A - 1 = (2a_j - 1)(2a_k - 1)$, whatever the law of the truth.** Let $J$ be a finite set of
judges, $\rho$ a probability law on $\{\text{yes}, \text{no}\}$, the law of the truth of an item,
and $a_j \in [0, 1]$ for each judge $j$. To generate the verdicts, draw the truth $z$ from $\rho$;
given $z$, the verdicts are independent and judge $j$ says yes with probability $a_j$ if $z$ is yes
and $1 - a_j$ if $z$ is no. Then, for judges $j \ne k$, the probability $A_{jk}$ that their verdicts
agree satisfies

$$2 A_{jk} - 1 = (2 a_j - 1)(2 a_k - 1).$$

Source: in substance, the agreement identity for two conditionally independent sources with values
$\pm 1$ and the same error probability on both classes is in D. Fu, M. Chen, F. Sala, S. Hooper, K.
Fatahalian and C. Ré, *Fast and Three-rious: Speeding Up Weak Supervision with Triplet Methods*,
ICML 2020. Derived here: the statement for judges in this form. -/
theorem agreement_eq (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1)
    {j k : J} (hjk : j ≠ k) :
    2 * (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x j = x k} - 1 =
      (2 * a j - 1) * (2 * a k - 1) := by
  have hm := latentMixture_coordinate_moments ρ (fun z k => if z then a k else 1 - a k)
    (fun z k => (yes_mem_Icc a ha0 ha1 z k).1) (fun z k => (yes_mem_Icc a ha0 ha1 z k).2)
  rw [← verdictLaw_eq_bind ρ a ha0 ha1] at hm
  obtain ⟨h1, h2, -⟩ := hm
  set μ := (verdictLaw ρ a ha0 ha1).toMeasure with hμ
  have hsum : (ρ true).toReal + (ρ false).toReal = 1 := by
    have := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one ρ
    rwa [Fintype.sum_bool] at this
  -- The agreement indicator in terms of the two yes indicators.
  have hpt : ∀ x : J → Bool, (if x j = x k then (1 : ℝ) else 0) =
      1 - (if x j then (1 : ℝ) else 0) - (if x k then (1 : ℝ) else 0) +
        2 * ((if x j then (1 : ℝ) else 0) * (if x k then (1 : ℝ) else 0)) := fun x => by
    cases x j <;> cases x k <;> norm_num
  have hreal : μ.real {x | x j = x k} = ∫ x, (if x j = x k then (1 : ℝ) else 0) ∂μ := by
    rw [← integral_indicator_one MeasurableSet.of_discrete]
    congr 1
    funext x
    simp [Set.indicator_apply]
  rw [hreal, integral_congr_ae (ae_of_all _ hpt), integral_add, integral_sub, integral_sub,
    integral_const, integral_const_mul, h1 j, h1 k, h2 j k hjk]
  · simp only [MathlibExt.Probability.FiniteProbability.expectation, Fintype.sum_bool,
      ↓reduceIte, Bool.false_eq_true, probReal_univ, smul_eq_mul, mul_one]
    rw [show (ρ false).toReal = 1 - (ρ true).toReal by linarith]
    ring
  all_goals exact Integrable.of_finite

/-- **For three distinct judges who are each right with the same probability on yes items and on no
items, independently given the truth, and with $a_k \ne 1/2$ and $a_l \ne 1/2$, the agreements give
$(2a_j - 1)^2 = (2A_{jk} - 1)(2A_{jl} - 1)/(2A_{kl} - 1)$, and, when $a_j \ge 1/2$, the accuracy
$a_j = 1/2 + \sqrt{(2A_{jk} - 1)(2A_{jl} - 1)/(2A_{kl} - 1)}/2$.** Let $J$ be a finite set of
judges, $\rho$ a probability law on $\{\text{yes}, \text{no}\}$, the law of the truth of an item,
and $a_j \in [0, 1]$ for each judge $j$. To generate the verdicts, draw the truth $z$ from $\rho$;
given $z$, the verdicts are independent and judge $j$ says yes with probability $a_j$ if $z$ is yes
and $1 - a_j$ if $z$ is no. Let $A_{jk}$ be the probability that judges $j$ and $k$ agree, and let
$j$, $k$, $l$ be distinct judges with $a_k \ne 1/2$ and $a_l \ne 1/2$. Then

1. $(2 a_j - 1)^2 = (2 A_{jk} - 1)(2 A_{jl} - 1)/(2 A_{kl} - 1)$;
2. if $a_j \ge 1/2$, then $a_j = 1/2 + \sqrt{(2 A_{jk} - 1)(2 A_{jl} - 1)/(2 A_{kl} - 1)}/2$.

Source: in substance, the recovery of $|2 a_j - 1|$ for three conditionally independent sources with
the same error probability on both classes from their pairwise agreements, the signs being needed
for the accuracies, is in D. Fu, M. Chen, F. Sala, S. Hooper, K. Fatahalian and C. Ré, *Fast and
Three-rious: Speeding Up Weak Supervision with Triplet Methods*, ICML 2020; related: the
identification of a one-factor model from its covariances, in T. W. Anderson and H. Rubin,
*Statistical Inference in Factor Analysis*, Proceedings of the Third Berkeley Symposium on
Mathematical Statistics and Probability, Volume 5 (1956), applied here to the matrix $2A - 1$
through the lemma on the one-factor covariance that credits it. Derived here: the statement for
judges. -/
theorem accuracy_from_agreements (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) {j k l : J} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (hk : a k ≠ 1 / 2) (hl : a l ≠ 1 / 2) :
    let A := fun m n => (verdictLaw ρ a ha0 ha1).toMeasure.real {x | x m = x n}
    (2 * a j - 1) ^ 2 = (2 * A j k - 1) * (2 * A j l - 1) / (2 * A k l - 1) ∧
      (1 / 2 ≤ a j →
        a j = 1 / 2 + √((2 * A j k - 1) * (2 * A j l - 1) / (2 * A k l - 1)) / 2) := by
  intro A
  -- The agreement matrix `2A - 1` is a one-factor covariance with loadings `2a - 1`.
  have hA : ∀ x y, x ≠ y → 2 * A x y - 1 =
      oneFactorCovariance (fun m => 2 * a m - 1) (fun m => 1 - (2 * a m - 1) ^ 2) x y :=
    fun x y h => by
      rw [oneFactorCovariance_offDiag _ _ h]
      exact agreement_eq ρ a ha0 ha1 h
  have hsq : (2 * a j - 1) ^ 2 = (2 * A j k - 1) * (2 * A j l - 1) / (2 * A k l - 1) := by
    rw [hA j k hjk, hA j l hjl, hA k l hkl,
      ← sq_loading_of_oneFactorCovariance _ _ j k l hjk hjl hkl
        (fun h => hk (by linarith)) (fun h => hl (by linarith))]
    ring
  refine ⟨hsq, fun hi => ?_⟩
  rw [← hsq, Real.sqrt_sq (by linarith)]
  ring

/-- **Exchanging yes and no in the law of the truth and replacing every accuracy $a_j$ by $1 - a_j$
leaves the law of the verdicts of judges, each right with the same probability on yes items and on
no items and independent given the truth, unchanged.** Let $J$ be a finite set of judges, $\rho$ a
probability law on $\{\text{yes}, \text{no}\}$, the law of the truth of an item, and
$a_j \in [0, 1]$ for each judge $j$. To generate the verdicts, draw the truth $z$ from $\rho$; given
$z$, the verdicts are independent and judge $j$ says yes with probability $a_j$ if $z$ is yes and
$1 - a_j$ if $z$ is no. Let $\rho'$ be the law of the truth with yes and no exchanged. Then the law
of the verdicts for $\rho'$ and the accuracies $1 - a_j$ equals the law of the verdicts for $\rho$
and the accuracies $a_j$.

Source: derived here. -/
theorem verdictLaw_reverse (ρ : PMF Bool) (a : J → ℝ) (ha0 : ∀ j, 0 ≤ a j)
    (ha1 : ∀ j, a j ≤ 1) :
    verdictLaw (ρ.map not) (fun j => 1 - a j) (fun j => by linarith [ha1 j])
      (fun j => by linarith [ha0 j]) = verdictLaw ρ a ha0 ha1 := by
  simp only [verdictLaw, PMF.bind_map]
  congr 1
  funext z
  simp only [Function.comp_apply]
  congr 1
  funext j
  cases z <;> simp

/-- **For two judges who are each right with the same probability on yes items and on no items,
independently given the truth, and a truth that is yes with probability $1/2$, the law of the
verdicts depends on the accuracies only through $(2a_0 - 1)(2a_1 - 1)$.** Let $\rho$ be a
probability law on $\{\text{yes}, \text{no}\}$ with $\rho(\text{yes}) = \rho(\text{no})$, and
$a, a' \in [0, 1]^2$ two pairs of accuracies. To generate the verdicts, draw the truth $z$ from
$\rho$; given $z$, the two verdicts are independent and judge $j$ says yes with probability $a_j$ if
$z$ is yes and $1 - a_j$ if $z$ is no. If $(2a_0 - 1)(2a_1 - 1) = (2a'_0 - 1)(2a'_1 - 1)$, then the
laws of the verdicts for $a$ and for $a'$ are equal.

Source: in substance, that two judges alone do not determine their accuracies is in T. Bonald and R.
Combes, *A Minimax Optimal Algorithm for Crowdsourcing*, NeurIPS 2017. Derived here: this statement.
-/
theorem two_judges_verdictLaw_eq (ρ : PMF Bool) (hρ : ρ true = ρ false) (a a' : Fin 2 → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (ha0' : ∀ j, 0 ≤ a' j) (ha1' : ∀ j, a' j ≤ 1)
    (h : (2 * a 0 - 1) * (2 * a 1 - 1) = (2 * a' 0 - 1) * (2 * a' 1 - 1)) :
    verdictLaw ρ a ha0 ha1 = verdictLaw ρ a' ha0' ha1' := by
  have hsum : (ρ true).toReal + (ρ false).toReal = 1 := by
    have := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one ρ
    rwa [Fintype.sum_bool] at this
  have ht : (ρ true).toReal = 1 / 2 := by
    rw [hρ] at hsum ⊢
    linarith
  have hf : (ρ false).toReal = 1 / 2 := by
    rw [← hρ]
    exact ht
  ext x
  rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
    verdictLaw_toReal_apply, verdictLaw_toReal_apply]
  simp only [Fintype.sum_bool, Fin.prod_univ_two, ↓reduceIte, Bool.false_eq_true, ht, hf]
  cases x 0 <;> cases x 1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    first | linear_combination (1 / 4 : ℝ) * h | linear_combination (-1 / 4 : ℝ) * h

-- A sum over the verdict vectors of three judges is a sum over three verdicts.
private theorem sum_fin_three_bool (f : (Fin 3 → Bool) → ℝ) :
    ∑ x, f x = ∑ b0 : Bool, ∑ b1 : Bool, ∑ b2 : Bool, f ![b0, b1, b2] := by
  let e : Bool × Bool × Bool ≃ (Fin 3 → Bool) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun t => rfl
      right_inv := fun x => by
        funext m
        fin_cases m <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b0 _ => ?_
  rw [Fintype.sum_prod_type]
  rfl

/-- **Given either truth, the majority of three judges whose verdicts are independent, judge $j$
right with probability $a_j \in [0, 1]$, is right with probability
$a_0 a_1 a_2 + a_0 a_1 (1 - a_2) + a_0 (1 - a_1) a_2 + (1 - a_0) a_1 a_2$.** Let
$a_0, a_1, a_2 \in [0, 1]$ and $z \in \{\text{yes}, \text{no}\}$ a truth. Let the three verdicts be
independent, judge $j$ saying yes with probability $a_j$ if $z$ is yes and $1 - a_j$ if $z$ is no.
Then at least two of the three verdicts equal $z$ with probability

$$a_0 a_1 a_2 + a_0 a_1 (1 - a_2) + a_0 (1 - a_1) a_2 + (1 - a_0) a_1 a_2.$$

Source: derived here. -/
theorem majority_of_three (a : Fin 3 → ℝ) (ha0 : ∀ j, 0 ≤ a j) (ha1 : ∀ j, a j ≤ 1) (z : Bool) :
    (localIndepPMF (fun j => if z then a j else 1 - a j)
      (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])
      (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])).toMeasure.real
        {x | 2 ≤ #{j | x j = z}} =
      a 0 * a 1 * a 2 + a 0 * a 1 * (1 - a 2) + a 0 * (1 - a 1) * a 2 + (1 - a 0) * a 1 * a 2 := by
  rw [measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum fun x _ => by
      by_cases hx : x ∈ {x : Fin 3 → Bool | 2 ≤ #{j | x j = z}}
      · rw [Set.indicator_of_mem hx]
        exact PMF.apply_ne_top _ _
      · rw [Set.indicator_of_notMem hx]
        exact ENNReal.zero_ne_top]
  have hval : ∀ x : Fin 3 → Bool,
      ({x : Fin 3 → Bool | 2 ≤ #{j | x j = z}}.indicator
        (localIndepPMF (fun j => if z then a j else 1 - a j)
          (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])
          (fun j => by split_ifs <;> linarith [ha0 j, ha1 j])) x).toReal =
        if 2 ≤ #{j | x j = z} then
          ∏ j, (if x j then (if z then a j else 1 - a j) else 1 - (if z then a j else 1 - a j))
        else 0 := fun x => by
    by_cases hx : 2 ≤ #{j | x j = z}
    · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → Bool | 2 ≤ #{j | x j = z}} from hx)]
      simp only [hx, ↓reduceIte]
      exact localIndepPMF_toReal_apply _ _ _ x
    · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → Bool | 2 ≤ #{j | x j = z}} from hx)]
      simp only [hx, ↓reduceIte, ENNReal.toReal_zero]
  have hc : ∀ b0 b1 b2 z : Bool, #{j | ![b0, b1, b2] j = z} =
      (if b0 = z then 1 else 0) + (if b1 = z then 1 else 0) + (if b2 = z then 1 else 0) := by
    decide
  simp_rw [hval]
  rw [sum_fin_three_bool]
  simp only [hc, Fin.prod_univ_three, Fintype.sum_bool]
  cases z
  · norm_num
    ring
  · norm_num

end MathlibExt.Probability.Statistics.Measurement.JudgeAccuracy
