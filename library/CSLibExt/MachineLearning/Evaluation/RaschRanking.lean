/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Measurement.AbilityMLE

/-!
# On a common item set, Rasch abilities rank models as their accuracies do

Benchmarks of language models are sometimes scored with item response theory. In the Rasch model a
model of ability $\theta$ answers an item of difficulty $b$ correctly with probability
$\sigma(\theta - b)$, independently across items, where $\sigma(z) = 1/(1 + e^{-z})$. For fixed
difficulties, a maximum-likelihood ability, when it exists, solves
$\sum_i \sigma(\theta - b_i) = R$, the number of right answers. So on a common nonempty item set the
abilities of two models are ordered as their numbers of right answers, and the Rasch ranking is the
ranking by accuracy. On different item sets the lower accuracy can have the higher ability.

* `lt_iff_card_lt`: for fixed item difficulties the maximum-likelihood abilities of two response
  patterns are ordered as their numbers of right answers.
* `reversal`: an example with $3$ right answers out of $4$ easy items and $2$ out of $4$ hard items,
  where the lower accuracy has the higher ability.

The model, its sufficient statistic and the existence and uniqueness of the maximum-likelihood
ability are in `ItemResponse` and `AbilityMLE`, the Rasch model being the case of discriminations
$1$ of the two-parameter logistic model there.

## References

* G. Rasch, *Probabilistic Models for Some Intelligence and Attainment Tests*, Danish Institute for
  Educational Research, 1960.
* F. M. Polo et al., *tinyBenchmarks: evaluating LLMs with fewer examples*, ICML, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.Evaluation.RaschRanking

open Finset MathlibExt.Probability.Statistics.Measurement

variable {ι : Type*} [Fintype ι] [DecidableEq ι]


-- a maximizer of the Rasch log-likelihood solves `∑ σ(t - b i) = number of right answers`
private theorem sum_sigmoid_eq [Nonempty ι] (b : ι → ℝ) {Y : ι → Bool} {t : ℝ}
    (ht : IsMaxOn (twoPLAbilityLogLikelihood (fun _ => 1) b Y) Set.univ t) :
    ∑ i, Real.sigmoid (t - b i) = #{i | Y i = true} := by
  have h := ((twoPLAbility_mle (fun _ => 1) b Y (fun _ => one_pos)).2.2.1 t).1 ht
  rw [twoPLAbilityScore, twoPL_score_eq_sum] at h
  simp only [one_mul, sum_sub_distrib] at h
  rw [← sub_eq_zero.1 h]
  simp [sum_boole]

omit [DecidableEq ι] in
-- the sum of the probabilities of right answers is strictly increasing in the ability
private theorem strictMono_sum_sigmoid [Nonempty ι] (b : ι → ℝ) :
    StrictMono fun t => ∑ i, Real.sigmoid (t - b i) := fun t t' h =>
  sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    Real.sigmoid_strictMono (by linarith)

/-- **In the Rasch model, for a nonempty finite set of items with fixed difficulties, the
maximum-likelihood abilities of two response patterns are ordered as their numbers of right
answers.** For a nonempty finite set of items with difficulties $b_i$, the Rasch model
(discriminations $1$) and two response patterns $Y$ and $Y'$, if $t$ maximizes the log-likelihood of
the ability for $Y$ and $t'$ for $Y'$, then $t < t'$ if and only if $Y$ has fewer right answers than
$Y'$. A maximum-likelihood ability is assumed to exist; by the existence theorem of the ability, it
does exactly when the pattern has a right and a wrong answer.

Source: derived here, from the score equation of the ability; the model is that of G. Rasch,
*Probabilistic Models for Some Intelligence and Attainment Tests*, Danish Institute for Educational
Research, 1960, in substance. -/
theorem lt_iff_card_lt [Nonempty ι] (b : ι → ℝ) {Y Y' : ι → Bool} {t t' : ℝ}
    (ht : IsMaxOn (twoPLAbilityLogLikelihood (fun _ => 1) b Y) Set.univ t)
    (ht' : IsMaxOn (twoPLAbilityLogLikelihood (fun _ => 1) b Y') Set.univ t') :
    t < t' ↔ #{i | Y i = true} < #{i | Y' i = true} := by
  rw [← (strictMono_sum_sigmoid b).lt_iff_lt]
  simp only [sum_sigmoid_eq b ht, sum_sigmoid_eq b ht', Nat.cast_lt]

/-- **On different item sets the lower accuracy can have the higher ability: an example.** In the
Rasch model with $4$ items, $3$ right answers to items of difficulty $-1$ give the
maximum-likelihood ability $\log 3 - 1 \approx 0.10$, and $2$ right answers to items of difficulty
$2$ give the ability $2$: an accuracy of $3/4$ against $1/2$, an ability of $0.10$ against $2$.

Source: derived here. -/
theorem reversal :
    IsMaxOn (twoPLAbilityLogLikelihood (fun _ : Fin 4 => 1) (fun _ => -1)
      ![true, true, true, false]) Set.univ (Real.log 3 - 1) ∧
    IsMaxOn (twoPLAbilityLogLikelihood (fun _ : Fin 4 => 1) (fun _ => 2)
      ![true, true, false, false]) Set.univ 2 := by
  have hs3 : Real.sigmoid (Real.log 3) = 3 / 4 := by
    rw [Real.sigmoid, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  constructor
  · rw [((twoPLAbility_mle (fun _ : Fin 4 => 1) (fun _ => -1) _ (fun _ => one_pos)).2.2.1 _),
      twoPLAbilityScore, twoPL_score_eq_sum]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, one_mul, sub_neg_eq_add, sub_add_cancel, hs3]
    norm_num
  · rw [((twoPLAbility_mle (fun _ : Fin 4 => 1) (fun _ => 2) _ (fun _ => one_pos)).2.2.1 _),
      twoPLAbilityScore, twoPL_score_eq_sum]
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, one_mul, sub_self, Real.sigmoid_zero]
    norm_num

end Cslib.MachineLearning.Evaluation.RaschRanking
