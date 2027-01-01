/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The geometric mean over cyclic orders removes the position prior of a judge

A judge, for instance a language model, picks one of $K \ge 1$ options shown in some order. In the
order $\sigma$, which puts option $\sigma(j)$ at position $j$, it picks option $o$ with probability
$q_{\sigma^{-1}(o)} p_o / Z_\sigma$, where $q > 0$ is a prior on the positions, $p > 0$ a law on the
options, the preference, and $Z_\sigma$ the sum that makes these probabilities add up to $1$. Then,
for every prior $q > 0$ on the positions, the normalized geometric mean of its choice probabilities
over the $K$ cyclic orders is the preference $p$. The arithmetic mean of the choice probabilities
over the cyclic orders can instead reverse two options (test).

* `choiceProb`: the probability that the judge picks option $o$ in the cyclic order $m$, which puts
  option $j + m$ at position $j$.
* `softmax_mean_log_choiceProb`: for every prior $q > 0$ on the positions, the normalized geometric
  mean of its choice probabilities over the $K$ cyclic orders is the preference $p$.

**Reading.** With three options, the position prior $(9/10, 1/100, 9/100)$ and the preference
$(1/100, 7/10, 29/100)$, the arithmetic mean over the three cyclic orders gives the option of
preference $7/10$ less than $0.452$ and the option of preference $29/100$ more than $0.476$ (test),
while the normalized geometric mean gives back $(1/100, 7/10, 29/100)$.

## References

* C. Zheng et al., *Large Language Models Are Not Robust Multiple Choice Selectors*, ICLR, 2024.
-/

@[expose] public section

namespace Cslib.MachineLearning.LanguageModels.PositionPrior

open Real Finset

variable {K : ℕ} [NeZero K]

/-- **The probability that a judge with a position prior $q$ and a law $p$ on the options picks
option $o$ in the cyclic order $m$.** For $K \ge 1$ options and positions numbered $0, \dots, K - 1$
modulo $K$, the cyclic order $m$ puts option $j + m$ at position $j$, so that option $o$ is at
position $o - m$. The judge picks option $o$ with probability $q_{o - m} p_o / Z_m$, where
$Z_m = \sum_{o'} q_{o' - m} p_{o'}$. For $Z_m = 0$, Lean's division gives $0$.

Source: introduced here, as notation, for the model of a judge with a prior on positions of C. Zheng
et al., *Large Language Models Are Not Robust Multiple Choice Selectors*, ICLR, 2024, in substance.
-/
noncomputable def choiceProb (q p : Fin K → ℝ) (m o : Fin K) : ℝ :=
  q (o - m) * p o / ∑ o', q (o' - m) * p o'

/-- **For every prior $q > 0$ on the positions, the normalized geometric mean of its choice
probabilities over the $K$ cyclic orders is the preference $p$.** Let $K \ge 1$, let $q_j > 0$ for
every position $j$ and let $p_o > 0$ for every option $o$ with $\sum_o p_o = 1$. Then the softmax of
the mean over the $K$ cyclic orders of the logarithms of the probabilities of choosing each option,
which is the normalized geometric mean of these probabilities, is $p$.

Source: in substance, C. Zheng et al., *Large Language Models Are Not Robust Multiple Choice
Selectors*, ICLR, 2024, who estimate the prior on the positions by the normalized exponential of the
mean, over the cyclic orders, of the log-probabilities of the positions; here the roles of positions
and options are exchanged. Derived here: this statement. -/
theorem softmax_mean_log_choiceProb {q p : Fin K → ℝ} (hq : ∀ j, 0 < q j) (hp : ∀ o, 0 < p o)
    (hsum : ∑ o, p o = 1) :
    softmax (fun o => (∑ m, log (choiceProb q p m o)) / K) = p := by
  have hK : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hZ : ∀ m : Fin K, 0 < ∑ o', q (o' - m) * p o' := fun m =>
    sum_pos (fun o' _ => mul_pos (hq _) (hp _)) ⟨0, mem_univ _⟩
  -- the constant part of the summed logarithms, the same for every option
  set C := ∑ j, log (q j) - ∑ m : Fin K, log (∑ o', q (o' - m) * p o')
  have hlog : ∀ o, (∑ m, log (choiceProb q p m o)) / K = C / K + log (p o) := by
    intro o
    have h1 : ∀ m, log (choiceProb q p m o) =
        log (q (o - m)) + log (p o) - log (∑ o', q (o' - m) * p o') := by
      intro m
      rw [choiceProb, log_div (mul_pos (hq _) (hp _)).ne' (hZ m).ne',
        log_mul (hq _).ne' (hp _).ne']
    have h2 : ∑ m : Fin K, log (q (o - m)) = ∑ j, log (q j) :=
      Fintype.sum_equiv (Equiv.subLeft o) _ _ fun m => rfl
    simp only [h1, sum_sub_distrib, sum_add_distrib, h2, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
    ring
  funext o
  rw [show (fun o => (∑ m, log (choiceProb q p m o)) / K) = fun o => log (p o) + C / K from
    funext fun o => by rw [hlog]; ring, softmax_add_const]
  simp only [softmax, exp_log (hp _), hsum, div_one]

end Cslib.MachineLearning.LanguageModels.PositionPrior
