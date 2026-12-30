/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.DDGTree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.OfDigits

/-!
# Sampling a coin of arbitrary bias by digit comparison

The input bits are independent and fair. The target digits, indexed from zero, are fixed
before the run. The same comparison rule applies even when the target is itself fair.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace Cslib.Algorithms.Lean.Sampling.DDGTree

/-- **Digit-comparison tree.** On a finite input, return the target digit `d i` at the first
index `i` where the input bit differs from it. If all bits match, continue reading, including
when the input is empty.

Source: [L. Devroye, *Non-Uniform Random Variate Generation*
(ch. XV, §1.2, pp. 769–770 and §2.1, p. 771)][devroye1986nonuniform]. -/
def digitComparison (d : ℕ → Bool) : DDGTree Bool where
  eval w := w.zipIdx.findSome? fun (b, i) =>
    let digit := d i
    if b == digit then none else some digit
  absorbing := by
    intro w u a h
    rw [List.zipIdx_append, List.findSome?_append, h]
    rfl

local notation "fairBias" =>
  (Subtype.mk (1 / 2) (And.intro (le_of_lt (half_pos zero_lt_one))
    (le_of_lt (half_lt_self zero_lt_one))) : unitInterval)

/-- **Bias of the digit-comparison coin.** Let `d` be any binary expansion of `ρ ∈ [0, 1]`,
with `true` representing one and `d i` having weight `1 / 2 ^ (i + 1)`. This includes both
expansions at interior dyadic rationals and the all-ones expansion at `ρ = 1`. On independent
fair bits the probability of stopping with `true` is `ρ`, without conditioning on stopping.

Source: [L. Devroye, *Non-Uniform Random Variate Generation*
(ch. XV, §1.2, p. 769)][devroye1986nonuniform]. The source discusses
`ρ = 1 / 2` separately; here the comparison rule is used also in that case. -/
theorem_wanted outputMass_digitComparison (ρ : unitInterval) (d : ℕ → Bool)
    (hd : (ρ : ℝ) = Real.ofDigits (finTwoEquiv.symm ∘ d)) :
    (digitComparison d).outputMass fairBias true = unitInterval.toNNReal ρ

/-- **Running probability and mean number of flips.** For every target digit sequence `d`,
the probability that the comparison is still running after `n` independent fair flips is
`(1 / 2) ^ n`, including at `n = 0`. The expected number of flips is exactly two.

Source: [L. Devroye, *Non-Uniform Random Variate Generation*
(ch. XV, §1.2, pp. 769–770)][devroye1986nonuniform]. The source gives
the exit probabilities and mean for the comparison algorithm; here the law is stated as a tail
and no one-flip shortcut is taken at bias `1 / 2`. -/
theorem_wanted digitComparison_tail_and_mean (d : ℕ → Bool) :
    (∀ n : ℕ, (digitComparison d).prefixMass fairBias n none = (2 : ℝ≥0∞)⁻¹ ^ n) ∧
      (digitComparison d).expectedCost fairBias (fun _ => 1) = 2

/-- **Expected digit cost.** On independent fair bits, charge the nonnegative cost `w n` of
computing `d n` only when reading flip `n + 1`. The expected total is the sum of `w n / 2 ^ n`
over all `n ≥ 0`, possibly infinite. It is finite if a real polynomial bounds `w` from above
at every natural number.

Source: [L. Devroye, *Non-Uniform Random Variate Generation*
(ch. XV, §1.2, pp. 769–770)][devroye1986nonuniform], for the comparison algorithm and its flip
count; the weighted cost and its polynomial bound are derived here. -/
theorem_wanted expectedCost_digitComparison (d : ℕ → Bool) (w : ℕ → ℝ≥0) :
    (digitComparison d).expectedCost fairBias w = (∑' n, (w n : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ n) ∧
      ((∃ p : Polynomial ℝ, ∀ n : ℕ, (w n : ℝ) ≤ p.eval (n : ℝ)) →
        (digitComparison d).expectedCost fairBias w < ∞)

end Cslib.Algorithms.Lean.Sampling.DDGTree
