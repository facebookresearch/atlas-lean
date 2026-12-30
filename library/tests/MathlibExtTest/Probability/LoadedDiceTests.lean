/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.LoadedDice
import Mathlib.Tactic.NormNum

/-!
# Tests for loaded dice

* Two fair dice with $6$ faces give the sum $7$ with probability $1/6$ and the sum $2$ with
  probability $1/36$.
* No loading of two dice with $6$ faces makes the $11$ sums equally likely.
* A die that shows only $1$ or $2$, each with probability $1/2$, thrown with a fair die gives the
  residue $0$ modulo $6$ with probability $1/6$.

The second example assumes nonnegative weights; the others have no hypothesis.
-/

namespace MathlibExtTest.Probability.LoadedDice

open Finset MathlibExt.Probability.LoadedDice

/-- Two fair dice with $6$ faces give the sum $7$ with probability $1/6$ and the sum $2$ with
probability $1/36$. -/
example : sumProb (fun _ : Fin 6 => (1 / 6 : ℝ)) (fun _ => 1 / 6) 7 = 1 / 6 ∧
    sumProb (fun _ : Fin 6 => (1 / 6 : ℝ)) (fun _ => 1 / 6) 2 = 1 / 36 := by
  constructor <;> norm_num [sumProb, Fin.sum_univ_succ]

/-- No loading of two dice with $6$ faces makes the $11$ sums equally likely. -/
example {p q : Fin 6 → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) :
    ¬ ∀ s ∈ Icc 2 12, sumProb p q s = 1 / 11 := by
  have := not_forall_sumProb_eq (by norm_num : 2 ≤ 6) hp hq
  norm_num at this ⊢
  exact this

/-- A die that shows only $1$ or $2$, each with probability $1/2$, thrown with a fair die gives the
residue $0$ modulo $6$ with probability $1/6$. -/
example : sumModProb (![1 / 2, 1 / 2, 0, 0, 0, 0] : Fin 6 → ℝ) (fun _ => 1 / 6) 0 = 1 / 6 := by
  have := sumModProb_eq_of_fair (p := (![1 / 2, 1 / 2, 0, 0, 0, 0] : Fin 6 → ℝ))
    (q := fun _ => 1 / 6) (by norm_num [Fin.sum_univ_succ]) (fun _ => by norm_num)
    (r := 0) (by norm_num)
  norm_num at this ⊢
  exact this

end MathlibExtTest.Probability.LoadedDice
