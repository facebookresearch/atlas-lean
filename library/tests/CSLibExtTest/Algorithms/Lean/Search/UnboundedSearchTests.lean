/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Search.UnboundedSearch
import Mathlib.Tactic.NormNum

/-! Examples for unbounded search.

* For $n = 10^6$, doubling then bisection takes $39$ questions and doubling the doubling $28$.
* For $n = 1$, both strategies take $1$ question.
* For $n = 5$, the answers of doubling then bisection are no, no, yes, yes, no, and those of
  doubling the doubling are no, yes, no, yes, no.
* For doubling then bisection, $\sum_{1 \le n \le N} 2^{-(2\lfloor \log_2 n \rfloor + 1)} \le 1$
  for every $N$.

The examples have no hypothesis. -/

namespace CSLibExtTest.Algorithms.Lean.Search.UnboundedSearch

open Cslib.Algorithms.Lean.Search.UnboundedSearch

/-- For $n = 10^6$, doubling then bisection takes $39$ questions and doubling the doubling $28$. -/
example : FindsWith doublingSearch (10 ^ 6) 39 ∧ FindsWith doublingSearch2 (10 ^ 6) 28 := by
  have h19 : Nat.log 2 (10 ^ 6) = 19 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h4 : Nat.log 2 20 = 4 := Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)
  have h1 := findsWith_doublingSearch (n := 10 ^ 6) (by norm_num)
  have h2 := findsWith_doublingSearch2 (n := 10 ^ 6) (by norm_num)
  rw [h19] at h1 h2
  rw [h4] at h2
  exact ⟨h1, h2⟩

/-- For $n = 1$, both strategies take $1$ question. -/
example : FindsWith doublingSearch 1 1 ∧ FindsWith doublingSearch2 1 1 := by
  have h1 := findsWith_doublingSearch (n := 1) le_rfl
  have h2 := findsWith_doublingSearch2 (n := 1) le_rfl
  simp only [Nat.log_one_right, Nat.zero_add, Nat.log_one_right, mul_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- For $n = 5$, the answers of doubling then bisection are no, no, yes, yes, no, and those of
doubling the doubling are no, yes, no, yes, no. -/
example : history doublingSearch 5 5 = [false, false, true, true, false] ∧
    history doublingSearch2 5 5 = [false, true, false, true, false] := by
  decide

/-- For doubling then bisection, $\sum_{1 \le n \le N} 2^{-(2\lfloor \log_2 n \rfloor + 1)} \le 1$
for every $N$. -/
example (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 / 2 : ℝ) ^ (2 * Nat.log 2 n + 1) ≤ 1 :=
  (sum_le_one_and_not_le_log doublingSearch _ fun _ hn => findsWith_doublingSearch hn).1 N

end CSLibExtTest.Algorithms.Lean.Search.UnboundedSearch
