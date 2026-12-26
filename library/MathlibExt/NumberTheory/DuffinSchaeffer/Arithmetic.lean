/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Arithmetic identities shared by the proof of the Duffin–Schaeffer conjecture

Elementary identities used by several parts of the proof of Koukoulopoulos–Maynard Theorem 1
(D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), 251–307).

## Main results

* `cast_totient_eq_mul_prod`: Euler's product formula
  $\varphi(n) = n \prod_{p \mid n} (1 - 1/p)$ over the reals.
* `primeWeight`, `sum_primeWeight`: the weights
  $\prod_{p \in T} \frac1p \prod_{p \in S \setminus T}(1 - \frac1p)$, $T \subseteq S$, which sum
  to $1$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer

open Finset

/-- **Euler's product formula over the reals.** For every natural number $n$,
$\varphi(n) = n \prod_{p \mid n} (1 - 1/p)$, the product running over the prime factors of $n$
(the real form of Mathlib's `Nat.totient_eq_mul_prod_factors`). -/
theorem cast_totient_eq_mul_prod (n : ℕ) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (fun x : ℚ ↦ (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  simpa [one_div] using h

/-- **The local density weight.** For finite sets $S$, $T$ of natural numbers,
`primeWeight S T` is $\prod_{p \in T} \frac1p \prod_{p \in S \setminus T} (1 - \frac1p)$. -/
noncomputable def primeWeight (S T : Finset ℕ) : ℝ :=
  (∏ p ∈ T, (1 : ℝ) / p) * ∏ p ∈ S \ T, (1 - (1 : ℝ) / p)

/-- If every element of $S$ is at least $1$, then `primeWeight S T` $\ge 0$. -/
theorem primeWeight_nonneg {S T : Finset ℕ} (hS : ∀ p ∈ S, 1 ≤ p) : 0 ≤ primeWeight S T := by
  unfold primeWeight
  refine mul_nonneg (prod_nonneg fun p _ ↦ by positivity) (prod_nonneg fun p hp ↦ ?_)
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hS p (mem_sdiff.1 hp).1
  rw [sub_nonneg, div_le_one (by linarith)]; exact h1

/-- For every finite set $S$ of natural numbers,
$\sum_{T \subseteq S} \mathrm{primeWeight}(S, T) = 1$. -/
theorem sum_primeWeight (S : Finset ℕ) : ∑ T ∈ S.powerset, primeWeight S T = 1 := by
  have h := (prod_add (fun p : ℕ ↦ (1 : ℝ) / p) (fun p : ℕ ↦ 1 - (1 : ℝ) / p) S).symm
  simp only [add_sub_cancel, prod_const_one] at h
  exact h

end MathlibExt.NumberTheory.DuffinSchaeffer
