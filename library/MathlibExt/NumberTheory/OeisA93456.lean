/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`FormalConjectures/OEIS/Auto/93456_fcb3c502.lean` (google-deepmind/formal-conjectures, commit
67338a157bbb8d87e9a349d662f82a868bda6327):
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: The Formal Conjectures Authors.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Products of composites in triangular blocks

Block `n` consists of the `n` numbers from `n (n - 1) / 2 + 1` to `n (n + 1) / 2`. Murthy
conjectured in OEIS A093456 that the product of the composites in a block is divisible by the
product for the block before it, with finitely many exceptions. This is false. Let `p` be a prime
such that `2 p` lies in block `m`, where `m ≥ 9`. Then `p` divides the product for block `m`, while
block `m + 1` ends before `3 p` and contains no multiple of `p`. The Lean proof that Adamczewski's
runs published in August 2026 has the same argument.

## References

* [A. Murthy, *OEIS A093456*, 2004 (Comments: the conjecture)][oeisA093456]
* [A. Murthy, *OEIS A093455*, 2004, edited by D. Wasserman, 2007 (Comments: the product for $n$
  divides the one for $n + 1$ only for $n = 1, 2, 3, 5, 6$, stated without proof)][oeisA093455]
* [T. Adamczewski, *OEIS Open: How many conjectures can language models turn into theorems?*
  (published runs)][adamczewski2026oeis], `oeis_93456_conjecture_0.disproof`, a Lean proof that the
  conjecture is false:
  <https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_93456_conjecture_0/Submission/Spec.lean#L109>
* <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_93456_conjecture_0.lean>
* <https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/93456_fcb3c502.lean>
* <https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/93456_fcb3c502.lean>
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA93456Wanted

/-- Product of composites in the closed triangular block of length n. -/
def triangularCompositeProduct (n : ℕ) : ℕ :=
  ((Finset.Icc (n.choose 2 + 1) ((n + 1).choose 2)).filter
    (fun k => 1 < k ∧ ¬ k.Prime)).prod id

/-- Murthy's conjecture (OEIS A093456, 2004): for all but finitely many n > 1, the product of the
composites from n(n − 1)/2 + 1 to n(n + 1)/2 is divisible by the same product for n − 1. -/
def finite_adjacent_composite_product_nondivisibility : Prop :=
  Set.Finite {n : ℕ | 1 < n ∧ ¬ triangularCompositeProduct (n - 1) ∣
    triangularCompositeProduct n}

private theorem choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right, Nat.add_comm]

private theorem two_mul_choose_two (n : ℕ) : 2 * (n + 1).choose 2 = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [choose_two_succ (n + 1), Nat.mul_add, ih]
    ring

/-- If `2 p` lies in block `m ≥ 9`, where `p` is prime, then the product for block `m` does not
divide the product for block `m + 1`. -/
theorem not_triangularCompositeProduct_dvd_succ {m p : ℕ} (hp : p.Prime) (hm : 9 ≤ m)
    (h₁ : m.choose 2 < 2 * p) (h₂ : 2 * p ≤ (m + 1).choose 2) :
    ¬ triangularCompositeProduct m ∣ triangularCompositeProduct (m + 1) := by
  intro hdvd
  have hmem : 2 * p ∈ (Finset.Icc (m.choose 2 + 1) ((m + 1).choose 2)).filter
      (fun k => 1 < k ∧ ¬ k.Prime) := by
    have := hp.two_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h₁, h₂⟩, by omega,
      Nat.not_prime_mul (by decide) hp.one_lt.ne'⟩
  have hpm : p ∣ triangularCompositeProduct m :=
    (Dvd.intro_left 2 rfl : p ∣ 2 * p).trans (Finset.dvd_prod_of_mem id hmem)
  -- So `p` divides some `k = p j` in block `m + 1`; as `k > 2 p`, we have `j ≥ 3`.
  obtain ⟨k, hk, j, hj⟩ := (hp.prime.dvd_finsetProd_iff id).mp (hpm.trans hdvd)
  have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
  simp only [id] at hj
  have hlast := choose_two_succ (m + 1)
  have hnext := choose_two_succ m
  have hj3 : 3 ≤ j := by
    by_contra! hlt
    have := Nat.mul_le_mul_left p (show j ≤ 2 by omega)
    omega
  have h3p := Nat.mul_le_mul_left p hj3
  -- Hence `3 p ≤ (m + 2).choose 2`, which is too small for `m ≥ 9`.
  obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
  have hsq := two_mul_choose_two l
  nlinarith

/-- **Murthy's conjecture on products of composites in triangular blocks is false.** It is not the
case that for all but finitely many $n > 1$ the product of the composites from $n(n-1)/2 + 1$ to
$n(n+1)/2$ is divisible by the same product for $n - 1$: the divisibility fails for infinitely many
$n$.

Sources:
- [A. Murthy, *OEIS A093456*, 2004 (Comments: the conjecture)][oeisA093456].
- [A. Murthy, *OEIS A093455*, 2004, edited by D. Wasserman, 2007 (Comments: the product for $n$
  divides the one for $n + 1$ only for $n = 1, 2, 3, 5, 6$, stated without proof)][oeisA093455].
- [T. Adamczewski, *OEIS Open: How many conjectures can language models turn into theorems?*
  (published runs)][adamczewski2026oeis], `oeis_93456_conjecture_0.disproof`, a Lean proof that the
  conjecture is false, by the same argument:
  <https://github.com/epoch-research/LeanOpenProblems-results/blob/f02efd9a8c5fc6a735d2a90c33e24f7278ce0ffc/runs/oeis-full-50usd-ant-j0j0g4uzligm1k41/oeis_93456_conjecture_0/Submission/Spec.lean#L109>. -/
theorem finite_adjacent_composite_product_nondivisibility_refuted :
    ¬ finite_adjacent_composite_product_nondivisibility := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨p, hple, hp⟩ := Nat.exists_infinite_primes ((a + 10).choose 2 + 1)
  have hex : ∃ m, 2 * p ≤ (m + 1).choose 2 :=
    ⟨2 * p, by have := choose_two_succ (2 * p); omega⟩
  classical
  -- `m` is the block that contains `2 p`.
  obtain ⟨m, h₂, hmin⟩ : ∃ m, 2 * p ≤ (m + 1).choose 2 ∧ ∀ k < m, ¬ 2 * p ≤ (k + 1).choose 2 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
  have hma : a + 10 ≤ m := by
    by_contra! hlt
    have := Nat.choose_le_choose 2 (show m + 1 ≤ a + 10 by omega)
    omega
  have h₁ : m.choose 2 < 2 * p := by
    have h := hmin (m - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    omega
  refine ⟨m + 1, ⟨by omega, ?_⟩, by omega⟩
  rw [Nat.add_sub_cancel]
  exact not_triangularCompositeProduct_dvd_succ hp (by omega) h₁ h₂

end MathlibExt.NumberTheory.OeisA93456Wanted
