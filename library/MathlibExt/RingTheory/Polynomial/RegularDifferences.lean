/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Div

/-!
# The root bound for a set with cancellable differences

Only differences of distinct evaluation points need to be cancellable. The coefficient ring
may have zero divisors.
-/

namespace RegularDifferences

open Finset Polynomial

/-- Let $s$ be a finite subset of a commutative ring $R$ with identity (the cited paper assumes
$s$ nonempty; the empty case is trivial). Suppose that for distinct $u,v\in s$ and any $a\in R$,
$(u-v)a=0$ implies $a=0$. For every nonzero polynomial $p\in R[X]$, each such difference is a
non-zero-divisor, and the number of distinct roots of $p$ in $s$ is at most its degree.

Source: Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt,
[*On Zeros of a Polynomial in a Finite Grid*](https://doi.org/10.1017/S0963548317000566),
*Combinatorics, Probability and Computing* 27 (2018), 310–333 (not read; unverified).

Source: Anurag Bishnoi, Pete L. Clark, Aditya Potukuchi and John R. Schmitt,
*On Zeros of a Polynomial in a Finite Grid*,
[arXiv:1508.06020v2](https://arxiv.org/abs/1508.06020v2), §3.2, base case of the proof of
Theorem 1.2, p. 8 (not read; unverified). -/
public theorem bound {R : Type*} [CommRing R] [DecidableEq R] (s : Finset R)
    (h : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ a : R, (u - v) * a = 0 → a = 0)
    (p : R[X]) (hp : p ≠ 0) :
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → u - v ∈ nonZeroDivisors R) ∧
      (s.filter (fun u => p.eval u = 0)).card ≤ p.natDegree := by
  refine ⟨fun u hu v hv huv => mem_nonZeroDivisors_iff_left.mpr (h u hu v hv huv), ?_⟩
  have := Polynomial.Nontrivial.of_polynomial_ne hp
  suffices aux : ∀ t : Finset R, t ⊆ s → ∀ f : R[X], f ≠ 0 → (∀ x ∈ t, f.eval x = 0) →
      t.card ≤ f.natDegree from
    aux _ (filter_subset _ _) p hp fun _ hx => (mem_filter.mp hx).2
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    intro hsub f hf hzero
    obtain ⟨ha, ht⟩ := insert_subset_iff.mp hsub
    obtain ⟨q, rfl⟩ := dvd_iff_isRoot.mpr (show f.IsRoot a from hzero a (mem_insert_self _ _))
    have hq : q ≠ 0 := right_ne_zero_of_mul hf
    have hrem (b) (hb : b ∈ t) : q.eval b = 0 := by
      have he := hzero b (mem_insert_of_mem hb)
      rw [eval_mul, eval_sub, eval_X, eval_C] at he
      exact h b (ht hb) a ha (ne_of_mem_of_not_mem hb hat) _ he
    rw [card_insert_of_notMem hat, (monic_X_sub_C a).natDegree_mul' hq, natDegree_X_sub_C,
      add_comm 1]
    exact Nat.succ_le_succ (ih ht q hq hrem)

end RegularDifferences
