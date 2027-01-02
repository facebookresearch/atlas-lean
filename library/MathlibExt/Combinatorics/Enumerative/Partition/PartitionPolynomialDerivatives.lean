/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt

private theorem deriv_sum_aux (k n : ℕ) (m : ℕ → ℕ) (x : ℝ) :
    iteratedDeriv n (fun y => ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * y ^ i) x =
      ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * (i.descFactorial n : ℝ) * x ^ (i - n) := by
  have hcd : ∀ i ∈ Finset.Icc 1 k,
      ContDiffAt ℝ (↑n) (fun y => (m i : ℝ) * y ^ i) x := by
    intro i _
    fun_prop
  have hpow : ∀ i ∈ Finset.Icc 1 k,
      ContDiffAt ℝ (↑n) (fun y : ℝ => y ^ i) x := by
    intro i _
    fun_prop
  have hfun : (fun y => ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * y ^ i) =
      ∑ i ∈ Finset.Icc 1 k, (fun y => (m i : ℝ) * y ^ i) := by
    funext y
    simp [Finset.sum_apply]
  rw [hfun, iteratedDeriv_sum hcd]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedDeriv_const_mul _ (hpow i ‹_›)]
  rw [iteratedDeriv_pow]
  ring

private theorem stirling_cast_aux (i d : ℕ) :
    (i : ℝ) ^ d = ∑ j ∈ Finset.range (d + 1),
      (Nat.stirlingSecond d j : ℝ) * (i.descFactorial j : ℝ) := by
  have h := Nat.pow_eq_sum_stirlingSecond_mul_descFactorial i d
  have h2 := congrArg (Nat.cast : ℕ → ℝ) h
  simp only [Nat.cast_pow, Nat.cast_sum, Nat.cast_mul] at h2
  exact h2

/-- **Stirling recursion for derivatives, for arbitrary multiplicities.** Let $k$ and $d$ be
natural numbers, let $m \colon \mathbb{N} \to \mathbb{N}$, write $m_i = m(i)$, and let
$f(y) = \sum_{i=1}^{k} m_i y^i$ for real $y$. Then for every real $x \ne 0$,
$$f^{(d)}(x) = \sum_{i=1}^{k} i^d m_i x^{i-d} -
\sum_{j=0}^{d-1} S(d, j)\, x^{j-d} f^{(j)}(x),$$
where $S(d, j)$ are the Stirling numbers of the second kind and $f^{(j)}$ is the $j$th
derivative of $f$. No relation between $d$ and $k$ is assumed. -/
theorem partitionPolynomial_iteratedDeriv_eq_sum_stirlingSecond_general
    (k d : ℕ) (m : ℕ → ℕ) (x : ℝ) (hx : x ≠ 0) :
    let f : ℝ → ℝ := fun y => ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * y ^ i
    iteratedDeriv d f x =
      (∑ i ∈ Finset.Icc 1 k,
          (i : ℝ) ^ d * (m i : ℝ) * x ^ ((i : ℤ) - d)) -
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : ℝ) * x ^ ((j : ℤ) - d) *
            iteratedDeriv j f x := by
  intro f
  have hf (n : ℕ) : iteratedDeriv n f x =
      ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * (i.descFactorial n : ℝ) * x ^ ((i : ℤ) - n) := by
    refine (deriv_sum_aux k n m x).trans (Finset.sum_congr rfl fun i _ => ?_)
    rcases le_or_gt n i with h | h
    · rw [← Nat.cast_sub h, zpow_natCast]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]
  have hd : iteratedDeriv d f x =
      (Nat.stirlingSecond d d : ℝ) * x ^ ((d : ℤ) - d) * iteratedDeriv d f x := by
    simp [Nat.stirlingSecond_self]
  rw [eq_sub_iff_add_eq', hd, ← Finset.sum_range_succ (fun j =>
    (Nat.stirlingSecond d j : ℝ) * x ^ ((j : ℤ) - d) * iteratedDeriv j f x)]
  simp_rw [hf, Finset.mul_sum, stirling_cast_aux _ d, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_add_sub_cancel' (j : ℤ) d i, zpow_add₀ hx]
  ring


/--
**Derivatives of the partition polynomial via Stirling numbers.** Let $k \ge 1$, let
$m \colon \mathbb{N} \to \mathbb{N}$, and write $m_i = m(i)$. Assume $m_k \ne 0$ and $m_i = 0$
for every $i$ outside $\{1, \dots, k\}$, so that $m$ lists the part multiplicities of a
partition $\lambda = \langle 1^{m_1}, \dots, k^{m_k} \rangle$ with largest part $k$. Let
$f(y) = \sum_{i=1}^{k} m_i y^i$ for real $y$. Then for every natural number $d \le k$ and every
real $x \ne 0$,
$$f^{(d)}(x) = \sum_{i=1}^{k} i^d m_i x^{i-d} -
\sum_{j=0}^{d-1} S(d, j)\, x^{j-d} f^{(j)}(x),$$
where $S(d, j)$ are the Stirling numbers of the second kind and $f^{(j)}$ is the $j$th
derivative of $f$; for $d = 0$ the second sum is empty.

The four hypotheses (`_hk`, `_hm_top`, `_hm_support`, `_hd`) are retained to match the source
statement; `partitionPolynomial_iteratedDeriv_eq_sum_stirlingSecond_general` proves the same
identity without them.

Proves `Wanted` entry `partitionPolynomial_iteratedDeriv_eq_sum_stirlingSecond`.

Source: Madeline Locus Dawsey, Tyler Russell, and Dannie Urban, "Derivatives and Integrals
of Polynomials Associated with Integer Partitions," Journal of Integer Sequences 25 (2022),
Article 22.5.1, Theorem 1 (label `derivativethm`), lines 108–114,
<https://cs.uwaterloo.ca/journals/JIS/VOL25/Dawsey/dawsey3.tex>.
-/
theorem partitionPolynomial_iteratedDeriv_eq_sum_stirlingSecond
    (k d : ℕ) (m : ℕ → ℕ) (_hk : 0 < k)
    (_hm_top : m k ≠ 0)
    (_hm_support : ∀ i, m i ≠ 0 → i ∈ Finset.Icc 1 k)
    (x : ℝ) (hx : x ≠ 0) (_hd : d ≤ k) :
    let f : ℝ → ℝ := fun y => ∑ i ∈ Finset.Icc 1 k, (m i : ℝ) * y ^ i
    iteratedDeriv d f x =
      (∑ i ∈ Finset.Icc 1 k,
          (i : ℝ) ^ d * (m i : ℝ) * x ^ ((i : ℤ) - d)) -
        ∑ j ∈ Finset.range d,
          (Nat.stirlingSecond d j : ℝ) * x ^ ((j : ℤ) - d) *
            iteratedDeriv j f x := by
  exact partitionPolynomial_iteratedDeriv_eq_sum_stirlingSecond_general k d m x hx

end MetaMathlibExt
