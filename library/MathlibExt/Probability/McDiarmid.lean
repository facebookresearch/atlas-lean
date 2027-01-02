/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Exponential
import MathlibExt.Probability.Concentration.BoundedDifferences

@[expose] public section

open Finset BigOperators

namespace MathlibExt.Probability.McDiarmid

/-!
# McDiarmid bounded-differences
-/

-- Specialize the product law to identical marginals and keep the sharp zero-sensitivity case:
-- the exponential bound alone would give only `prob ≤ 1` there.
private lemma mcdiarmid_iid_cases
    {α : Type*} [instFin : Fintype α] [instNe : Nonempty α] {n : ℕ}
    (p : α → ℝ) (hp_nonneg : ∀ a, 0 ≤ p a) (hp_sum : ∑ a, p a = 1)
    (f : (Fin n → α) → ℝ) (c : Fin n → ℝ) (hc_nonneg : ∀ i, 0 ≤ c i)
    (t : ℝ) (ht : 0 < t)
    (hbd : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    let mu := ∑ y : Fin n → α, (∏ i, p (y i)) * f y
    let prob := ∑ x ∈ univ.filter (fun x => decide (t ≤ f x - mu)), ∏ i, p (x i)
    if ∑ i, c i ^ 2 = 0 then prob = 0 else prob ≤ Real.exp (-2 * t ^ 2 / ∑ i, c i ^ 2) := by
  simp only [decide_eq_true_eq]
  split
  · rename_i hzero
    exact mcdiarmid_product_of_sum_sq_eq_zero (α := fun _ : Fin n => α)
      (fun _ => p) (fun _ => hp_nonneg) (fun _ => hp_sum) f c hzero t ht hbd
  · exact mcdiarmid_product_general (α := fun _ : Fin n => α)
      (fun _ => p) (fun _ => hp_nonneg) (fun _ => hp_sum) f c hc_nonneg t ht hbd

/-- **McDiarmid's inequality when the sensitivities are not all zero.** Let $n \in \mathbb{N}$,
let $\alpha$ be a finite nonempty set with weights $p : \alpha \to \mathbb{R}$ such that
$p(a) \ge 0$ for all $a$ and $\sum_{a \in \alpha} p(a) = 1$, and give each $x \in \alpha^n$ the
product weight $P(x) = \prod_{i<n} p(x_i)$. Let $f : \alpha^n \to \mathbb{R}$ and let
$c_0, \dots, c_{n-1} \ge 0$ be such that $|f(x) - f(y)| \le c_i$ whenever $x, y \in \alpha^n$
agree in every coordinate other than $i$, and suppose $\sum_{i<n} c_i^2 > 0$. Write
$\mu = \sum_{x \in \alpha^n} P(x) f(x)$ for the mean of $f$. Then for every real $t > 0$,
$$
\sum_{x \in \alpha^n,\ f(x) - \mu \ge t} P(x) \le \exp\Big(-\frac{2t^2}{\sum_{i<n} c_i^2}\Big).
$$
-/
theorem mcdiarmid_one_sided_finite_iid_general
    {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ}
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ)
    (c : Fin n → ℝ)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_pos : 0 < ∑ i : Fin n, c i ^ 2)
    (t : ℝ) (ht : 0 < t)
    (hbd : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    let mu : ℝ := ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * f x
    let prob : ℝ :=
      ∑ x ∈ (Finset.univ.filter fun x => decide (t ≤ f x - mu)),
        ∏ i : Fin n, p (x i)
    prob ≤ Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
  simpa only [ite_eq_right hc_pos.ne'] using
    mcdiarmid_iid_cases p hp_nonneg hp_sum f c hc_nonneg t ht hbd

/-- **The upper tail vanishes when every sensitivity is zero.** Let $n \in \mathbb{N}$, let
$\alpha$ be a finite nonempty set with weights $p : \alpha \to \mathbb{R}$ such that
$p(a) \ge 0$ for all $a$ and $\sum_{a \in \alpha} p(a) = 1$, and give each $x \in \alpha^n$ the
product weight $P(x) = \prod_{i<n} p(x_i)$. Let $f : \alpha^n \to \mathbb{R}$ and let
$c_0, \dots, c_{n-1} \ge 0$ be such that $|f(x) - f(y)| \le c_i$ whenever $x, y \in \alpha^n$
agree in every coordinate other than $i$, and suppose $\sum_{i<n} c_i^2 = 0$. Write
$\mu = \sum_{x \in \alpha^n} P(x) f(x)$ for the mean of $f$. Then for every real $t > 0$,
$$
\sum_{x \in \alpha^n,\ f(x) - \mu \ge t} P(x) = 0.
$$

Indeed, changing one coordinate never changes $f$, so the upper tail is empty. -/
theorem mcdiarmid_one_sided_finite_iid_of_sum_sq_eq_zero
    {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ}
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ)
    (c : Fin n → ℝ)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (hc_zero : ∑ i : Fin n, c i ^ 2 = 0)
    (t : ℝ) (ht : 0 < t)
    (hbd : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    let mu : ℝ := ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * f x
    let prob : ℝ :=
      ∑ x ∈ (Finset.univ.filter fun x => decide (t ≤ f x - mu)),
        ∏ i : Fin n, p (x i)
    prob = 0 := by
  simpa only [ite_eq_left hc_zero] using
    mcdiarmid_iid_cases p hp_nonneg hp_sum f c hc_nonneg t ht hbd

set_option linter.unusedDecidableInType false in
/--
**McDiarmid's bounded-differences inequality, finite i.i.d. case.** Let $n \in \mathbb{N}$, let
$\alpha$ be a finite nonempty set with weights $p : \alpha \to \mathbb{R}$ such that
$p(a) \ge 0$ for all $a$ and $\sum_{a \in \alpha} p(a) = 1$, and give each $x \in \alpha^n$ the
product weight $P(x) = \prod_{i<n} p(x_i)$. Let $f : \alpha^n \to \mathbb{R}$ and let
$c_0, \dots, c_{n-1} \ge 0$ be such that $|f(x) - f(y)| \le c_i$ whenever $x, y \in \alpha^n$
agree in every coordinate other than $i$. Write $\mu = \sum_{x \in \alpha^n} P(x) f(x)$ for the
mean of $f$. Then for every real $t > 0$,
$$
\sum_{x \in \alpha^n,\ f(x) - \mu \ge t} P(x) \le \exp\Big(-\frac{2t^2}{\sum_{i<n} c_i^2}\Big),
$$
where a quotient by $0$ is read as $0$, so the bound is $1$ when every $c_i$ is $0$.

Source: C. McDiarmid, Surveys in Combinatorics 1989, 148-188, DOI 10.1017/CBO9781107359949.008.
When every `c i` is `0` (including `n = 0`), the right-hand side is `Real.exp 0 = 1` by Lean's
convention `x / 0 = 0`; `mcdiarmid_one_sided_finite_iid_of_sum_sq_eq_zero` gives the sharp value
`prob = 0` there, and `mcdiarmid_one_sided_finite_iid_general` covers `0 < ∑ i, c i ^ 2`. The
instance `[DecidableEq α]` is unused and keeps the source's shape.
Proves `Wanted` entry `mcdiarmid_one_sided_finite_iid`.
-/
theorem mcdiarmid_one_sided_finite_iid
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ}
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ)
    (c : Fin n → ℝ)
    (hc_nonneg : ∀ i, 0 ≤ c i)
    (t : ℝ) (ht : 0 < t)
    (hbd : ∀ (i : Fin n) (x y : Fin n → α),
      (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ c i) :
    let mu : ℝ := ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * f x
    let prob : ℝ :=
      ∑ x ∈ (Finset.univ.filter fun x => decide (t ≤ f x - mu)),
        ∏ i : Fin n, p (x i)
    prob ≤ Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
  intro mu prob
  rcases (Finset.sum_nonneg fun i _ => sq_nonneg (c i)).eq_or_lt with hS | hS
  · exact (mcdiarmid_one_sided_finite_iid_of_sum_sq_eq_zero p hp_nonneg hp_sum f c hc_nonneg
      hS.symm t ht hbd).le.trans (Real.exp_pos _).le
  · exact mcdiarmid_one_sided_finite_iid_general p hp_nonneg hp_sum f c hc_nonneg hS t ht hbd

end MathlibExt.Probability.McDiarmid
