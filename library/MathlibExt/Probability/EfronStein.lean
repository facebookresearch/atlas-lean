/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

open Finset BigOperators

namespace MathlibExt.Probability.EfronStein

/-!
# Efron–Stein inequality (finite iid specialization)
-/

/-- For weights summing to one, moving the center from the weighted mean adds the squared shift. -/
private theorem weighted_sum_sub_sq {ι : Type*} [inst : Fintype ι]
    (w z : ι → ℝ) (hw : ∑ a, w a = 1) (c : ℝ) :
    ∑ a, w a * (z a - c) ^ 2 =
      (∑ a, w a * (z a - ∑ b, w b * z b) ^ 2) + ((∑ b, w b * z b) - c) ^ 2 := by
  let m := ∑ b, w b * z b
  have expand (t : ℝ) : ∑ a, w a * (z a - t) ^ 2 =
      (∑ a, w a * z a ^ 2) - 2 * t * m + t ^ 2 := by
    have h (a : ι) : w a * (z a - t) ^ 2 =
        w a * z a ^ 2 - 2 * t * (w a * z a) + t ^ 2 * w a := by ring
    simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, hw, mul_one, m]
  rw [expand c, expand m]
  dsimp only [m]
  ring

/-- Finite Jensen for the square: (E Z)^2 ≤ E Z^2. -/
private theorem sq_mean_le_mean_sq
    (ι : Type*) [Fintype ι]
    (w z : ι → ℝ)
    (hw_nonneg : ∀ a : ι, 0 ≤ w a)
    (hw_sum : ∑ a : ι, w a = 1) :
    (∑ a : ι, w a * z a) ^ 2 ≤ ∑ a : ι, w a * (z a) ^ 2 := by
  have h := weighted_sum_sub_sq w z hw_sum 0
  simp only [sub_zero] at h
  rw [h]
  exact le_add_of_nonneg_left (sum_nonneg fun a _ => mul_nonneg (hw_nonneg a) (sq_nonneg _))

/-- Variance equals half the expected squared pairwise difference. -/
private theorem var_eq_half_pair
    (ι : Type*) [Fintype ι]
    (w z : ι → ℝ)
    (hw_sum : ∑ a : ι, w a = 1) :
    ∑ a : ι, w a * (z a - (∑ b : ι, w b * z b)) ^ 2
      = (1 / 2 : ℝ) * ∑ a : ι, ∑ b : ι, w a * w b * (z a - z b) ^ 2 := by
  let m := ∑ b, w b * z b
  have pair (a : ι) : ∑ b, w a * w b * (z a - z b) ^ 2 =
      w a * ((∑ b, w b * (z b - m) ^ 2) + (z a - m) ^ 2) := by
    rw [sub_sq_comm (z a) m, ← weighted_sum_sub_sq w z hw_sum (z a), mul_sum]
    exact sum_congr rfl fun b _ => by rw [sub_sq_comm, mul_assoc]
  simp only [pair, mul_add, sum_add_distrib, ← sum_mul, hw_sum, one_mul, m]
  ring

/-- The product weight sums to one. -/
private theorem sum_eweight_eq_one
    (α : Type*) [Fintype α] [Nonempty α]
    (n : ℕ)
    (p : α → ℝ)
    (hp_sum : ∑ a : α, p a = 1) :
    ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) = 1 := by
  rw [← Fintype.prod_sum]
  simp [hp_sum]

/-- Split a product-weighted sum into the first coordinate and the remaining coordinates. -/
private theorem sum_weight_cons {α : Type*} [inst : Fintype α] {n : ℕ}
    (p : α → ℝ) (g : (Fin (n + 1) → α) → ℝ) :
    ∑ x, (∏ i, p (x i)) * g x =
      ∑ a, p a * ∑ y : Fin n → α, (∏ i, p (y i)) * g (Fin.cons (α := fun _ => α) a y) := by
  rw [← Equiv.sum_comp (Fin.consEquiv _) (fun x => (∏ i, p (x i)) * g x), Fintype.sum_prod_type]
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, mul_assoc,
    mul_sum]

/-- Inductive core of the Efron–Stein inequality. -/
private theorem efron_stein_aux
    (α : Type*) [Fintype α] [Nonempty α]
    (n : ℕ)
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ) :
    (∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * (f x - ∑ y : Fin n → α, (∏ i : Fin n, p (y i)) *
        f y) ^ 2)
      ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ x : Fin n → α, ∑ a : α, (∏ j : Fin n, p (x j)) * p a *
          (f x - f (Function.update x i a)) ^ 2 := by
  revert f
  induction n with
  | zero =>
    intro f
    simp
  | succ n ih =>
    intro f
    let w (y : Fin n → α) := ∏ i, p (y i)
    let g (a : α) (y : Fin n → α) := f (Fin.cons (α := fun _ => α) a y)
    let m (a : α) := ∑ y, w y * g a y
    let cost (i : Fin (n + 1)) := ∑ x : Fin (n + 1) → α, ∑ b,
      (∏ j, p (x j)) * p b * (f x - f (Function.update x i b)) ^ 2
    have hW1 : ∑ y, w y = 1 := sum_eweight_eq_one α n p hp_sum
    have hWnn (y) : 0 ≤ w y := prod_nonneg fun _ _ => hp_nonneg _
    -- Split the resampling cost before distinguishing the head and tail coordinates.
    have resample (i : Fin (n + 1)) : cost i = ∑ a, p a * ∑ y, ∑ b, w y * p b *
        (g a y - f (Function.update (Fin.cons (α := fun _ => α) a y) i b)) ^ 2 := by
      simp only [cost, mul_assoc, ← mul_sum]
      rw [sum_weight_cons p]
    -- For a tail coordinate, condition on the head and apply the induction hypothesis.
    have hBoundA : (∑ a, p a * ∑ y, w y * (g a y - m a) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ i : Fin n, cost i.succ := by
      conv_rhs =>
        arg 2
        simp only [resample, ← Fin.cons_update]
        rw [sum_comm]
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih (g a)) (hp_nonneg a)
    -- For the head coordinate, compare two conditional means over the same tail.
    have hBoundB : (∑ a, p a * (m a - ∑ b, p b * m b) ^ 2) ≤
        (1 / 2 : ℝ) * cost 0 := by
      rw [var_eq_half_pair α p m hp_sum, resample]
      simp only [Fin.update_cons_zero]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (by norm_num)
      conv_rhs => rw [sum_comm, mul_sum]
      refine sum_le_sum fun b _ => ?_
      calc
        _ ≤ p a * p b * (∑ y, w y * (g a y - g b y) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp_nonneg a) (hp_nonneg b))
          simp only [m, ← sum_sub_distrib, ← mul_sub]
          exact sq_mean_le_mean_sq _ _ _ hWnn hW1
        _ = _ := by
          simp only [mul_sum, g]
          exact sum_congr rfl fun y _ => by ring
    -- Total variance is the mean conditional variance plus the variance of the means.
    rw [sum_weight_cons p f, sum_weight_cons p]
    change (∑ a, p a * ∑ y, w y * (g a y - ∑ b, p b * m b) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i, cost i
    conv_rhs => rw [Fin.sum_univ_succ cost, mul_add, add_comm]
    refine le_of_eq_of_le ?_ (add_le_add hBoundA hBoundB)
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_add]
    exact congrArg (p a * ·) (weighted_sum_sub_sq w (g a) hW1 _)

/-- **Efron–Stein inequality for a finite product weight.** Let $\alpha$ be a finite nonempty set,
let $p : \alpha \to \mathbb{R}$ satisfy $p(a) \ge 0$ for every $a \in \alpha$ and
$\sum_{a \in \alpha} p(a) = 1$, let $n \in \mathbb{N}$ and let $f : \alpha^n \to \mathbb{R}$. For
$x = (x_1, \dots, x_n) \in \alpha^n$ write $w(x) = \prod_{j=1}^{n} p(x_j)$, and for a coordinate
$i \in \{1, \dots, n\}$ and $a \in \alpha$ let $x^{(i,a)}$ be $x$ with its $i$-th coordinate
replaced by $a$. Let $\mu = \sum_{x \in \alpha^n} w(x) f(x)$. Then
$$
\sum_{x \in \alpha^n} w(x) \bigl(f(x) - \mu\bigr)^2 \le \frac{1}{2} \sum_{i=1}^{n}
\sum_{x \in \alpha^n} \sum_{a \in \alpha} w(x)\, p(a) \bigl(f(x) - f(x^{(i,a)})\bigr)^2.
$$ -/
theorem efron_stein_finite_iid_general
    {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ}
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ) :
    let μ : ℝ := ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * f x
    let var_ : ℝ :=
      ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * (f x - μ) ^ 2
    var_ ≤ (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ x : Fin n → α, ∑ a : α,
        (∏ j : Fin n, p (x j)) * p a *
          (f x - f (Function.update x i a)) ^ 2 := by
  change (∑ x : Fin n → α, (∏ i : Fin n, p (x i)) *
      (f x - ∑ y : Fin n → α, (∏ i : Fin n, p (y i)) * f y) ^ 2)
    ≤ (1 / 2 : ℝ) * ∑ i : Fin n, ∑ x : Fin n → α, ∑ a : α, (∏ j : Fin n, p (x j)) * p a *
        (f x - f (Function.update x i a)) ^ 2
  exact efron_stein_aux α n p hp_nonneg hp_sum f

set_option linter.unusedDecidableInType false in
/--
**Efron–Stein inequality for finite i.i.d. coordinates.** Let $\alpha$ be a finite nonempty set,
let $p : \alpha \to \mathbb{R}$ satisfy $p(a) \ge 0$ for every $a \in \alpha$ and
$\sum_{a \in \alpha} p(a) = 1$, let $n \in \mathbb{N}$ and let $f : \alpha^n \to \mathbb{R}$. For
$x = (x_1, \dots, x_n) \in \alpha^n$ write $w(x) = \prod_{j=1}^{n} p(x_j)$, and for a coordinate
$i \in \{1, \dots, n\}$ and $a \in \alpha$ let $x^{(i,a)}$ be $x$ with its $i$-th coordinate
replaced by $a$. Let $\mu = \sum_{x \in \alpha^n} w(x) f(x)$. Then
$$
\sum_{x \in \alpha^n} w(x) \bigl(f(x) - \mu\bigr)^2 \le \frac{1}{2} \sum_{i=1}^{n}
\sum_{x \in \alpha^n} \sum_{a \in \alpha} w(x)\, p(a) \bigl(f(x) - f(x^{(i,a)})\bigr)^2.
$$

In words: the variance of $f$ under the product weight is at most half the expected sum of squared
differences under independent resampling of each coordinate.

Source: B. Efron and C. Stein, "The Jackknife Estimate of Variance", Annals of Statistics 9 (1981),
DOI 10.1214/aos/1176345462.
It follows from `efron_stein_finite_iid_general`; the instance `[DecidableEq α]` is
unused and keeps the source's shape.
Proves `Wanted` entry `efron_stein_finite_iid`.
-/
theorem efron_stein_finite_iid
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ}
    (p : α → ℝ)
    (hp_nonneg : ∀ a, 0 ≤ p a)
    (hp_sum : ∑ a : α, p a = 1)
    (f : (Fin n → α) → ℝ) :
    let μ : ℝ := ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * f x
    let var_ : ℝ :=
      ∑ x : Fin n → α, (∏ i : Fin n, p (x i)) * (f x - μ) ^ 2
    var_ ≤ (1 / 2 : ℝ) *
      ∑ i : Fin n, ∑ x : Fin n → α, ∑ a : α,
        (∏ j : Fin n, p (x j)) * p a *
          (f x - f (Function.update x i a)) ^ 2 :=
  efron_stein_finite_iid_general p hp_nonneg hp_sum f

end MathlibExt.Probability.EfronStein
