/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Fin.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spearman's sum to a ranking and to its reverse

Two leaderboards rank the same $n$ models. Spearman's sum
$S(\sigma, \tau) = \sum_c (\sigma(c) - \tau(c))^2$ adds up the squared differences of the places of
each model, and Spearman's coefficient is $\rho = 1 - 6S/(n(n^2 - 1))$. For every $n$ and all
rankings, the sums to a ranking and to its reverse add up to $n(n^2 - 1)/3$. Hence $S$ is at most
$n(n^2 - 1)/3$, with equality exactly when one ranking is the reverse of the other, and $S = 0$
exactly for equal rankings. For $n \ge 2$, the coefficient lies between $-1$ and $1$, is $1$ exactly
for equal rankings and $-1$ exactly for reversed ones, and reversing one ranking changes its sign.
For $n \le 1$ the formula for $\rho$ divides by $0$, and Lean's convention $x / 0 = 0$ makes
`spearmanRho` equal to $1$.

**Setting.** A ranking of $n$ items is a permutation of `Fin n`, read as the place of each item,
as in `RankDistances`. The reverse of a ranking $\tau$ puts item $c$ at the place `Fin.rev` of
$\tau(c)$, which is $n - 1 - \tau(c)$.

* `spearmanSum`, `spearmanRho`: Spearman's sum and Spearman's coefficient.
* `spearmanSum_add_spearmanSum_rev`: $S(\sigma, \tau) + S(\sigma, \bar\tau) = n(n^2 - 1)/3$, with
  $\bar\tau$ the reverse of $\tau$.
* `spearmanSum_nonneg`, `spearmanSum_eq_zero_iff`, `three_mul_spearmanSum_le`,
  `three_mul_spearmanSum_eq_iff`: $0 \le S \le n(n^2 - 1)/3$, with $S = 0$ exactly for equal
  rankings and $S = n(n^2 - 1)/3$ exactly for reversed ones.
* `spearmanRho_mem_Icc`, `spearmanRho_eq_one_iff`, `spearmanRho_eq_neg_one_iff`, `spearmanRho_rev`:
  for $n \ge 2$, $-1 \le \rho \le 1$, with the two equality cases, and
  $\rho(\sigma, \bar\tau) = -\rho(\sigma, \tau)$.

## References

* C. Spearman, *The proof and measurement of association between two things*, American Journal of
  Psychology 15 (1904), for the coefficient.
-/

@[expose] public section

namespace MetaMathlibExt

open Finset

/-- **Spearman's sum** $S(\sigma, \tau) = \sum_c (\sigma(c) - \tau(c))^2$ of two rankings $\sigma$
and $\tau$ of $n$ items, as an integer.

Source: C. Spearman, *The proof and measurement of association between two things*, American
Journal of Psychology 15 (1904), for the coefficient. Introduced here, as notation: this
definition. -/
def spearmanSum {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℤ :=
  ∑ c, (((σ c).val : ℤ) - (τ c).val) ^ 2

-- The sum of `(2c - (n - 1))²` over the positions `c` of `n` items.
private def sqSpread (n : ℕ) : ℤ := ∑ c ∈ range n, (2 * (c : ℤ) - (n - 1)) ^ 2

-- Two more items add `2 (n + 1)²` to the sum.
private theorem sqSpread_add_two (n : ℕ) : sqSpread (n + 2) = sqSpread n + 2 * (n + 1) ^ 2 := by
  unfold sqSpread
  rw [sum_range_succ, sum_range_succ']
  have h : ∀ c ∈ range n,
      (2 * ((c + 1 : ℕ) : ℤ) - ((n + 2 : ℕ) - 1)) ^ 2 = (2 * (c : ℤ) - (n - 1)) ^ 2 := by
    intro c _
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h]
  push_cast
  ring

-- Three times the sum is `n (n² - 1)`.
private theorem three_mul_sqSpread (n : ℕ) : 3 * sqSpread n = n * ((n : ℤ) ^ 2 - 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [sqSpread]
  | one => simp [sqSpread]
  | more n ih _ =>
    rw [sqSpread_add_two]
    push_cast
    nlinarith [ih]

-- Moving a sum over positions through a ranking.
private theorem sum_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : ℕ → ℤ) :
    ∑ c, f (σ c).val = ∑ c ∈ range n, f c := by
  rw [Equiv.sum_comp σ (fun c => f c.val), Fin.sum_univ_eq_sum_range]

/-- **For every $n$ and all rankings $\sigma$ and $\tau$ of $n$ items, Spearman's sums to $\tau$ and
to its reverse add up to $n(n^2 - 1)/3$.** With $\bar\tau(c)$ the reverse place of $\tau(c)$,
$3(S(\sigma, \tau) + S(\sigma, \bar\tau)) = n(n^2 - 1)$.

Source: derived here. -/
theorem spearmanSum_add_spearmanSum_rev {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    3 * (spearmanSum σ τ + spearmanSum σ (τ.trans Fin.revPerm)) = n * ((n : ℤ) ^ 2 - 1) := by
  have key : ∀ c : Fin n, 4 * ((((σ c).val : ℤ) - (τ c).val) ^ 2 +
      (((σ c).val : ℤ) - ((τ.trans Fin.revPerm) c).val) ^ 2) =
      2 * (2 * ((σ c).val : ℤ) - (n - 1)) ^ 2 + 2 * (2 * ((τ c).val : ℤ) - (n - 1)) ^ 2 := by
    intro c
    rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
    have := (τ c).isLt
    push_cast [Nat.cast_sub (by omega : (τ c).val + 1 ≤ n)]
    ring
  have h4 : 4 * (spearmanSum σ τ + spearmanSum σ (τ.trans Fin.revPerm)) =
      4 * sqSpread n := by
    unfold spearmanSum sqSpread
    rw [← sum_add_distrib, mul_sum, sum_congr rfl fun c _ => key c, sum_add_distrib, ← mul_sum,
      ← mul_sum, sum_comp_perm σ (fun c => (2 * (c : ℤ) - (n - 1)) ^ 2),
      sum_comp_perm τ (fun c => (2 * (c : ℤ) - (n - 1)) ^ 2)]
    ring
  have := three_mul_sqSpread n
  linarith

/-- **For every $n$ and all rankings of $n$ items, Spearman's sum is nonnegative.**

Source: derived here. -/
theorem spearmanSum_nonneg {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : 0 ≤ spearmanSum σ τ :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- **For every $n$ and all rankings $\sigma$ and $\tau$ of $n$ items, Spearman's sum is $0$ exactly
when the rankings are equal.**

Source: derived here. -/
theorem spearmanSum_eq_zero_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    spearmanSum σ τ = 0 ↔ σ = τ := by
  constructor
  · intro h
    ext c
    have := (sum_eq_zero_iff_of_nonneg fun d _ => sq_nonneg
      (((σ d).val : ℤ) - (τ d).val)).1 h c (mem_univ c)
    have : ((σ c).val : ℤ) = (τ c).val := by nlinarith
    exact_mod_cast this
  · rintro rfl
    simp [spearmanSum]

/-- **For every $n$ and all rankings of $n$ items, Spearman's sum is at most $n(n^2 - 1)/3$.** In
integers, $3S(\sigma, \tau) \le n(n^2 - 1)$.

Source: derived here. -/
theorem three_mul_spearmanSum_le {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    3 * spearmanSum σ τ ≤ n * ((n : ℤ) ^ 2 - 1) := by
  have := spearmanSum_add_spearmanSum_rev σ τ
  have := spearmanSum_nonneg σ (τ.trans Fin.revPerm)
  linarith

/-- **For every $n$ and all rankings $\sigma$ and $\tau$ of $n$ items, Spearman's sum is
$n(n^2 - 1)/3$ exactly when $\sigma$ is the reverse of $\tau$.** In integers,
$3S(\sigma, \tau) = n(n^2 - 1)$ if and only if $\sigma(c)$ is the reverse place `Fin.rev` of
$\tau(c)$ for every item $c$.

Source: derived here. -/
theorem three_mul_spearmanSum_eq_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    3 * spearmanSum σ τ = n * ((n : ℤ) ^ 2 - 1) ↔ ∀ c, σ c = Fin.rev (τ c) := by
  have h := spearmanSum_add_spearmanSum_rev σ τ
  have hz : 3 * spearmanSum σ τ = n * ((n : ℤ) ^ 2 - 1) ↔
      spearmanSum σ (τ.trans Fin.revPerm) = 0 := by
    constructor <;> intro h' <;> linarith
  rw [hz, spearmanSum_eq_zero_iff, Equiv.ext_iff]
  simp only [Equiv.trans_apply, Fin.revPerm_apply]

/-- **Spearman's coefficient** $\rho(\sigma, \tau) = 1 - 6S(\sigma, \tau)/(n(n^2 - 1))$ of two
rankings of $n$ items. For $n \le 1$ the denominator is $0$, and Lean's convention $x / 0 = 0$ gives
$1$.

Source: C. Spearman, *The proof and measurement of association between two things*, American
Journal of Psychology 15 (1904), for the coefficient. Introduced here, as notation: this
definition. -/
noncomputable def spearmanRho {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℝ :=
  1 - 6 * spearmanSum σ τ / (n * ((n : ℝ) ^ 2 - 1))

-- For `n ≥ 2` the denominator of the coefficient is positive.
private theorem denom_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < n * ((n : ℝ) ^ 2 - 1) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) ^ 2 - 1 := by nlinarith
  positivity

-- The identity of the two sums, read in the reals.
private theorem sums_real {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    3 * ((spearmanSum σ τ : ℝ) + spearmanSum σ (τ.trans Fin.revPerm)) =
      n * ((n : ℝ) ^ 2 - 1) := by
  exact_mod_cast spearmanSum_add_spearmanSum_rev σ τ

-- The coefficient times its denominator.
private theorem rho_mul {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    spearmanRho σ τ * (n * ((n : ℝ) ^ 2 - 1)) = n * ((n : ℝ) ^ 2 - 1) - 6 * spearmanSum σ τ := by
  have hd := denom_pos hn
  unfold spearmanRho
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']

/-- **For $n \ge 2$ and all rankings $\sigma$ and $\tau$ of $n$ items, reversing $\tau$ changes the
sign of Spearman's coefficient.** With $\bar\tau(c)$ the reverse place of $\tau(c)$,
$\rho(\sigma, \bar\tau) = -\rho(\sigma, \tau)$.

Source: derived here. -/
theorem spearmanRho_rev {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    spearmanRho σ (τ.trans Fin.revPerm) = -spearmanRho σ τ := by
  have hd := denom_pos hn
  have h := sums_real σ τ
  have h1 := rho_mul hn σ τ
  have h2 := rho_mul hn σ (τ.trans Fin.revPerm)
  have : spearmanRho σ (τ.trans Fin.revPerm) * (n * ((n : ℝ) ^ 2 - 1)) =
      -spearmanRho σ τ * (n * ((n : ℝ) ^ 2 - 1)) := by linarith
  exact mul_right_cancel₀ hd.ne' this

/-- **For $n \ge 2$ and all rankings of $n$ items, Spearman's coefficient lies between $-1$ and
$1$.**

Source: the coefficient of C. Spearman, *The proof and measurement of association between two
things*, American Journal of Psychology 15 (1904). Derived here: this statement. -/
theorem spearmanRho_mem_Icc {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    spearmanRho σ τ ∈ Set.Icc (-1) 1 := by
  have hd := denom_pos hn
  have h := sums_real σ τ
  have hm := rho_mul hn σ τ
  have h0 : (0 : ℝ) ≤ spearmanSum σ τ := by exact_mod_cast spearmanSum_nonneg σ τ
  have h1 : (0 : ℝ) ≤ spearmanSum σ (τ.trans Fin.revPerm) := by
    exact_mod_cast spearmanSum_nonneg σ (τ.trans Fin.revPerm)
  constructor
  · exact le_of_mul_le_mul_right (by linarith) hd
  · exact le_of_mul_le_mul_right (by linarith) hd

/-- **For $n \ge 2$ and all rankings $\sigma$ and $\tau$ of $n$ items, Spearman's coefficient is $1$
exactly when the rankings are equal.**

Source: derived here. -/
theorem spearmanRho_eq_one_iff {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    spearmanRho σ τ = 1 ↔ σ = τ := by
  have hd := denom_pos hn
  have hm := rho_mul hn σ τ
  rw [← spearmanSum_eq_zero_iff]
  constructor
  · intro h
    rw [h, one_mul] at hm
    exact_mod_cast (by linarith : (spearmanSum σ τ : ℝ) = 0)
  · intro h
    rw [h, Int.cast_zero, mul_zero, sub_zero] at hm
    exact mul_right_cancel₀ hd.ne' (by rw [hm, one_mul])

/-- **For $n \ge 2$ and all rankings $\sigma$ and $\tau$ of $n$ items, Spearman's coefficient is
$-1$ exactly when $\sigma$ is the reverse of $\tau$.** That is, $\sigma(c)$ is the reverse place
`Fin.rev` of $\tau(c)$ for every item $c$.

Source: derived here. -/
theorem spearmanRho_eq_neg_one_iff {n : ℕ} (hn : 2 ≤ n) (σ τ : Equiv.Perm (Fin n)) :
    spearmanRho σ τ = -1 ↔ ∀ c, σ c = Fin.rev (τ c) := by
  have hd := denom_pos hn
  have hm := rho_mul hn σ τ
  rw [← three_mul_spearmanSum_eq_iff]
  constructor
  · intro h
    rw [h] at hm
    have : ((3 * spearmanSum σ τ : ℤ) : ℝ) = ((n * ((n : ℤ) ^ 2 - 1) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · intro h
    have h3 : 3 * (spearmanSum σ τ : ℝ) = n * ((n : ℝ) ^ 2 - 1) := by exact_mod_cast h
    exact mul_right_cancel₀ hd.ne' (by rw [hm]; linarith)

end MetaMathlibExt
