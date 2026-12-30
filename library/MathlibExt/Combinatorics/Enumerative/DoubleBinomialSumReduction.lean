/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace MetaMathlibExt

/-! # Double binomial sum reduction
-/

/--
**Reduction of a double binomial absolute-value sum.** For all natural numbers $\beta$, $m$ and
$n$,

$$\sum_{i=0}^{2m} \sum_{j=0}^{2n} \binom{2m}{i} \binom{2n}{j} \lvert (i-m)-(j-n) \rvert^{\beta}
= \sum_{k=0}^{2(m+n)} \binom{2(m+n)}{k} \lvert k-m-n \rvert^{\beta},$$

with the convention $0^0 = 1$.

In the source's notation, $S_\beta(n) = \sum_k \binom{2n}{n+k} \lvert k \rvert^\beta$ and
$T_\beta(m,n) = \sum_{k,\ell} \binom{2m}{m+k} \binom{2n}{n+\ell} \lvert k-\ell \rvert^\beta$, and
the identity reads $T_\beta(m,n) = S_\beta(m+n)$, after the shift $i = m + k$, $j = n + \ell$.

Source: Richard P. Brent, Hideyuki Ohtsuka, Judy-anne H. Osborn, and Helmut
Prodinger, "Some Binomial Sums Involving Absolute Values," Journal of Integer
Sequences 19 (2016), Article 16.3.7, Theorem (label thm:reduce2to1),
lines 278–283 (with `S_β` defined at lines 245–247 and `T_β` at 271–274),
https://cs.uwaterloo.ca/journals/JIS/VOL19/Brent/brent9.tex
-/
theorem double_binomial_sum_eq_single_binomial_sum
    (β m n : ℕ) :
    Finset.sum (Finset.range (2 * m + 1)) (fun i =>
      Finset.sum (Finset.range (2 * n + 1)) (fun j =>
        Nat.choose (2 * m) i * Nat.choose (2 * n) j *
          Int.natAbs ((i : ℤ) - (m : ℤ) - ((j : ℤ) - (n : ℤ))) ^ β)) =
      Finset.sum (Finset.range (2 * (m + n) + 1)) (fun k =>
        Nat.choose (2 * (m + n)) k *
          Int.natAbs ((k : ℤ) - (m : ℤ) - (n : ℤ)) ^ β) := by
  let row (r : ℕ) (f : ℕ → ℕ) := ∑ i ∈ Finset.range (r + 1), r.choose i * f i
  have step (r : ℕ) (f : ℕ → ℕ) :
      row (r + 1) f = row r f + row r (fun i => f (i + 1)) :=
    Finset.sum_choose_succ_mul (fun i _ => f i) r
  -- Pascal's rule gives the same recurrence for the double and single sums.
  have combine (a b : ℕ) (f : ℕ → ℕ) :
      row a (fun i => row b (fun j => f (i + j))) = row (a + b) f := by
    induction a generalizing f with
    | zero => simp [row]
    | succ a ih =>
      rw [Nat.succ_add, step, step (a + b), ih, ← ih (fun k => f (k + 1))]
      simp only [Nat.add_right_comm _ 1]
  -- Reflecting the inner sum (j ↦ 2n - j) turns the index difference into a sum.
  rw [Nat.mul_add]
  refine Eq.trans ?_ (combine (2 * m) (2 * n) (fun k => ((k : ℤ) - m - n).natAbs ^ β))
  dsimp only [row]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_flip, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range_succ_iff.mp hj
  rw [Nat.choose_symm hj', Nat.mul_assoc,
    show (i : ℤ) - m - (((2 * n - j : ℕ) : ℤ) - n) = ((i + j : ℕ) : ℤ) - m - n by omega]

end MetaMathlibExt
