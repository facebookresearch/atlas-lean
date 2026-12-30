/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace MetaMathlibExt

/-! # Addition formula for Stirling numbers of the first kind
-/

/--
**Addition formula for Stirling numbers of the first kind.** Write $c(n,k)$ for the unsigned
Stirling numbers of the first kind and $u^{\overline{i}} = u(u+1)\cdots(u+i-1)$ for the rising
factorial. For all natural numbers $u$, $v$ and $k$,
$$c(u+v,k) = \sum_{j=0}^{v} \sum_{i=0}^{v} \binom{v}{i}\, u^{\overline{i}}\, c(v-i,j)\, c(u,k-j),$$
where a term with $j > k$ is read as $0$.

Source: Grzegorz Rządkowski, "Two Formulas for Successive Derivatives
and Their Applications," Journal of Integer Sequences 12 (2009),
Article 09.8.2, Theorem, equation (ex44), lines 257–263,
https://cs.uwaterloo.ca/journals/JIS/VOL12/Rzadkowski/rzadkowski3.tex
-/
theorem stirlingFirst_addition (u v k : ℕ) :
    Nat.stirlingFirst (u + v) k =
      ∑ j ∈ Finset.range (v + 1), ∑ i ∈ Finset.range (v + 1),
        v.choose i * u.ascFactorial i * Nat.stirlingFirst (v - i) j *
          (if j ≤ k then Nat.stirlingFirst u (k - j) else 0) := by
  have hrec (g : ℕ → ℕ) (m N : ℕ) :
      ∑ j ∈ Finset.range (N + 1), Nat.stirlingFirst (m + 1) j * g j =
        m * ∑ j ∈ Finset.range (N + 1), Nat.stirlingFirst m j * g j +
          ∑ j ∈ Finset.range N, Nat.stirlingFirst m j * g (j + 1) := by
    have h0 : m * Nat.stirlingFirst m 0 = 0 := by cases m <;> simp
    simp only [Finset.sum_range_succ', Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero,
      add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc, h0]
    ring
  -- Sum over `j` innermost, with any upper limit `N ≥ v`, so that `hrec` applies.
  suffices h : ∀ N, v ≤ N → ∑ i ∈ Finset.range (v + 1), v.choose i * (u.ascFactorial i *
      ∑ j ∈ Finset.range (N + 1), Nat.stirlingFirst (v - i) j *
        (if j ≤ k then Nat.stirlingFirst u (k - j) else 0)) = Nat.stirlingFirst (u + v) k by
    rw [Finset.sum_comm, ← h v le_rfl]
    simp only [Finset.mul_sum, mul_assoc]
  induction v generalizing k with
  | zero => simp [Finset.sum_range_succ']
  | succ v ih =>
    rintro (_ | N) hN
    · omega
    have hstep : Nat.stirlingFirst (u + (v + 1)) k = (u + v) * Nat.stirlingFirst (u + v) k +
        ∑ i ∈ Finset.range (v + 1), v.choose i * (u.ascFactorial i *
          ∑ j ∈ Finset.range (N + 1), Nat.stirlingFirst (v - i) j *
            (if j + 1 ≤ k then Nat.stirlingFirst u (k - (j + 1)) else 0)) := by
      cases k with
      | zero => cases h : u + v <;> simp [← add_assoc, h]
      | succ k => simpa [← add_assoc, Nat.stirlingFirst_succ_succ] using (ih k N (by omega)).symm
    refine (Finset.sum_choose_succ_mul (R := ℕ) (fun i m => u.ascFactorial i *
      ∑ j ∈ Finset.range (N + 1 + 1), Nat.stirlingFirst m j *
        (if j ≤ k then Nat.stirlingFirst u (k - j) else 0)) v).trans ?_
    rw [hstep, ← ih k (N + 1) (by omega), Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiv : i ≤ v := Finset.mem_range_succ_iff.mp hi
    rw [Nat.sub_add_comm hiv, hrec, Nat.ascFactorial_succ, Nat.cast_id,
      show u + v = u + i + (v - i) by omega]
    ring

end MetaMathlibExt
