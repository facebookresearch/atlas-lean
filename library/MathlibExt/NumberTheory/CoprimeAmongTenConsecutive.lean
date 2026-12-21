/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

/-!
# A coprime term in ten consecutive integers

## References

* A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set 7](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset7sol/),
  MIT OpenCourseWare, Spring 2012, problem 2, p. 1.
-/

namespace Nat

/-- **A coprime term among ten consecutive integers.** Every interval of ten positive integers
contains an integer relatively prime to the product of all the others. Positivity of $n$ follows
the source; the proof does not use it, and the statement also holds for $n = 0$.

Source: A. Kumar, [*18.781 Theory of Numbers*, solutions to Problem Set
7](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_pset7sol/),
MIT OCW, Spring 2012, problem 2, p. 1. The proof takes the source's first step (a prime dividing
two of the terms divides their difference, so it is 2, 3, 5 or 7) and replaces its count of the
bad terms with a check of the residue classes modulo $210$. -/
public theorem exists_coprime_prod_ten_consecutive (n : ℕ) (_hn : 0 < n) :
    ∃ x ∈ Finset.Icc n (n + 9), x.Coprime (∏ y ∈ (Finset.Icc n (n + 9)).erase x, y) := by
  have table : ∀ r : Fin 210, ∃ i : Fin 10, (r.val + i.val).Coprime 210 := by decide +kernel
  obtain ⟨i, hi⟩ := table ⟨n % 210, Nat.mod_lt _ (by decide)⟩
  change (n % 210 + i.val).Coprime 210 at hi
  have hgood : (n + i.val).Coprime 210 := by
    change (n + i.val).gcd 210 = 1
    rw [show n + i.val = (n % 210 + i.val) + 210 * (n / 210) by omega, gcd_add_mul_left_left]
    exact hi
  have ix := i.isLt
  refine ⟨n + i.val, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.Coprime.prod_right ?_⟩
  intro y hy
  obtain ⟨hne,hy'⟩ := Finset.mem_erase.mp hy
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hy'
  by_contra H
  obtain ⟨p,hp,hpx,hpy⟩ := Nat.Prime.not_coprime_iff_dvd.mp H
  have hb : p ≤ 9 := by
    rcases lt_or_gt_of_ne hne with h | h
    · have := Nat.le_of_dvd (by omega : 0 < n + i.val - y) (Nat.dvd_sub hpx hpy); omega
    · have := Nat.le_of_dvd (by omega : 0 < y - (n + i.val)) (Nat.dvd_sub hpy hpx); omega
  have hd : p ∣ 210 := by interval_cases p <;> revert hp <;> decide +kernel
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hpx,hd⟩) hgood

end Nat
