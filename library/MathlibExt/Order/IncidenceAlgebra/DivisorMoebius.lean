/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.PNat.Factors
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# The Möbius function of the divisor order

`PNat.factorMultisetEquiv` identifies the positive integers with multisets of primes.
By `PNat.factorMultiset_le_iff`, divisibility corresponds to multiset inclusion. We use the
locally finite order on `Multiset Nat.Primes` to evaluate `IncidenceAlgebra.mu` in this model.

Fixing a lower endpoint and factoring the quotient turns the interval sum of the incidence
Möbius function into a divisor sum. This makes the resulting arithmetic function an inverse
of the constant-one function for Dirichlet convolution.
-/

@[expose] public section

open Finset IncidenceAlgebra
open scoped ArithmeticFunction.zeta

namespace MathlibExt.Order.IncidenceAlgebra.DivisorMoebius

private lemma mu_add_factorMultiset (S : PrimeMultiset) (q : ℕ+) :
    mu ℤ (α := Multiset Nat.Primes) S (S + q.factorMultiset) = ArithmeticFunction.moebius q := by
  let s : Multiset Nat.Primes := S
  let e : ℕ+ ≃ Multiset Nat.Primes := PNat.factorMultisetEquiv
  have hle {m n : ℕ+} : e m ≤ e n ↔ (m : ℕ) ∣ (n : ℕ) :=
    (@PNat.factorMultiset_le_iff m n).trans PNat.dvd_iff
  let f : ArithmeticFunction ℤ :=
    ⟨fun n => if h : 0 < n then mu ℤ s (s + e ⟨n, h⟩) else 0, rfl⟩
  have hf (n : ℕ+) : f n = mu ℤ s (s + e n) := dite_eq_left n.pos
  suffices f * ζ = 1 by
    change mu ℤ s (s + e q) = _
    rw [← hf, left_inv_eq_right_inv this ArithmeticFunction.coe_zeta_mul_moebius]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  lift n to ℕ+ using hn
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply]
  calc
    -- The divisors d of n index the entire interval via d ↦ s + e d.
    _ = ∑ t ∈ Icc s (s + e n), mu ℤ s t := by
      refine sum_bij (fun d hd => s + e ⟨d, Nat.pos_of_mem_divisors hd⟩) ?_ ?_ ?_ ?_
      · intro d hd
        exact mem_Icc.mpr ⟨le_self_add, add_le_add le_rfl (hle.mpr (Nat.mem_divisors.mp hd).1)⟩
      · intro d hd d' hd' h
        exact congrArg PNat.val (e.injective (add_left_cancel h))
      · intro t ht
        obtain ⟨hst, htn⟩ := mem_Icc.mp ht
        obtain ⟨u, rfl⟩ := exists_add_of_le hst
        obtain ⟨d, rfl⟩ := e.surjective u
        exact ⟨d, Nat.mem_divisors.mpr ⟨hle.mp (le_of_add_le_add_left htn), n.ne_zero⟩, rfl⟩
      · intro d hd
        exact hf ⟨d, Nat.pos_of_mem_divisors hd⟩
    _ = _ := by
      rw [sum_Icc_mu_right]
      refine if_congr ?_ rfl rfl
      have h1 : e 1 = 0 := PNat.factorMultiset_one
      rw [PNat.coe_eq_one_iff, ← e.injective.eq_iff, h1, eq_comm (a := s)]
      simp

/-- **Möbius function of the divisor order.** Order the positive integers by divisibility,
representing each by its multiset of prime factors ordered by inclusion. For positive integers
`a` and `b`, the integer-valued incidence Möbius function at `(a, b)` is the classical Möbius
function evaluated at `b / a` if `a ∣ b`, and zero otherwise.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3); G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*,
Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368. -/
theorem mu_of_divisor_order (a b : ℕ+) :
    mu ℤ (α := Multiset Nat.Primes) a.factorMultiset b.factorMultiset =
      if (a : ℕ) ∣ (b : ℕ) then ArithmeticFunction.moebius ((b : ℕ) / (a : ℕ)) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := PNat.dvd_iff.mpr h
    rw [PNat.mul_coe, Nat.mul_div_cancel_left _ a.pos, PNat.factorMultiset_mul]
    exact mu_add_factorMultiset a.factorMultiset q
  · apply apply_eq_zero_of_not_le
    exact mt ((@PNat.factorMultiset_le_iff a b).trans PNat.dvd_iff).mp h

end MathlibExt.Order.IncidenceAlgebra.DivisorMoebius
