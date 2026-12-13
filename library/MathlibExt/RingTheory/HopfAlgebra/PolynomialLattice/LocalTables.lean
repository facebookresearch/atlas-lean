/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.HopfAlgebra.PolynomialLattice.Coefficients
import Mathlib.Tactic

/-!
# The complete reduced coefficient tables after removing prime-to-p units
-/

public noncomputable section
open Nat
namespace PolynomialLattice
variable (p : Nat.Primes) (s : Nat.Primes → ℕ → Bool)
local notation "K" => ZMod p.val
local notation "D" => denominator s

-- For prime p and n ≠ 0 this scalar is a unit in ZMod p.
def unitPart (p : ℕ) (n : ℕ) : ZMod p := ((n / p ^ n.factorization p : ℕ) : ZMod p)

lemma unitPart_ne {n : ℕ} (hn : 0 < n) : unitPart p n ≠ 0 :=
  fun e => Nat.not_dvd_ordCompl p.property hn.ne' ((ZMod.natCast_eq_zero_iff ..).mp e)

private lemma unit_of_nonzero {a : ℕ} (ha : (a : K) ≠ 0) : unitPart p a = a := by
  unfold unitPart; rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd a p.property).mpr
    (Or.inr fun h => ha ((ZMod.natCast_eq_zero_iff ..).mpr h))]

private lemma unit_mul (a b : ℕ) : unitPart p (a * b) = unitPart p a * unitPart p b := by
  simp [unitPart, Nat.ordCompl_mul]

/-- **In the prime-normalized basis the reduced Hopf tables use only the chosen local bits.**
Rescale the marked generator in degree $n$ by the prime-to-$p$ part of $d_n$. For $i+j=n$ the
product coefficient in this basis is $1$ if no selected level carries and $0$ otherwise. The
coproduct coefficient is the prime-to-$p$ part of $\binom{n}{i}$ modulo $p$ if no unselected
level carries, and $0$ otherwise.

Source: Derived here for the mod-$p$ question posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma local_tables (i j : ℕ) :
    let u := fun n => unitPart p (D n)
    ((productCoeff D i j : K) * (u i * u j) =
      (if chosen p (s p) i j = ∅ then 1 else 0) * u (i + j)) ∧
    ((coproductCoeff D i j : K) * u (i + j) =
      (if chosen p (fun k => !(s p k)) i j = ∅ then unitPart p ((i + j).choose i) else 0) *
        (u i * u j)) := by
  intro u
  have ht := residue_tests i j s p
  constructor
  · by_cases h : chosen p (s p) i j = ∅
    · have e := congrArg (unitPart p) (product_spec (admissible s) i j)
      simpa only [unit_mul, unit_of_nonzero p (ht.1.mpr h), h, ite_true, one_mul] using e
    · simp [h, not_ne_iff.mp (mt ht.1.mp h)]
  · by_cases h : chosen p (fun k => !(s p k)) i j = ∅
    · have e := congrArg (unitPart p) (coproduct_spec (admissible s) i j)
      simpa only [unit_mul, unit_of_nonzero p (ht.2.mpr h), h, ite_true] using e
    · simp [h, not_ne_iff.mp (mt ht.2.mp h)]

lemma detected (j : ℕ) :
    (productCoeff D (p.val ^ j) (p.val ^ (j + 1) - p.val ^ j) : K) ≠ 0 ↔ s p j = false := by
  rw [(residue_tests _ _ s p).1]; cases h : s p j <;> simp [chosen, one_carry p.property, h]

/-- **The vanishing pattern of reduced products distinguishes different local selections.**
For two integral polynomial lattices and a prime $p$, their selected $p$-levels agree exactly
when the nonzero product entries modulo $p$ occur at the same pairs of degrees.

Source: Derived here for the mod-$p$ question posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 16, printed p. 292. -/
lemma same_product_pattern (t : Nat.Primes → ℕ → Bool) : s p = t p ↔ ∀ i j,
    ((productCoeff D i j : K) ≠ 0 ↔ (productCoeff (denominator t) i j : K) ≠ 0) := by
  constructor
  · intro h i j; rw [(residue_tests i j s p).1, (residue_tests i j t p).1, h]
  · intro h; funext j; have e := h (p.val ^ j) (p.val ^ (j + 1) - p.val ^ j)
    rw [detected, detected] at e; cases hs : s p j <;> cases ht : t p j <;> simp_all

end PolynomialLattice
