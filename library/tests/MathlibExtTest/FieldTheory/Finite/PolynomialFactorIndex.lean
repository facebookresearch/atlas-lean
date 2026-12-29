/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.PolynomialFactorIndex
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum

namespace Polynomial.FactorIndexTests

open UniqueFactorizationMonoid

-- In degree four, P(4) counts exactly five profiles. Bound the four coordinates before enumerating.
private theorem partitions_four : Nat.card (Nat.Partition 4) = 5 := by
  obtain ⟨e,_⟩ := exists_partition_equiv_multiplicity_profiles 4
  let I := ↥(Finset.Icc 1 4)
  let D := {d : I → ℕ // ∑ j, j.val * d j = 4}
  let E := {d : I → Fin 5 // ∑ j, j.val * (d j : ℕ) = 4}
  let b (d : D) (i : I) : ℕ := d.val i
  have hb (d : D) (i : I) : b d i < 5 := by
    have hc : i.val * d.val i ≤ ∑ j, j.val * d.val j :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (j.val * d.val j)) (Finset.mem_univ i)
    rw [d.prop] at hc
    exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (Finset.mem_Icc.mp i.prop).1).trans hc)
  let v : D ≃ E := {
    toFun d := ⟨fun i => ⟨b d i, hb d i⟩, d.prop⟩
    invFun d := ⟨fun i => (d.val i : ℕ), d.prop⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr (e.trans v), Nat.card_eq_fintype_card]; decide +kernel

-- At threshold zero the tail is all monic polynomials, so its exact size is qⁿ.
example (K : Type*) [Field K] [Finite K] [DecidableEq K] (n : ℕ) :
    Nat.card {f : K[X] // f.Monic ∧ f.natDegree = n ∧ 0 ≤ n - (radical f).natDegree} =
      Nat.card K ^ n := by
  let e : {f : K[X] // f.Monic ∧ f.natDegree = n ∧ 0 ≤ n - (radical f).natDegree} ≃
      {f : K[X] // f.Monic ∧ f.natDegree = n} := Equiv.subtypeEquivRight (fun _ => by simp)
  rw [Nat.card_congr ((e.trans (monicEquivDegreeLT n)).trans (degreeLTEquiv K n).toEquiv)]
  simp [Nat.card_fun]

-- The general theorem gives 20 for the binary quartic tail at two.
example : Nat.card {f : (ZMod 2)[X] // f.Monic ∧ f.natDegree = 4 ∧
    2 ≤ 4 - (radical f).natDegree} ≤ 20 := by
  refine (natCard_monic_polynomials_factorIndex_ge_le (ZMod 2) 4 2).trans_eq ?_
  rw [partitions_four, Nat.card_zmod]; decide

-- Independent binary-polynomial enumeration. A natural number encodes its coefficient bits.
-- One long-division step cancels the leading bit by XOR with a shifted copy of the divisor.
private def remainder (g : ℕ) : ℕ → ℕ → ℕ
  | 0, f => f
  | fuel + 1, f =>
    if f = 0 ∨ f.log2 < g.log2 then f
    else remainder g fuel (f ^^^ (g * 2 ^ (f.log2 - g.log2)))

private def divides (g f : ℕ) : Bool := remainder g 5 f == 0
private def irred (g : ℕ) : Bool :=
  decide (2 ≤ g) && !(List.range g).any (fun h => decide (2 ≤ h) && divides h g)
private def radDegree (f : ℕ) : ℕ :=
  ∑ g ∈ (Finset.Icc 2 f).filter (fun g => irred g && divides g f), g.log2

-- The monic quartics have bit encodings 16,...,31. Six of them have index at least two.
example : ((Finset.Ico 16 32).filter (fun f => 2 ≤ 4 - radDegree f)).card = 6 := by decide +kernel

end Polynomial.FactorIndexTests
