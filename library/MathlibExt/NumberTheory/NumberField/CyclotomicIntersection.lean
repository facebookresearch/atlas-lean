/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.Linarith

/-!
# Intersections of rational cyclotomic fields

The degree of an intersection is at most the product of the two degrees divided by the
degree of the compositum. For rational cyclotomic fields the lower bound supplied by the
gcd-level field meets this upper bound.

## References

* K. Conrad, *Cyclotomic extensions*, Theorem 3.4, pp. 6–7,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>.
-/

namespace CyclotomicField

open IntermediateField Module

private lemma phi_identity (m n : ℕ) (hm : m ≠ 0) :
    (m.gcd n).totient * (m.lcm n).totient = m.totient * n.totient := by
  have h := Nat.totient_gcd_mul_totient_mul (m.gcd n) (m.lcm n)
  have hd : m.gcd n ∣ m.lcm n := (Nat.gcd_dvd_left m n).trans (Nat.dvd_lcm_left m n)
  rw [Nat.gcd_eq_left hd, Nat.gcd_mul_lcm, Nat.totient_gcd_mul_totient_mul] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)) h.symm

private lemma tower {k L : Type*} [Field k] [Field L] [Algebra k L]
    (I : IntermediateField k L) (F : IntermediateField I L) :
    finrank k I * finrank I F = finrank k (F.restrictScalars k) :=
  Module.finrank_mul_finrank k I F

private lemma rank_bound {k L : Type*} [Field k] [Field L] [Algebra k L]
    (A B : IntermediateField k L) [FiniteDimensional k A] [FiniteDimensional k B]
    [FiniteDimensional k ↥(A ⊔ B)] :
    finrank k ↥(A ⊓ B) * finrank k ↥(A ⊔ B) ≤ finrank k A * finrank k B := by
  let I := A ⊓ B
  let A' := extendScalars (show I ≤ A from inf_le_left)
  let B' := extendScalars (show I ≤ B from inf_le_right)
  have hi : FiniteDimensional k I := FiniteDimensional.of_injective
    (IntermediateField.inclusion (show I ≤ A from inf_le_left)).toLinearMap
    (IntermediateField.inclusion (show I ≤ A from inf_le_left)).injective
  have hA := tower I A'
  have hB := tower I B'
  have hS := tower I (A' ⊔ B' : IntermediateField I L)
  change finrank k I * finrank I A' = finrank k A at hA
  change finrank k I * finrank I B' = finrank k B at hB
  have he : A' ⊔ B' = extendScalars (show I ≤ A ⊔ B from inf_le_left.trans le_sup_left) :=
    extendScalars_sup _ _
  rw [he] at hS
  change finrank k I * _ = finrank k ↥(A ⊔ B) at hS
  have hu := finrank_sup_le A' B'; rw [he] at hu
  change finrank k I * _ ≤ _
  rw [← hA, ← hB, ← hS]
  calc
    _ ≤ finrank k I * (finrank k I * (finrank I A' * finrank I B')) := by gcongr
    _ = _ := by ring

/-- **Cyclotomic intersection formula over the rationals.** In a common ambient field,
the intersection of the levels $m$ and $n$ is the cyclotomic field of level $\gcd(m,n)$.

Source: K. Conrad, *Cyclotomic extensions*, Theorem 3.4, pp. 6–7,
<https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>. -/
public theorem inf_eq_gcd_level {L : Type*} [Field L] [CharZero L] (m n : ℕ)
    [NeZero m] [NeZero n] (A B D : IntermediateField ℚ L)
    [IsCyclotomicExtension {m} ℚ A] [IsCyclotomicExtension {n} ℚ B]
    [IsCyclotomicExtension {m.gcd n} ℚ D] : A ⊓ B = D := by
  have : NeZero (m.lcm n) := ⟨Nat.lcm_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  have : NeZero (m.gcd n) := ⟨(Nat.gcd_pos_of_pos_left n (NeZero.pos m)).ne'⟩
  have : IsCyclotomicExtension {m.lcm n} ℚ ↥(A ⊔ B) := isCyclotomicExtension_lcm_sup ℚ L m n A B
  have := IsCyclotomicExtension.finite_of_singleton m ℚ A
  have := IsCyclotomicExtension.finite_of_singleton n ℚ B
  have := IsCyclotomicExtension.finite_of_singleton (m.lcm n) ℚ ↥(A ⊔ B)
  have hle : D ≤ A ⊓ B := le_inf
    (isCyclotomicExtension_le_of_dvd ℚ L _ _ D A (Nat.gcd_dvd_left m n))
    (isCyclotomicExtension_le_of_dvd ℚ L _ _ D B (Nat.gcd_dvd_right m n))
  have hb := rank_bound A B
  rw [IsCyclotomicExtension.Rat.finrank m A, IsCyclotomicExtension.Rat.finrank n B,
    IsCyclotomicExtension.Rat.finrank (m.lcm n) ↥(A ⊔ B), ← phi_identity m n (NeZero.ne m)] at hb
  symm; apply eq_of_le_of_finrank_le hle
  rw [IsCyclotomicExtension.Rat.finrank (m.gcd n) D]
  exact Nat.le_of_mul_le_mul_right hb (Nat.totient_pos.mpr (NeZero.pos _))

end CyclotomicField
