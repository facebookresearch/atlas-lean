/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.CyclicAmalgamCenter
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The case `m, n > 1` of the quotient, the exponents `2` and `3`, and the exponent `1`

For `m, n > 1` the center is infinite and cyclic. The group `⟨a, b | a ^ 2 = b ^ 3⟩` is not abelian.
For the exponents `1` and `2` the group is infinite cyclic with generator `b`, and `a ^ 1 = b ^ 2`
does not generate the center.
-/

open Monoid.Coprod Multiplicative PresentedGroup

/- The group `⟨a, b | a ^ m = b ^ n⟩`. -/
local notation "G[" m ", " n "]" =>
  PresentedGroup ({FreeGroup.of false ^ m * (FreeGroup.of true ^ n)⁻¹} : Set (FreeGroup Bool))

/- The homomorphism to `ℤ` that sends `a` to `n` and `b` to `m`. -/
private def toInt (m n : ℕ) : G[m, n] →* Multiplicative ℤ :=
  toGroup (f := fun i => ofAdd (if i then (m : ℤ) else n)) (by simp [← ofAdd_nsmul, mul_comm])

example (m n : ℕ) (_ : 1 < m) (_ : 1 < n) :
    ∃ _ : (Subgroup.zpowers ((.of false : G[m, n]) ^ m)).Normal,
      Nonempty (G[m, n] ⧸ Subgroup.zpowers ((.of false : G[m, n]) ^ m) ≃*
        Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))) := by
  obtain ⟨-, h, e, -⟩ := exists_quotient_mulEquiv_coprod_zmod m n
  exact ⟨h, ⟨e⟩⟩

example (m n : ℕ) (hm : 1 < m) (hn : 1 < n) :
    Infinite (Subgroup.center G[m, n]) ∧ IsCyclic (Subgroup.center G[m, n]) := by
  obtain ⟨-, h, hc⟩ := center_eq_zpowers_of_pow_eq_pow hm hn
  rw [hc]
  exact ⟨infinite_zpowers.mpr h, inferInstance⟩

example : ¬Commute (.of false : G[2, 3]) (.of true) := by
  intro h
  have h1 : (.of false : G[2, 3]) ∈ Subgroup.center G[2, 3] := by
    refine Subgroup.mem_center_iff.mpr fun g => (Subgroup.mem_centralizer_singleton_iff.mp
      (generated_by _ (.centralizer {(.of false : G[2, 3])}) (fun i => ?_) g))
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    cases i
    · rfl
    · exact h.symm
  rw [(center_eq_zpowers_of_pow_eq_pow (by decide) (by decide)).2.2] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg (fun g => (toInt 2 3 g).toAdd) hk
  simp [toInt] at h2
  omega

example : Subgroup.center G[1, 2] ≠ Subgroup.zpowers ((.of false : G[1, 2]) ^ 1) := by
  intro h
  have h1 : (.of true : G[1, 2]) ∈ Subgroup.center G[1, 2] := by
    refine Subgroup.mem_center_iff.mpr fun g => (Subgroup.mem_centralizer_singleton_iff.mp
      (generated_by _ (.centralizer {(.of true : G[1, 2])}) (fun i => ?_) g))
    refine Subgroup.mem_centralizer_singleton_iff.mpr ?_
    cases i
    · rw [← pow_one (.of false : G[1, 2]), (exists_quotient_mulEquiv_coprod_zmod 1 2).1]
      exact (Commute.refl _).pow_left 2
    · rfl
  rw [h] at h1
  obtain ⟨k, hk⟩ := h1
  have h2 := congrArg (fun g => (toInt 1 2 g).toAdd) hk
  simp [toInt] at h2
  omega
