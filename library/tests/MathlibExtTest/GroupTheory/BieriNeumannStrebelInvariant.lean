/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BieriNeumannStrebelInvariant

/-!
# Tests for the character sphere and the Bieri–Neumann–Strebel invariant

A group with a single element has an empty character sphere, a nonzero character and its
negative give different points of the sphere, and for the integers with the empty set of
generators the class of the inclusion character lies outside the invariant.
-/

namespace MathlibExt.GroupTheory.BieriNeumannStrebel

/-- A group with a single element has no nonzero character, so its character sphere is empty. -/
example {G : Type*} [Group G] [Subsingleton G] : IsEmpty (CharacterSphere G) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨χ, hχ, -⟩ := CharacterSphere.exists_mk s
  apply hχ
  refine AddMonoidHom.ext fun x => ?_
  have hx : x = 0 := Additive.toMul.injective (Subsingleton.elim _ _)
  rw [hx, map_zero, AddMonoidHom.zero_apply]

/-- For every group, a nonzero character $\chi$ and its negative $-\chi$ define different points
of the character sphere. -/
example {G : Type*} [Group G] (χ : Additive G →+ ℝ) (hχ : χ ≠ 0) :
    CharacterSphere.mk χ hχ ≠ CharacterSphere.mk (-χ) (neg_ne_zero.mpr hχ) := by
  rw [Ne, CharacterSphere.mk_eq_mk_iff]
  rintro ⟨c, hc, h⟩
  apply hχ
  refine AddMonoidHom.ext fun x => ?_
  have hx : -χ x = c * χ x := by
    simpa only [AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, smul_eq_mul] using
      congrArg (fun f : Additive G →+ ℝ => f x) h
  have h1 : (c + 1) * χ x = 0 := by
    rw [add_mul, one_mul, ← hx, neg_add_cancel]
  rw [AddMonoidHom.zero_apply]
  exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt (add_pos hc one_pos))

/-- The inclusion of the integers into the reals, as a character of the integers written
multiplicatively. -/
noncomputable def intCharacter : Additive (Multiplicative ℤ) →+ ℝ :=
  Int.castAddHom ℝ

/-- The inclusion character of the integers is nonzero. -/
lemma intCharacter_ne_zero : intCharacter ≠ 0 := fun h => by
  have h1 : ((1 : ℤ) : ℝ) = 0 :=
    congrArg (fun f : Additive (Multiplicative ℤ) →+ ℝ =>
      f (Additive.ofMul (Multiplicative.ofAdd (1 : ℤ)))) h
  exact one_ne_zero (Int.cast_one (R := ℝ) ▸ h1)

/-- For the integers, written multiplicatively, and the empty set of generators, the Cayley graph
has no edges, so the subgraph induced on the nonnegative integers is not connected and the class
of the inclusion character is not in the Bieri–Neumann–Strebel invariant. -/
example :
    CharacterSphere.mk intCharacter intCharacter_ne_zero ∉
      bnsInvariant (∅ : Set (Multiplicative ℤ)) := by
  rw [mk_mem_bnsInvariant_iff]
  intro hconn
  have hbot : (SimpleGraph.mulCayley (∅ : Set (Multiplicative ℤ))).induce
      {g : Multiplicative ℤ | 0 ≤ intCharacter (Additive.ofMul g)} = ⊥ := by
    ext u v
    simp
  have h0 : Multiplicative.ofAdd (0 : ℤ) ∈
      {g : Multiplicative ℤ | 0 ≤ intCharacter (Additive.ofMul g)} := by
    change (0 : ℝ) ≤ ((0 : ℤ) : ℝ)
    exact le_of_eq Int.cast_zero.symm
  have h1 : Multiplicative.ofAdd (1 : ℤ) ∈
      {g : Multiplicative ℤ | 0 ≤ intCharacter (Additive.ofMul g)} := by
    change (0 : ℝ) ≤ ((1 : ℤ) : ℝ)
    rw [Int.cast_one]
    exact zero_le_one
  have hreach := hconn.preconnected ⟨_, h0⟩ ⟨_, h1⟩
  rw [hbot, SimpleGraph.reachable_bot] at hreach
  have h01 := congrArg (fun x : {g : Multiplicative ℤ | 0 ≤ intCharacter (Additive.ofMul g)} =>
    Multiplicative.toAdd x.1) hreach
  simp at h01

end MathlibExt.GroupTheory.BieriNeumannStrebel
