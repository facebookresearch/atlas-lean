/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedSubgroup
import Mathlib.GroupTheory.Coset.Basic

/-! # Right cosets on reduced loops -/

namespace MathlibExtTest.GroupTheory.FreeGroup.FixedSubgroup

open _root_.FreeGroup

private def visited {ι : Type} [DecidableEq ι] (H : Subgroup (FreeGroup ι)) :=
  {q : Quotient (QuotientGroup.rightRel H) | ∃ h ∈ H, ∃ i ≤ h.toWord.length,
    Quotient.mk (QuotientGroup.rightRel H) (mk (h.toWord.take i)) = q}

-- On the empty basis the only word and its only prefix are empty.
example : visited (⊥ : Subgroup (FreeGroup Empty)) = {Quotient.mk _ 1} := by
  ext q
  simp [visited, ← one_eq_mk, eq_comm]

-- The loop for the square of a generator visits a coset other than the base coset.
example : let H := Subgroup.zpowers (of false ^ 2)
    (visited H).Finite ∧ Quotient.mk (QuotientGroup.rightRel H) (of false) ∈ visited H ∧
      Quotient.mk (QuotientGroup.rightRel H) (of false) ≠ Quotient.mk _ 1 := by
  intro H
  refine ⟨finite_rightCosets_of_prefixes H, ⟨_, Subgroup.mem_zpowers _, 1, ?_, ?_⟩, ?_⟩
  · simp
  · rw [toWord_of_pow]; rfl
  · intro h
    have hm := QuotientGroup.rightRel_apply.mp (Quotient.exact h.symm)
    rw [inv_one, mul_one] at hm
    obtain ⟨n, hn⟩ := hm
    have he := congrArg (fun w => (lift (fun _ : Bool => Multiplicative.ofAdd (1 : ℤ)) w).toAdd) hn
    simp at he
    omega

end MathlibExtTest.GroupTheory.FreeGroup.FixedSubgroup
