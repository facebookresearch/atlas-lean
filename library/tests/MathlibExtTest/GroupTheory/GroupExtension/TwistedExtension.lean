/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupExtension.TwistedExtension
import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Ring.Units

/-! Tests of the coordinate section and a nonzero identity shift. -/

open Multiplicative TwistedExtension

-- With zero twist the coordinate section preserves multiplication.
example {A Q : Type*} [AddCommGroup A] [Group Q] [DistribMulAction Q A] :
    ∃ g : Group (A × Q), letI := g
      ∃ E : GroupExtension (Multiplicative A) (A × Q) Q,
        (∀ q, E.rightHom (0, q) = q) ∧ ∀ q r : Q, ((0 : A), q) * (0, r) = (0, q * r) := by
  obtain ⟨g, _, hmul, E, _, hp, _⟩ := build (fun _ _ : Q ↦ (0 : A)) (by simp)
  refine ⟨g, E, fun q ↦ hp (0, q), fun q r ↦ ?_⟩
  rw [hmul]
  simp

-- Use the fields of g explicitly: the ordinary product also has a one and a multiplication.
-- For c(q,r) = q • 1, the lift (0,-1) squares to the shifted identity and negates the kernel.
example :
    ∃ g : Group (ℤ × ℤˣ), letI := g
      g.one = (-1, 1) ∧ g.mul (0, -1) (0, -1) = g.one ∧
      ∃ E : GroupExtension (Multiplicative ℤ) (ℤ × ℤˣ) ℤˣ,
        E.inl (ofAdd 1) = (0, 1) ∧ E.rightHom (0, -1) = -1 ∧
        ∀ a, E.conjAct (0, -1) (ofAdd a) = ofAdd (-a) := by
  obtain ⟨g, hone, hmul, E, hi, hp, hact⟩ := build (fun q _ : ℤˣ ↦ q • (1 : ℤ)) (by
    intro q r s
    rw [mul_smul, add_comm])
  have h : g.one = (-1, 1) := hone.trans (by simp)
  refine ⟨g, h, ?_, E, ?_, hp (0, -1), fun a ↦ ?_⟩
  · rw [h]
    exact (hmul (0, -1) (0, -1)).trans (by simp [Units.smul_def])
  · simpa using hi 1
  · simpa [Units.smul_def] using hact (0, -1) a
