/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum
import MathlibExt.RingTheory.Ideal.ColonSequence

-- Modulo 6, the image of 1 is the nonzero class of 2, killed by the projection.
example : let I : Ideal ℤ := Ideal.span {6}
    let J := I.colon ({2} : Set ℤ)
    let K := I ⊔ Ideal.span {2}
    ∃ (f : ℤ ⧸ J →ₗ[ℤ] ℤ ⧸ I) (g : ℤ ⧸ I →ₗ[ℤ] ℤ ⧸ K),
      f (J.mkQ 1) = I.mkQ 2 ∧ I.mkQ 2 ≠ 0 ∧ g (I.mkQ 2) = 0 ∧ g (I.mkQ 1) = K.mkQ 1 := by
  intro I J K
  obtain ⟨f, g, hf, hg, _, hex, _⟩ := ColonSequence.exactSequence I 2
  have h₂ : f (J.mkQ 1) = I.mkQ 2 := by rw [hf, mul_one]
  refine ⟨f, g, h₂, ?_, (hex _).mpr ⟨_, h₂⟩, hg 1⟩
  rw [ne_eq, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
  norm_num

-- The multiplier 2 is itself a zero divisor in this ring. The colon kills 3 but not 1.
example : let I : Ideal (ZMod 6) := ⊥
    let J := I.colon ({2} : Set (ZMod 6))
    J.mkQ 3 = 0 ∧ J.mkQ 1 ≠ 0 := by
  intro I J
  obtain ⟨f, _, hf, _, hinj, _⟩ := ColonSequence.exactSequence I 2
  rw [← hinj.eq_iff, hf, map_zero, ne_eq, ← hinj.eq_iff, hf, map_zero]
  simp only [I, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_bot]
  decide
