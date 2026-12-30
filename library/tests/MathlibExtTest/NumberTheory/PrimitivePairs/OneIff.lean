/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimitivePairs.OneIff

open MetaMathlibExt

example (L : Type) [Field L] [Fintype L] (h : Fintype.card L = 11) :
    ∃ x : L, IsPrimitiveRoot x (Fintype.card L - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card L - 1) :=
  mem_primitiveSum_one_iff.mp (by decide : 11 ∉ _) L h

example : ¬∀ (L : Type) [Field L] [Fintype L], Fintype.card L = 121 →
    ∃ x : L, IsPrimitiveRoot x (Fintype.card L - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card L - 1) := by
  rw [← mem_primitiveSum_one_iff]
  decide

-- The statement also includes sizes at which there is no field.
example : ∀ (L : Type) [Field L] [Fintype L], Fintype.card L = 6 →
    ∃ x : L, IsPrimitiveRoot x (Fintype.card L - 1) ∧
      IsPrimitiveRoot (x + x⁻¹) (Fintype.card L - 1) := by
  rw [← mem_primitiveSum_one_iff]
  decide
