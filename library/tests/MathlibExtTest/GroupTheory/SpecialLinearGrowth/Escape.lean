/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Escape

/-! Check detection at degree zero over the ground field itself. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped Pointwise MatrixGroups

example {k : Type*} [Field k] [Fintype k] [DecidableEq k]
    (A : Finset (SpecialLinearGroup (Fin 2) k)) (symm : A⁻¹ = A) (one : 1 ∈ A)
    (gen : Subgroup.closure (A : Set (SpecialLinearGroup (Fin 2) k)) = ⊤) :
    ∃ U : Finset (SpecialLinearGroup (Fin 2) k), U.card ≤ 1 ∧ U ⊆ A ∧
      Detects paired 0 (fun g : GL (Fin 2) k => g.val.det = 1)
        (fun a : U => liftGL (RingHom.id k) a.val) := by
  simpa [lengthBound] using escape (RingHom.id k) (d := 0) (Fintype.card_pos) symm one gen
