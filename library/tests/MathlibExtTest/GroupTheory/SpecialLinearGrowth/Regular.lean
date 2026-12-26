/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SpecialLinearGrowth.Regular

/-! Test the ordered frame convention on a scalar matrix in dimension one. -/

open MetaMathlibExt.SpecialLinearGrowth Matrix
open scoped MatrixGroups

example {E : Type*} [Field E] : Regular 1 (1 : GL (Fin 1) E) := by
  refine ⟨fun _ => 1, ?_, Function.injective_of_subsingleton _⟩
  change (1 : Matrix (Fin 1) (Fin 1) E) * 1 = 1 * diagonal (fun _ => 1)
  simp
