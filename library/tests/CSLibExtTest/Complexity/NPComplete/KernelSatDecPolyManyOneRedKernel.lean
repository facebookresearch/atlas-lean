/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.KernelSatDecPolyManyOneRedKernel
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Boundary cases for SAT to KERNEL

One reduction must distinguish the empty conjunction, a conjunction containing an empty clause,
and an empty bit string (which does not encode a formula).
-/

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.Kernel

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    kernelDec (f (encodeCNF [])) = true ∧ kernelDec (f (encodeCNF [[]])) = false ∧
    kernelDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := satDec_polyManyOneRed_kernel
  refine ⟨f, hf, ?_⟩
  rw [← h, ← h, ← h, satDec_encodeCNF, Bool.eq_false_iff, Ne, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none rfl⟩
  rintro ⟨σ, hσ⟩
  simpa using hσ [] (by simp)
