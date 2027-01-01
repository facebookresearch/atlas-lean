/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreeHardness
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness.Completion

/-! Tests of the SAT reduction and the decision on encoded clique partition instances. -/

open MetaMathlibExt.Complexity.NPComplete
open PartitionIntoCliquesK33Free
open MetaMathlibExt.BitstringEncoding

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    ∀ x, Cslib.CookLevin.satDec x = partitionIntoCliquesK33FreeDec (f x) :=
  satDec_polyManyOneRed_partitionIntoCliquesK33Free

-- The complete graph on four vertices admits one block.
open PartitionIntoCliquesCubicPlanar.Hardness in
example : partitionIntoCliquesK33FreeDec (bitEncode yes) = true := by
  classical
  rw [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨yes_spec.1.1, ?_⟩, yes_spec.2⟩
  rintro ⟨a, b, _, hab, _⟩
  have h : Fintype.card (Fin 3 ⊕ Fin 3) ≤ Fintype.card (Fin 4) :=
    Fintype.card_le_of_injective _ hab
  simp at h

-- A zero budget fails the ordinary well-formedness check.
example : partitionIntoCliquesK33FreeDec
    (bitEncode ((1, [], 0) : PartitionIntoCliques.PartitionIntoCliquesInstance)) = false := by
  simp [partitionIntoCliquesK33FreeDec, WellFormed, PartitionIntoCliques.WellFormed]
