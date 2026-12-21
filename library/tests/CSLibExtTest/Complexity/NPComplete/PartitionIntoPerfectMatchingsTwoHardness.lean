/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwoHardness
import CSLibExt.Computability.Complexity.DenseToBinary

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open PartitionIntoPerfectMatchings (PartitionIntoPerfectMatchingsFeasible)

-- Repeated and reversed edges can be present in a 3-COLOR input. Each occurrence gets
-- fresh test vertices, so the output is simple and the two endpoints can still be colored.
example :
    let g := target 2 [(0, 1), (0, 1), (1, 0)]
    Good g.1 g.2.1 ∧ PartitionIntoPerfectMatchingsFeasible g := by
  obtain ⟨hg, hf⟩ := target_spec 2 [(0, 1), (0, 1), (1, 0)] (by decide)
  refine ⟨hg, hf.mpr ⟨fun v => if v = 0 then 0 else 1, ?_⟩⟩
  simp [Cslib.Complexity.Karp.ColProper]

-- The same polynomial-time map accepts the empty conjunction, rejects an empty clause,
-- and sends every unparsable input to a no-instance.
example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    partitionIntoPerfectMatchingsTwoDec (f (encodeCNF [])) = true ∧
    partitionIntoPerfectMatchingsTwoDec (f (encodeCNF [[]])) = false ∧
    ∀ x, decodeCNF x = none → partitionIntoPerfectMatchingsTwoDec (f x) = false := by
  obtain ⟨f, hp, h⟩ := satDec_polyManyOneRed_partitionIntoPerfectMatchingsTwo
  refine ⟨f, hp, ?_, ?_, fun x hx => (h x).symm.trans (satDec_of_decodeCNF_eq_none hx)⟩
  · rw [← h, satDec_encodeCNF]
    exact ⟨fun _ => false, by simp⟩
  · rw [← h, ← Bool.not_eq_true, satDec_encodeCNF]
    rintro ⟨v, hv⟩
    obtain ⟨_, _, he, _⟩ := hv [] (by simp)
    exact List.not_mem_nil he

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsTwo
