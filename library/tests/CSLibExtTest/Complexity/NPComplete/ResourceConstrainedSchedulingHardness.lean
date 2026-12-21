/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingHardness
import CSLibExt.Computability.Complexity.DenseToBinary

/-!
# Tests for SAT reducing to RESOURCE CONSTRAINED SCHEDULING

Distinguish the empty conjunction from a conjunction with an empty clause, and check that
one and the same polynomial-time reduction also rejects a truncated code.
-/

namespace CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingHardness

open Cslib.CookLevin Cslib.Complexity.DenseSAT.ToBinary
open MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedScheduling

example : ∃ f : List Bool → List Bool, Cslib.Complexity.IsPolyTime f ∧
    resourceConstrainedSchedulingDec (f (encodeCNF [])) = true ∧
    resourceConstrainedSchedulingDec (f (encodeCNF [[]])) = false ∧
    resourceConstrainedSchedulingDec (f [true]) = false := by
  obtain ⟨f, hp, hf⟩ := satDec_polyManyOneRed_resourceConstrainedScheduling
  refine ⟨f, hp, ?_⟩
  rw [← hf, ← hf, ← hf, satDec_encodeCNF, Bool.eq_false_iff, ne_eq, satDec_encodeCNF]
  refine ⟨⟨fun _ => false, by simp⟩, ?_, satDec_of_decodeCNF_eq_none (by decide)⟩
  rintro ⟨v, hv⟩
  simpa using hv [] (by simp)

end CSLibExtTest.Complexity.NPComplete.ResourceConstrainedSchedulingHardness
