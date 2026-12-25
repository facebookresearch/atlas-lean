/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.KarpLiptonComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLiptonTest

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.KarpLipton

/-- Positive test: `karp_lipton` collapses `PH` to `SigmaK 2` under `NP ⊆ PPoly`, in particular
placing every language of `SigmaK 3` inside `SigmaK 2`. -/
example (h : MetaMathlibExt.ComplexityTheory.NP ⊆ PPoly) : SigmaK 3 ⊆ SigmaK 2 := by
  rw [← karp_lipton h]
  exact Set.subset_iUnion SigmaK 3

/-- Positive test: under `NP ⊆ PPoly`, `PH = SigmaK 2` directly from `karp_lipton`. -/
example (h : MetaMathlibExt.ComplexityTheory.NP ⊆ PPoly) : PH = SigmaK 2 :=
  karp_lipton h

/-- Negative boundary test: `SigmaK 2` is genuinely non-empty (it contains the constant-true
decision problem), so the collapse `PH = SigmaK 2` is not vacuous. -/
example : SigmaK 2 ≠ ∅ := by
  intro h
  have hmem : (fun _ : List Bool => true) ∈ SigmaK 2 := by
    refine ⟨0, fun _ => true, ?_, fun x => ?_⟩
    · have h0 : IsPolyTime (fun _ : List Bool => true) :=
        (PHCollapse.polyConst [true]).comp
          (isPolyTime_dup.comp (isPolyTime_heads fun a _ => a))
      exact PHCollapse.polyFromRaw h0 (fun _ => rfl)
    · simp [AltQuant]
  rw [h] at hmem
  exact hmem

end MetaMathlibExt.Complexity.KeyTheorems.KarpLiptonTest
