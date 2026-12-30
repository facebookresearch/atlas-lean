/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PSubsetBPP
import CSLibExt.Computability.Complexity.BoolClosure

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory

-- A deterministic decider for the conjunction of two problems in P gives a problem in BPP.
example {L₁ L₂ : DecisionProblem} (h₁ : L₁ ∈ P) (h₂ : L₂ ∈ P) : L₁ ⊓ L₂ ∈ BPP :=
  p_subset_bpp (inf_mem_P h₁ h₂)

-- The constant decider accepts with probability one, using no coins.
example : (fun _ : List Bool => true) ∈ BPP :=
  p_subset_bpp (isPolyTime_dup.comp (isPolyTime_heads fun _ _ => true))
