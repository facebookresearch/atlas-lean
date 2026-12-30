/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.NC1SubsetL

open Cslib.Complexity.Classes MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.NC1SubsetL

example {L : DecisionProblem} (h : L ∈ NCK 1) :
    ∃ c, langOf L ∈ Cslib.Turing.MultiTapeTM.DSPACE fun n => c * Nat.log 2 (n + 1) + c :=
  nc1_subset_logspace h

example : NCK 0 ⊆ LogSpace := nck_mono.trans nc1_subset_logspace
