/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets.Extend
public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Gadgets.Sound

/-!
# Admissible colourings of the formula graph

For a formula whose clauses have at most three literals, the formula graph has an admissible
colouring exactly when the formula is satisfiable.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition

open Cslib.Logic.LegacyPL

/-- For clauses of length at most three, admissibility is equivalent to satisfiability. -/
theorem admissible_Bphi_iff (φ : CNF) (hφ : Cslib.Complexity.Karp.is3 φ = true) :
    Admissible (Bphi φ) (guardedPhi φ) ↔ CNFSat φ :=
  ⟨cnfSat_of_admissible φ, admissible_of_cnfSat φ hφ⟩

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition
