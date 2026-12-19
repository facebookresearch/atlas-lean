/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CNF.ResolutionWidth

/-!
# Line counts for input clauses and resolvents in tree-like derivations

These equations let clients count lines without unfolding `CNF.ResolutionTree.proofSize`.
-/

public section

namespace Cslib.Logic.LegacyPL.CNF.ResolutionTree

variable {F : CNF} {C D : CNFClause}

/-- **Size of an input leaf.** A derivation consisting of one input clause has one node. -/
@[simp]
theorem proofSize_ax (h : C ∈ F) : (ax h).proofSize = 1 := rfl

/-- **Size of a resolution node.** The node count of a resolution inference is the sum of the
node counts of its two subtrees plus one. -/
@[simp]
theorem proofSize_resolve (x : Nat) (r : F.ResolutionTree C) (t : F.ResolutionTree D)
    (hC : (x, true) ∈ C) (hD : (x, false) ∈ D) :
    (resolve x r t hC hD).proofSize = r.proofSize + t.proofSize + 1 := rfl

end Cslib.Logic.LegacyPL.CNF.ResolutionTree
