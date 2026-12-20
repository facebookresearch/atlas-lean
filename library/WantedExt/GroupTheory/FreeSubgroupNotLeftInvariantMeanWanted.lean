/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.LeftInvariantMean

/-!
# Left-invariant means and free subgroups of rank two
-/

namespace MetaMathlibExt

/-- If a group $G$ has a subgroup isomorphic to the free group on two generators, then there is
no positive real linear functional on the bounded real functions on $G$ that sends the constant
function $1$ to $1$ and is invariant under all left translations.

Source: [Clara Löh, *Group Cohomology*, lecture notes, Universität Regensburg, summer semester
2019, version of July 30, 2019 (Outlook 2.1.17)][loeh2019groupcohomology] (not read; unverified). -/
theorem_wanted not_nonempty_leftInvariantMean_of_free_subgroup_rank_two {G : Type*} [Group G] :
    (∃ H : Subgroup G, Nonempty (H ≃* FreeGroup (Fin 2))) → ¬ Nonempty (LeftInvariantMean G)

end MetaMathlibExt
