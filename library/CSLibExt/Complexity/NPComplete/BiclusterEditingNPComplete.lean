/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BiclusterEditingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.BiclusterEditingHardness
import CSLibExt.Complexity.NPComplete.BiclusterEditingMemNP

/-!
# BICLUSTER EDITING is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.BiclusterEditing

/-- **BICLUSTER EDITING is NP-complete.** The decision problem on bitstrings belongs to NP, and
every decision problem in NP has a polynomial-time many-one reduction to it.

Source: N. Amit, "The bicluster graph editing problem", M.Sc. thesis, Tel Aviv University
(2004), supervised by R. Shamir (Section 1.4: the definitions of bicluster graphs, bicluster
editing sets and BICLUSTER GRAPH EDITING; Chapter 2, Theorem). -/
public theorem biclusterEditing_npComplete :
    Cslib.Complexity.NPComplete biclusterEditingDec :=
  Cslib.Complexity.NPComplete.mk biclusterEditing_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_biclusterEditing)

end MetaMathlibExt.Complexity.NPComplete.BiclusterEditing
