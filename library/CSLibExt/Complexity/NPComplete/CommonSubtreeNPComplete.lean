/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CommonSubtreeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CommonSubtreeHardness
import CSLibExt.Complexity.NPComplete.CommonSubtreeMemNP

/-!
# COMMON SUBTREE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CommonSubtree

/-- **COMMON SUBTREE is NP-complete.** The decision problem COMMON SUBTREE on bitstrings belongs to
NP, and every decision problem in NP has a polynomial-time many-one reduction to it.

Sources:
- P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems* (web edition, 2000),
  entry MAXIMUM COMMON SUBTREE.
- T. Akutsu and M. M. Halldórsson, "On the approximation of largest common subtrees and largest
  common point sets", Theoretical Computer Science 233 (2000), 33-50,
  doi:10.1016/S0304-3975(97)00278-8 (conference version: Proc. ISAAC 1994, LNCS 834, 405-413,
  doi:10.1007/3-540-58325-4_205). -/
public theorem commonSubtree_npComplete : Cslib.Complexity.NPComplete commonSubtreeDec :=
  Cslib.Complexity.NPComplete.mk commonSubtree_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_commonSubtree)

end MetaMathlibExt.Complexity.NPComplete.CommonSubtree
