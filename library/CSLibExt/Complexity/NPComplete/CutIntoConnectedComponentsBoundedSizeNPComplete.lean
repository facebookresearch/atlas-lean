/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeHardness
import CSLibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSizeMemNP

/-!
# CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize

/-- **CUT INTO CONNECTED COMPONENTS OF BOUNDED SIZE is NP-complete.** The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982),
182-195, doi:10.1016/0196-6774(82)90018-9, problem [6] CUT INTO CONNECTED COMPONENTS OF BOUNDED
SIZE (reference: A. M. Frieze, "On equitably partitioning a connected graph into connected
subgraphs", technical report; transformation from 3DM). M. E. Dyer and A. M. Frieze, "On the
complexity of partitioning graphs into connected subgraphs", Discrete Applied Mathematics 10
(1985), 139-153, doi:10.1016/0166-218X(85)90008-3, Theorem 2.2. -/
public theorem cutIntoConnectedComponentsBoundedSize_npComplete :
    Cslib.Complexity.NPComplete cutIntoConnectedComponentsBoundedSizeDec :=
  Cslib.Complexity.NPComplete.mk cutIntoConnectedComponentsBoundedSize_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_cutIntoConnectedComponentsBoundedSize)

end MetaMathlibExt.Complexity.NPComplete.CutIntoConnectedComponentsBoundedSize
