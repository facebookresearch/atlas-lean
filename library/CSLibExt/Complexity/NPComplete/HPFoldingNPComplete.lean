/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.HPFoldingDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.HPFoldingHardness
import CSLibExt.Complexity.NPComplete.HPFoldingMemNP

/-!
# PROTEIN FOLDING IN THE 2D HP MODEL is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding

/-- **PROTEIN FOLDING IN THE 2D HP MODEL is NP-complete.** The decision problem PROTEIN FOLDING IN
THE HP MODEL in dimension `2`, on bitstrings, belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it.

Source: P. Crescenzi, D. Goldman, C. Papadimitriou, A. Piccolboni, and M. Yannakakis, "On the
complexity of protein folding", Journal of Computational Biology 5 (1998), 423-465,
doi:10.1089/cmb.1998.5.423. -/
public theorem hpFolding2D_npComplete : Cslib.Complexity.NPComplete (hpFoldingDec 2) :=
  Cslib.Complexity.NPComplete.mk hpFolding2D_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_hpFolding2D)

end MetaMathlibExt.Complexity.NPComplete.HPFolding
