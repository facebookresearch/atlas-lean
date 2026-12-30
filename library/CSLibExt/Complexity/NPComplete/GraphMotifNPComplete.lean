/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GraphMotifDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.GraphMotifHardness
import CSLibExt.Complexity.NPComplete.GraphMotifMemNP

/-!
# GRAPH MOTIF is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphMotif

/-- **GRAPH MOTIF is NP-complete:** the decision problem on bitstrings belongs to NP, and every
decision problem in NP has a polynomial-time many-one reduction to it.

Source: M. R. Fellows, G. Fertin, D. Hermelin and S. Vialette, "Upper and lower bounds for
finding connected motifs in vertex-colored graphs", Journal of Computer and System Sciences 77(4)
(2011), 799-811, doi:10.1016/j.jcss.2010.07.003. V. Lacroix, C. G. Fernandes and M.-F. Sagot,
"Motif search in graphs: application to metabolic networks", IEEE/ACM Transactions on
Computational Biology and Bioinformatics 3(4) (2006), 360-368, doi:10.1109/TCBB.2006.55. -/
public theorem graphMotif_npComplete :
    Cslib.Complexity.NPComplete graphMotifDec :=
  Cslib.Complexity.NPComplete.mk graphMotif_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_graphMotif)

end MetaMathlibExt.Complexity.NPComplete.GraphMotif
