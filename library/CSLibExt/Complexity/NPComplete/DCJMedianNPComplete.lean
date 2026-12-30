/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DCJMedianDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.DCJMedian.Hardness
import CSLibExt.Complexity.NPComplete.DCJMedianMemNP

/-!
# DCJ MEDIAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian

/-- **DCJ MEDIAN is NP-complete.** The decision problem DCJ MEDIAN for multichromosomal genomes, on
bitstrings, belongs to NP, and every decision problem in NP has a polynomial-time many-one reduction
to it.

Source: E. Tannier, C. Zheng and D. Sankoff, "Multichromosomal median and halving problems under
different genomic distances", BMC Bioinformatics 10 (2009), 120, doi:10.1186/1471-2105-10-120
(Theorem 5). -/
public theorem dcjMedian_npComplete : Cslib.Complexity.NPComplete dcjMedianDec :=
  Cslib.Complexity.NPComplete.mk dcjMedian_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_dcjMedian)

end MetaMathlibExt.Complexity.NPComplete.DCJMedian
