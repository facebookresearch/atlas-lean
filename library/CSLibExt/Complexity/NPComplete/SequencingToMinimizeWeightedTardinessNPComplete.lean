/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Sequencing to minimize weighted tardiness is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness

/-- The decision problem of bounding total weighted tardiness on one machine belongs to NP.
Every decision problem in NP reduces to it by a polynomial-time many-one reduction.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS5] SEQUENCING TO MINIMIZE WEIGHTED TARDINESS.
E. L. Lawler, "A "pseudopolynomial" algorithm for sequencing jobs to minimize total tardiness",
Annals of Discrete Mathematics 1 (1977), 331-342, doi:10.1016/S0167-5060(08)70742-8.
J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, "Complexity of machine scheduling
problems", Annals of Discrete Mathematics 1 (1977), 343-362, doi:10.1016/S0167-5060(08)70743-X,
Theorem 4(d). -/
public theorem sequencingToMinimizeWeightedTardiness_npComplete :
    Cslib.Complexity.NPComplete sequencingToMinimizeWeightedTardinessDec :=
  Cslib.Complexity.NPComplete.mk sequencingToMinimizeWeightedTardiness_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_sequencingToMinimizeWeightedTardiness)

end MetaMathlibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardiness
