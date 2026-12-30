/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.StorageTimeSequencingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.StorageTimeSequencingMemNP
import CSLibExt.Complexity.NPComplete.StorageTimeSequencingSatDecPolyManyOneRedStorageTimeSequencing
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# Storage-time sequencing is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing

/-- The decision problem of finding a topological order with weighted storage time at most a
given bound belongs to NP. Every decision problem in NP reduces to it by a polynomial-time
many-one reduction.

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, entry MINIMUM
STORAGE-TIME SEQUENCING (the instance, schedule and storage-time measure).
S. Rao and A. W. Richa, "New approximation techniques for some linear ordering problems", SIAM
Journal on Computing 34(2) (2005), 388-404, doi:10.1137/S0097539702413197 (records minimum
storage-time product as NP-hard).
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [GT43] DIRECTED OPTIMAL LINEAR ARRANGEMENT (the
special case of unit lengths and weights, up to the additive constant `|E|`). -/
public theorem storageTimeSequencing_npComplete :
    Cslib.Complexity.NPComplete storageTimeSequencingDec :=
  Cslib.Complexity.NPComplete.mk storageTimeSequencing_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_storageTimeSequencing)

end MetaMathlibExt.Complexity.NPComplete.StorageTimeSequencing
