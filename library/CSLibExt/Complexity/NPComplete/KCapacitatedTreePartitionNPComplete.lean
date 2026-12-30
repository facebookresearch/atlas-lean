/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionDefs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartition
import CSLibExt.Complexity.NPComplete.KCapacitatedTreePartitionMemNP

/-!
# k-CAPACITATED TREE PARTITION is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition

/-- **k-CAPACITATED TREE PARTITION is NP-complete.** The instance includes the minimum tree size
`k > 0` and a positive bound on the total weight of the spanning forest. The decision problem on
bitstrings belongs to NP, and every decision problem in NP has a polynomial-time many-one
reduction to it.

Source: Crescenzi and Kann, MINIMUM K-CAPACITATED TREE PARTITION; Imielińska, Kalantari and
Khachiyan (1993), as recorded by Goemans and Williamson (1995). -/
public theorem kCapacitatedTreePartition_npComplete :
    Cslib.Complexity.NPComplete kCapacitatedTreePartitionDec :=
  Cslib.Complexity.NPComplete.mk kCapacitatedTreePartition_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_kCapacitatedTreePartition)

end MetaMathlibExt.Complexity.NPComplete.KCapacitatedTreePartition
