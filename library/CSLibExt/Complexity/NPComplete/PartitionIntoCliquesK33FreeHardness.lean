/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesK33FreeDefs
import CSLibExt.Complexity.NPComplete.PartitionIntoCliquesCubicPlanarHardness
import MathlibExt.Combinatorics.SimpleGraph.PlanarK33

/-!
# SAT reduces to clique partition on graphs without a subdivision of K₃,₃

On every well-formed cubic planar instance the subdivision test succeeds, so the
reduction for that class also preserves negative answers for this larger class.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free

open MetaMathlibExt.BitstringEncoding

/-- **SAT reduces to PARTITION INTO CLIQUES for K₃,₃-free graphs.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cerioli, Faria, Ferreira, Martinhon, Protti and Reed
(2008); Johnson (1985), Table 1; de Figueiredo, de Melo, Sasaki and Silva (2022), Table 1. -/
public theorem satDec_polyManyOneRed_partitionIntoCliquesK33Free :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec partitionIntoCliquesK33FreeDec := by
  classical
  apply PartitionIntoCliquesCubicPlanar.satDec_polyManyOneRed_of_feasible
  intro i hi
  have hw : WellFormed i := by
    refine ⟨hi.1, ?_⟩
    rintro ⟨a, b, p, hab, _, hp⟩
    exact hi.2.1.not_subdivision_K33 hab p hp
  rw [partitionIntoCliquesK33FreeDec, bitDecode_bitEncode, decide_eq_true_eq,
    and_iff_right hw]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesK33Free
