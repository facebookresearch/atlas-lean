/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityHardness
import CSLibExt.Complexity.NPComplete.PointSetEmbeddabilityMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# PLANAR POINT-SET EMBEDDABILITY is NP-complete

## References

- S. Cabello, "Planar embeddability of the vertices of a graph using a fixed point set is
  NP-hard", Journal of Graph Algorithms and Applications 10 (2006), 353-363,
  doi:10.7155/jgaa.00132 (Theorem 1).
-/

namespace MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability

/-- **PLANAR POINT-SET EMBEDDABILITY is NP-complete.** The decision problem belongs to NP, and
every decision problem in NP reduces to it by a polynomial-time many-one reduction. -/
public theorem pointSetEmbeddability_npComplete :
    Cslib.Complexity.NPComplete pointSetEmbeddabilityDec :=
  Cslib.Complexity.NPComplete.mk pointSetEmbeddability_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_pointSetEmbeddability)

end MetaMathlibExt.Complexity.NPComplete.PointSetEmbeddability
