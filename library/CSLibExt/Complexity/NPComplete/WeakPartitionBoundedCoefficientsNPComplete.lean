/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsHardness
import CSLibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficientsMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# WEAK PARTITION WITH BOUNDED COEFFICIENTS is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients

/-- **WEAK PARTITION WITH BOUNDED COEFFICIENTS is NP-complete.** For every natural number `K ≥ 1`,
this decision problem over bitstrings belongs to NP, and every decision problem in NP has a
polynomial-time many-one reduction to it. An instance is a list of positive integers `a₁, …, aₙ`,
and the question is whether there are integers `x₁, …, xₙ`, not all zero, with `|xᵢ| ≤ K` for every
`i` and `x₁a₁ + ⋯ + xₙaₙ = 0`; bitstrings that encode no such instance are rejected.

Source: D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982),
182-195, doi:10.1016/0196-6774(82)90018-9, problem [9] WEAK PARTITION, comment; P. van Emde Boas,
"Another NP-complete partition problem and the complexity of computing short vectors in a lattice",
Report 81-04, Department of Mathematics, University of Amsterdam (1981), Theorem 1 (BOUNDED
HOMOGENEOUS LINEAR EQUATION). -/
public theorem weakPartitionBoundedCoefficients_npComplete (K : ℕ) (hK : 1 ≤ K) :
    Cslib.Complexity.NPComplete (weakPartitionBoundedCoefficientsDec K) :=
  Cslib.Complexity.NPComplete.mk (weakPartitionBoundedCoefficients_mem_NP K)
    (Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      (partitionDec_polyManyOneRed_weakPartitionBoundedCoefficients K hK))

end MetaMathlibExt.Complexity.NPComplete.WeakPartitionBoundedCoefficients
