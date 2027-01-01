/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.SingleCut
public import CSLibExt.Computability.Complexity.Classes

/-!
# Complexity of counting single-cut scenarios and medians

Both problems use `decodeGenomes`: a unary gene count and a list of adjacency lists with binary
indices, encoded with `MetaMathlibExt.BitstringEncoding`. Genes are distinct and directed, and
chromosomes may be linear or circular.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.SingleCut

open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding (bitEncode)

/-- **Pairwise Rearrangement in SCaJ.** Counting minimum-length sequences of cuts, joins and
cut-joins taking the first of two genomes on the same genes to the second is in $\#\mathsf{P}$
and is complete for that class under polynomial-time Turing reductions. The input encodes a
unary gene count and two adjacency lists with binary endpoints (`decodeGenomes`). The count
is zero on invalid inputs.

Source: ATLAS, *Counting complexity of single-cut genome rearrangement scenarios and medians*,
Theorem, item 1. The page credits Bailey et al. (2023), §1,
Theorems 1.1 and 1.3 (not read; unverified). -/
public theorem_wanted pairwiseRearrangement_sharpPComplete :
    SharpPComplete pairwiseRearrangement

/-- **Counting medians in SCoJ.** For a list of at least three genomes on the same genes, the
number of distinct genomes minimizing the sum of distances from the inputs, using only cuts and
joins, is computable in deterministic logarithmic work space ($\mathsf{FL}$). The input encodes
a unary gene count and a list of adjacency lists with binary endpoints (`decodeGenomes`). The
output is binary, least significant bit first, with zero encoded by the empty word. Invalid
inputs and lists shorter than three give zero.

Source: ATLAS, *Counting complexity of single-cut genome rearrangement scenarios and medians*,
Theorem, item 2. The page credits Bailey et al. (2023), §1,
Theorems 1.1 and 1.3 (not read; unverified). -/
public theorem_wanted countMedians_logSpaceComputable :
    LogSpaceComputable (fun x => bitEncode (countMedians x))

end Cslib.Bioinformatics.Rearrangement.SingleCut
