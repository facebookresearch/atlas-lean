/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# EMBEDDING BINARY TREES IN A DEFECTIVE GRID is NP-complete

Source:
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 5 (1984), 147-160,
doi:10.1016/0196-6774(84)90045-2, update to MINIMUM AREA EMBEDDING OF PLANAR GRAPHS
(not read; unverified) (reference:
P. J. Varman and D. S. Fussell, "Realizing fault-tolerant binary trees in VLSI", Proc. 20th Ann.
Allerton Conf. on Communication, Control, and Computing (1982), 1008-1017 (not read; unverified));
D. S. Johnson, "The NP-completeness column: an ongoing guide", J. Algorithms 3 (1982), 89-99,
doi:10.1016/0196-6774(82)90011-6, problem [6] MINIMUM AREA EMBEDDING OF PLANAR GRAPHS (definition
of a grid embedding) (not read; unverified).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbeddingDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding

/-!
# SAT reduces to EMBEDDING BINARY TREES IN A DEFECTIVE GRID

The decision problem in `BinaryTreeDefectiveGridEmbeddingDefs` asks for an injective placement
of a tree whose vertex degrees are all one or three in a rectangular grid. Each edge must follow
a simple path avoiding faulty points and segments. Paths may meet only at images of common
endpoints, and only the ends of each path may be images of tree vertices.

`CSLibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbeddingMemNP` proves membership in NP.
The remaining statement asks for a reduction from SAT, including on malformed bit strings.
-/

/-- **SAT reduces to EMBEDDING BINARY TREES IN A DEFECTIVE GRID.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Johnson, NP-completeness column (1984), update to MINIMUM
AREA EMBEDDING OF PLANAR GRAPHS (Varman and Fussell 1982). -/
public theorem_wanted satDec_polyManyOneRed_binaryTreeDefectiveGridEmbedding :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec binaryTreeDefectiveGridEmbeddingDec

end MetaMathlibExt.Complexity.NPComplete.BinaryTreeDefectiveGridEmbedding
