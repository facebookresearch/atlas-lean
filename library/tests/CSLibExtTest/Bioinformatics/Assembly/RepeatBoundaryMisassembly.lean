/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.RepeatBoundaryMisassembly

/-! # Boundary checks for the repeat splice -/

namespace Cslib.Bioinformatics.Assembly.UnsafeUnitigs

open CompactedDeBruijn (deBruijnAdj inDeg outDeg)
open DeBruijn (spell)
open DeBruijnJunctions (vertices)

private abbrev genome : List (Fin 4) := [0, 1, 2, 2, 1, 0, 3, 1, 2, 2, 1, 3]
private abbrev reads : Finset (ℕ × ℕ) := {(0, 5), (7, 12)}
private abbrev splice : List (List (Fin 4)) := [[0, 1, 2], [1, 2, 2], [2, 2, 1], [2, 1, 3]]

-- The absent boundary windows belong to the full graph, with the indicated edge directions.
example : window genome (6, 9) = [3, 1, 2] ∧ window genome (3, 6) = [2, 1, 0] ∧
    deBruijnAdj (vertices {genome} 3) [3, 1, 2] [1, 2, 2] ∧
    deBruijnAdj (vertices {genome} 3) [2, 2, 1] [2, 1, 0] := by decide

-- Both reads are necessary for this splice. Restoring full coverage destroys its forcedness.
example : ¬IsUnitig (vertices {window genome (0, 5)} 3) splice ∧
    ¬IsUnitig (vertices {window genome (7, 12)} 3) splice ∧
    ¬IsUnitig (vertices {window genome (0, 12)} 3) splice := by decide

-- The measured boundary degrees differ from the full ones, using the actual read windows.
example : inDeg (vertices (reads.image (window genome)) 3) [1, 2, 2] = 1 ∧
    outDeg (vertices (reads.image (window genome)) 3) [2, 2, 1] = 1 ∧
    inDeg (vertices {genome} 3) [1, 2, 2] = 2 ∧
    outDeg (vertices {genome} 3) [2, 2, 1] = 2 := by decide

example : IsUnsafe (sequencedSegments genome reads 3) splice ∧ ¬spell splice <:+: genome := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hu, hm⟩ :=
    repeatBoundaryMisassembly
  exact ⟨hu, hm⟩

end Cslib.Bioinformatics.Assembly.UnsafeUnitigs
