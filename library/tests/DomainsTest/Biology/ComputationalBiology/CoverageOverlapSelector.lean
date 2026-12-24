/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.CoverageOverlapSelector
meta import Domains.Biology.ComputationalBiology.CoverageOverlapSelector
import Mathlib.Data.Fin.VecNotation

/-! # Synthetic circular read selections for the overlap-walk construction -/

namespace DomainsTest.Biology.ComputationalBiology.CoverageOverlapSelector

open Domains.Biology.ComputationalBiology.CoveragePreservingAssemblyGraphs.WindowSelection

private def z : List ℕ := [0, 1, 2, 3]

private def ties : Fin 4 → List ℕ :=
  ![[0, 1, 2, 3, 0], [0, 1, 2], [0, 1, 2], [1, 2, 3]]

-- Same onset: lesser exclusive end wins; when both keys tie, read index resolves it.
#guard select ties z 3 1 0 == some ⟨0, 1⟩
#guard select ties z 3 1 1 == some ⟨1, 3⟩
#guard select ties z 3 1 2 == none
#guard select ties z 3 1 3 == some ⟨4, 1⟩
#guard select ties z 3 1 7 == some ⟨8, 1⟩
#guard selectWindows ties z 3 1 == none
#guard run ties z 3 1 == none

-- Earlier onset outranks shorter length and smaller read index.
private def inStartOrder : Fin 2 → List ℕ := ![[1, 2, 3], [0, 1, 2, 3, 0]]

#guard select inStartOrder z 3 1 0 == some ⟨0, 1⟩
#guard select inStartOrder z 3 3 0 == none

private def shortFirst : Fin 2 → List ℕ := ![[0, 1], [1, 2, 3, 0]]

#guard select shortFirst z 3 1 0 == some ⟨1, 1⟩

private def evenCover : Fin 2 → List ℕ := ![[0, 1, 2], [2, 3, 0]]

#guard selectWindows evenCover z 3 1 == some [⟨0, 0⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨4, 0⟩]
#guard run evenCover z 3 1 == some (.short ⟨0, 0⟩ [⟨2, 1⟩] ⟨4, 0⟩)

-- The longest selected read is in window 1, not the first window. Rotation advances past
-- the origin once; repeated matches at unwrapped position 4 give only one retained entry.
private def rotatedCover : Fin 2 → List ℕ := ![[0, 1, 2], [2, 3, 0, 1]]

#guard longestIndex rotatedCover [⟨0, 0⟩, ⟨2, 1⟩, ⟨2, 1⟩] == some 1
#guard rotatedTail ([⟨0, 0⟩, ⟨2, 1⟩, ⟨2, 1⟩, ⟨4, 0⟩] : List (Occurrence 2)) 1 4 ==
  [⟨2, 1⟩, ⟨4, 0⟩, ⟨4, 0⟩]
#guard run rotatedCover z 3 1 == some (.short ⟨2, 1⟩ [⟨4, 0⟩] ⟨6, 1⟩)

-- Equal starts and equal ends do not advance. Stop rather than stepping onto the closing copy.
private def scanReads : Fin 3 → List ℕ := ![List.replicate 6 0, List.replicate 5 0,
  List.replicate 7 0]

#guard greedy scanReads 7 ⟨0, 0⟩ [⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨3, 1⟩, ⟨7, 1⟩, ⟨5, 2⟩] ==
  [⟨2, 1⟩, ⟨3, 1⟩]

-- At the exact long-read boundary the overlap is positive and is a proper self-overlap.
private def longCover : Fin 2 → List ℕ := ![[0, 1, 2, 3, 0], [2, 3, 0]]

#guard run longCover z 3 1 == some (.long ⟨0, 0⟩ 1)
#guard (longCover 0).drop z.length == (longCover 0).take 1
#guard (longCover 0).length - 1 == z.length
#guard run longCover z 3 0 == none
#guard run longCover z 3 3 == none
#guard run longCover [] 3 1 == none
#guard selectWindows longCover [] 3 1 == some []
#guard run (n := 0) Fin.elim0 z 3 1 == none

end DomainsTest.Biology.ComputationalBiology.CoverageOverlapSelector
