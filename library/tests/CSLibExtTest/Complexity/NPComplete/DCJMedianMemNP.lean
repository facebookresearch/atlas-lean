/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DCJMedianMemNP

namespace MetaMathlibExt.Complexity.NPComplete.DCJMedian

example : dcjMedianDec ∈ Cslib.Complexity.NP := dcjMedian_mem_NP

private abbrev emptyInstance : DCJMedianInstance := ([], [], [], [], 0)
private abbrev emptyCert : Cert := ([], [], [], [])

-- No vertices: three empty paths suffice.
example : check (emptyInstance, emptyCert) = true := by decide

-- A step with no change of adjacency is not a DCJ, even with budget to spare.
example : ¬ route ([], [], [], [], 1) [] [] [[]] := by
  intro h
  have hd : IsDCJ (genome ([], [], [], [], 1) []) (genome ([], [], [], [], 1) []) :=
    List.isChain_pair.mp h.1
  rcases hd with ⟨v, _⟩ | ⟨v, _⟩ | ⟨v, _⟩ | ⟨v, _⟩ <;> exact Fin.elim0 v

-- A single cut reaches the edgeless graph; an empty path does not.
private abbrev one : DCJMedianInstance := ([true], [(0, 1)], [], [], 1)

example : route one [(0, 1)] [] [[]] := by
  refine ⟨List.isChain_pair.mpr (.inl ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_, ?_⟩), rfl⟩
  · simp [genome, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]
  · ext x y
    simp [genome, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]
    tauto

example : ¬ route one [(0, 1)] [] [] := by
  intro h
  have e : genome one [(0, 1)] = genome one [] := Option.some.inj h.2
  have adj : (genome one [(0, 1)]).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    simp [genome, Cslib.Complexity.Karp.edgeGraph, Fin.ext_iff]
  rw [e] at adj
  simp [genome, Cslib.Complexity.Karp.edgeGraph] at adj

-- A pair may not occur twice in opposite orientations in an input list.
example : ¬ GenomeList ([true], [], [], [], 1) [(0, 1), (1, 0)] := by
  intro h
  exact (h.2.1 (0, 1) (by simp)).2.2.2 (by simp)

-- One cut on the first path and none on the others: a budget of one move is enough, zero is not.
example : check (one, [], [[]], [], []) = true := by decide

example : check (([true], [(0, 1)], [], [], 0), [], [[]], [], []) = false := by decide

end MetaMathlibExt.Complexity.NPComplete.DCJMedian
