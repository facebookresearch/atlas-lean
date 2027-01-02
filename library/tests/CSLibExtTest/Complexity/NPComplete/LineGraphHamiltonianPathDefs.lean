/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.LineGraphHamiltonianPathDefs

namespace CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPath

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.HamiltonianPathUndirected
open MetaMathlibExt.Complexity.NPComplete.LineGraphHamiltonianPath

-- Edge positions, not endpoint labels, are the vertices. Only increasing pairs are listed.
private theorem positions :
    toLineGraphInstance (4, [(0, 1), (2, 3), (2, 1)]) = (3, [(0, 2), (1, 2)]) := by decide

-- The line graph can be empty even though its root must have a positive vertex count.
private theorem edgeless :
    lineGraphHamiltonianPathDec (bitEncode ((1, []) : HamiltonianPathUndirectedInstance)) = true := by
  simp only [lineGraphHamiltonianPathDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨by unfold WellFormed; decide, [], by simp, rfl, fun v => Fin.elim0 v, by simp⟩

private theorem disjoint : ¬ HamiltonianPathUndirectedFeasible
    (toLineGraphInstance (4, [(0, 1), (2, 3)])) := by
  rw [show toLineGraphInstance (4, [(0, 1), (2, 3)]) = (2, []) from by decide]
  rintro ⟨p, -, hl, -, hadj⟩
  have h := hadj 0 (by rw [hl]; decide)
  simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

end CSLibExtTest.Complexity.NPComplete.LineGraphHamiltonianPath
