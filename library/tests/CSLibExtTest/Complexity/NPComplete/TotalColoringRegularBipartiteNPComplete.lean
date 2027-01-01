/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartiteNPComplete
import CSLibExt.Complexity.NPComplete.TotalColoringRegularBipartite.Cycles

namespace MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite

open MetaMathlibExt.ComplexityTheory

-- At the smallest admissible degree both row-one and row-two wires are needed.
example : totalColoringRegularBipartiteDec 3 ∈ NP ∧
    ∀ L : DecisionProblem, L ∈ NP →
      Cslib.CookLevin.PolyManyOneRed L (totalColoringRegularBipartiteDec 3) :=
  totalColoringRegularBipartite_npComplete 3 le_rfl

-- Repeated forbidden colors are allowed, even with just one exceptional row.
example : ∃ e : Equiv.Perm (Fin 3), ∀ i, e i ≠ (if i = 0 then 1 else 0) :=
  avoiding_perm (fun i => if i = 0 then 1 else 0) (a := 0) (b := 2) (by decide)

-- Each variable occurs just once in the network for a single fresh edge.
example : ∃ p : Equiv.Perm (Fin 1 × Network.Ix 0), Network.Paint p := by
  obtain ⟨p, _, h⟩ := Network.cycles 0 [(2, 5)] (by simp)
  refine ⟨p, h.mpr ⟨fun x => if x = 2 then 0 else 1, ?_⟩⟩
  simp

end MetaMathlibExt.Complexity.NPComplete.TotalColoringRegularBipartite
