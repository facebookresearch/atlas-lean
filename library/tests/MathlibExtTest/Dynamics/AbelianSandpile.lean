/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Dynamics.AbelianSandpile

open MathlibExt.Dynamics.AbelianSandpileWanted

namespace MathlibExtTest.Dynamics.AbelianSandpile

#check @abelianSandpile

-- Toppling an unstable vertex removes exactly its degree from its own pile.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : SandpileConfig s)
    (v : { w : { v : V // v ≠ s } // IsUnstable G s c w }) :
    ((abelianSandpile G s hconn hcard).1 c v v.1 : ℤ) = c v.1 - G.degree (v.1 : V) := by
  rw [(abelianSandpile G s hconn hcard).2]
  obtain ⟨⟨v, hv⟩, _⟩ := v
  simp [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.reducedLaplacian,
    MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.laplacianInt]

-- A neighbour of the toppled vertex gains one chip.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : SandpileConfig s)
    (v : { w : { v : V // v ≠ s } // IsUnstable G s c w }) (u : { v : V // v ≠ s })
    (hadj : G.Adj (v.1 : V) u) :
    ((abelianSandpile G s hconn hcard).1 c v u : ℤ) = c u + 1 := by
  rw [(abelianSandpile G s hconn hcard).2]
  obtain ⟨⟨v, hv⟩, _⟩ := v
  obtain ⟨u, hu⟩ := u
  have hne : v ≠ u := G.ne_of_adj hadj
  simp [MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.reducedLaplacian,
    MathlibExt.Combinatorics.SimpleGraph.MatrixTreeWanted.laplacianInt, hne, hadj]

end MathlibExtTest.Dynamics.AbelianSandpile
