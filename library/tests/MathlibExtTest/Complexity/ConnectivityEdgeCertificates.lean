/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ConnectivityEdgeCertificates

open SimpleGraph SimpleGraph.QueryCertificate

-- Reading all the pairs whose answer is yes is not a negative certificate: completing
-- every unqueried pair gives the complete graph and keeps all the recorded answers.
example {V : Type*} [Nonempty V] {G : SimpleGraph V} (h : ¬G.Connected) : ¬Certifies G G := by
  intro hc
  exact h ((hc ⊤ (by simp)).mp connected_top)

-- The odd-vertex case distinguishes the integer bound (six pairs) from rounding up.
example : (∀ G : SimpleGraph (Fin 5), ∃ Q, Certifies G Q ∧ Nat.card Q.edgeSet ≤ 6) ∧
    ¬ (∀ G : SimpleGraph (Fin 5), ∃ Q, Certifies G Q ∧ Nat.card Q.edgeSet ≤ 5) := by
  have ht := exact_budget (V := Fin 5) (by decide)
  refine ⟨ht.1, fun h ↦ ?_⟩
  exact (by decide : ¬6 ≤ 5) (ht.2 h)

-- Four vertices always need three bits on a positive input, even if nonedges may be queried.
example {G : SimpleGraph (Fin 4)} (h : G.Connected) :
    IsLeast {z | ∃ Q, Certifies G Q ∧ Nat.card Q.edgeSet = z} 3 := connected_minimum h

-- There are no unordered distinct pairs to inspect on a single vertex.
example : ∃ Q : SimpleGraph (Fin 1), Certifies ⊤ Q ∧ Nat.card Q.edgeSet = 0 :=
  (connected_minimum (V := Fin 1) connected_top).1
