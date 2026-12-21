/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.SandpileTermination

open MathlibExt.Dynamics.AbelianSandpileWanted

namespace MathlibExtTest.Dynamics.SandpileTermination

-- With just one edge and one chip at the non-sink vertex, the bound is attained.
example : topplingPotential (⊤ : SimpleGraph (Fin 2)) 0 (fun _ => 1) = 1 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hcard : 2 ≤ Fintype.card (Fin 2) := by decide
  have h : IsLegalToppling G 0 hconn hcard (fun _ => 1) (fun _ => 0) := by
    refine ⟨⟨⟨1, by decide⟩, ?_⟩, ?_⟩
    · unfold IsUnstable
      decide
    · funext u
      have hu : u = ⟨1, by decide⟩ := by revert u; decide
      rw [hu]
      rfl
  have heq := IsLegalToppling.potential_eq_sub_one G 0 hconn hcard h
  have hz : topplingPotential G 0 (fun _ => 0) = 0 := by simp [topplingPotential, dotProduct]
  exact sub_eq_zero.mp (heq.symm.trans hz)

-- No legal prefix starting from the empty pile can have positive length.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : ℕ → SandpileConfig s)
    (hc : c 0 = 0) (k : ℕ) (h : ∀ n < k, IsLegalToppling G s hconn hcard (c n) (c (n + 1))) :
    k = 0 := by
  simpa [hc, topplingPotential, dotProduct] using
    (sandpile_finite_termination G s hconn hcard c).1 k h

-- A run which always topples when possible must reach a pile below every degree.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c : ℕ → SandpileConfig s)
    (h : ∀ n, (∃ v, IsUnstable G s (c n) v) → IsLegalToppling G s hconn hcard (c n) (c (n + 1))) :
    ∃ k, ∀ v : {v : V // v ≠ s}, c k v < G.degree v := by
  obtain ⟨k, _, _, hk⟩ := (sandpile_finite_termination G s hconn hcard c).2 (fun n _ => h n)
  exact ⟨k, fun v => lt_of_not_ge (hk v)⟩

end MathlibExtTest.Dynamics.SandpileTermination
