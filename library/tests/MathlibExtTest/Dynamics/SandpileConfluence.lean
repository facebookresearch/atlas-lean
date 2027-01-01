/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Dynamics.SandpileConfluence

open MathlibExt.Dynamics.AbelianSandpileWanted

namespace MathlibExtTest.Dynamics.SandpileConfluence

-- A stable starting pile admits no nonempty legal run to a stable pile.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) (c d : SandpileConfig s)
    (xs : List {v : V // v ≠ s}) (h : TopplingRun G s hconn hcard c xs d)
    (hc : ∀ v, ¬ IsUnstable G s c v) (hd : ∀ v, ¬ IsUnstable G s d v) : xs = [] ∧ d = c := by
  obtain ⟨_, runs, _⟩ := sandpile_abelian_confluence_and_odometer G s hconn hcard
  obtain ⟨_, _, _, unique, _⟩ := runs c
  obtain ⟨h₀, _, l₀⟩ := unique [] c .nil hc
  obtain ⟨h₁, _, l₁⟩ := unique xs d h hd
  exact ⟨List.length_eq_zero_iff.mp (l₁.symm.trans l₀), h₁.symm.trans h₀⟩

-- On a single edge both chips at the non-sink vertex disappear in two successive firings.
example : TopplingRun (⊤ : SimpleGraph (Fin 2)) 0 SimpleGraph.connected_top (by decide)
    (fun _ => 2) [⟨1, by decide⟩, ⟨1, by decide⟩] (fun _ => 0) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let v : {i : Fin 2 // i ≠ 0} := ⟨1, by decide⟩
  have start : TopplingRun G 0 SimpleGraph.connected_top (by decide) (fun _ => 2) []
      (fun _ => 2) := .nil
  have first := start.snoc ⟨v, by change 1 ≤ 2; decide⟩
  have second := first.snoc ⟨v, by change 1 ≤ 1; decide⟩
  convert second using 1
  · rfl
  funext i
  have hi : i = ⟨1, by decide⟩ := by revert i; decide
  rw [hi]
  rfl

end MathlibExtTest.Dynamics.SandpileConfluence
