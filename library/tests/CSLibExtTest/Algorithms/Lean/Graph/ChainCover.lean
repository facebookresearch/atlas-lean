/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.ChainCover
import Mathlib.Logic.Equiv.Fin.Basic

namespace Cslib.Algorithms.Lean.ChainCover

open BipartiteMatching Finset MathlibExt.Combinatorics.Order.DilworthWanted

example : mergedChains (Equiv.refl (Fin 0)) ∅ = ∅ := by simp [mergedChains]
example : uncovered (Equiv.refl (Fin 0)) ∅ = ∅ := by simp [uncovered]

-- With one edge take its left endpoint. Adding a second left neighbor switches to the right.
example : hopcroftKarpCover (fun _ : Fin 1 => [(0 : Fin 1)]) = {Sum.inl 0} := by decide
example : hopcroftKarpCover (fun _ : Fin 2 => [(0 : Fin 1)]) = {Sum.inr 0} := by decide

-- The two middle points of the product order are incomparable, despite their indices.
example : 2 ∉ strictAdj (finProdFinEquiv (m := 2) (n := 2)).symm 1 := by
  intro h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (mem_strictAdj.mp h).le.2

-- Consecutive matches must merge transitively. The cover uses one vertex on each side.
example :
    let x := Equiv.refl (Fin 3)
    let M : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2)}
    let K : Finset (Fin 3 ⊕ Fin 3) := {.inl 0, .inr 2}
    mergedChains x M = {univ} ∧ uncovered x K = {1} := by
  intro x M K
  have hM : IsMatching (strictAdj x) M := by
    refine ⟨?_, ?_, ?_⟩
    · simp [M, x]
    · simp [M]
    · simp [M]
  have hK : IsVertexCover (strictAdj x) K := by
    intro i j hij
    simp [x] at hij
    simp [K]
    omega
  have heq : M.card = K.card := by decide
  obtain ⟨_, hc, hcard, _⟩ := chainCoverViaMatching hM
    (fun _ h => (h.card_le_vertexCover hK).trans heq.ge) hK
    (fun _ h => heq.ge.trans (hM.card_le_vertexCover h))
  constructor
  · rw [show M.card = 2 by decide] at hcard
    obtain ⟨s, hs⟩ := card_eq_one.mp hcard
    rw [hs]
    congr 1
    exact eq_univ_of_forall fun i => by simpa [hs] using hc.2 i
  · ext i
    simp [uncovered, x, K]
    omega

-- The matching and vertex cover used in the machine specification need no external witness.
example {n : ℕ} {α : Type*} [order : PartialOrder α] (x : Fin n ≃ α) :
    let adj := strictAdj x
    let C := mergedChains x (pairs (hopcroftKarp adj))
    let A := uncovered x (hopcroftKarpCover adj)
    IsChainCoverFin C ∧ IsAntichain (· ≤ ·) (A : Set α) ∧ C.card = A.card := by
  obtain ⟨hK, _, hmin⟩ := hopcroftKarpCover_spec (strictAdj x)
  obtain ⟨he, hc, hC, _, _, ha, hA, _⟩ := chainCoverViaMatching isMatching_hopcroftKarp
    (fun _ h => card_le_hopcroftKarp h) hK hmin
  exact ⟨hc, ha, hC.trans ((congrArg (n - ·) he.symm).trans hA.symm)⟩

end Cslib.Algorithms.Lean.ChainCover
