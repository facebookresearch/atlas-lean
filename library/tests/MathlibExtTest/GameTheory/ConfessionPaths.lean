/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.ConfessionPaths
import Mathlib.Tactic

open MathlibExt.GameTheory
open EvolutionaryGame FiniteRepetition ConfessionPaths

namespace MathlibExtTest.GameTheory.ConfessionPaths

private abbrev Game := symmetricGame sentences.stage
private abbrev both (a b : Bool) : Fin 2 → Bool := ![a, b]

-- An observed first-round silence changes the opponent's second action, not its first one.
example : trace ![once, secondReward] 3 [] =
    [both true false, both false true, both false false] := by decide +kernel

-- With four rounds, the first silence costs two relative to immediate confession but induces
-- an eight-unit improvement next round. Both plans confess for the last two rounds.
example : (subgame Game 4 []).payoff 0 ![once, secondReward] = -26 ∧
    (subgame Game 4 []).payoff 0 ![fun _ => false, secondReward] = -32 := by
  obtain ⟨h, h', _⟩ := not_dominant 2
  norm_num at h h'; exact ⟨h', h⟩

example : (subgame Game 1 []).IsWeaklyDominant 0 (fun _ => false) ∧
    ¬ (subgame Game 2 []).IsWeaklyDominant 0 (fun _ => false) := by
  rw [weaklyDominant_iff, weaklyDominant_iff]; decide

-- All pure root equilibria, not only subgame-perfect ones, have total payoff minus eight per
-- round and the same trace. In contrast, subgame perfection prescribes every nonterminal action.
example (N : ℕ) (σ : Profile (fun _ : Fin 2 => Bool)) (hn : (subgame Game N []).IsNash σ) :
    trace σ N [] = List.replicate N (fun _ => false) ∧
    (∀ i, contPayoff Game σ i N [] = -8 * N) ∧
    (IsSubgamePerfect Game N σ ↔ ∀ h : History (fun _ : Fin 2 => Bool), h.length < N →
      ∀ i, σ i h = false) := by
  have h := nash_path sentences (by norm_num [sentences]) (by norm_num [sentences])
    (by norm_num [sentences]) N σ hn
  exact ⟨h.1, fun i => by rw [h.2 i]; change _ * (-8 : ℝ) = _; ring,
    sentences.finite_isSubgamePerfect_iff (by norm_num [sentences]) (by norm_num [sentences]) ..⟩

example : ∃ σ : Profile (fun _ : Fin 2 => Bool), (subgame Game 7 []).IsNash σ ∧
    (∀ i, σ i [fun _ => true] = true) ∧ ¬ IsSubgamePerfect Game 7 σ := by
  obtain ⟨σ, hn, _, he⟩ := exists_nash_not_subgamePerfect sentences (by norm_num [sentences])
    (by norm_num [sentences]) (by norm_num [sentences]) 5
  exact ⟨σ, hn, he⟩

#print axioms MathlibExt.GameTheory.ConfessionPaths.nash_path
#print axioms MathlibExt.GameTheory.ConfessionPaths.weaklyDominant_iff
#print axioms MathlibExt.GameTheory.ConfessionPaths.exists_nash_not_subgamePerfect

end MathlibExtTest.GameTheory.ConfessionPaths
