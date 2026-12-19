/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.TradingCycleCore
public import MathlibExt.GameTheory.Matching.StableMechanism
public import Mathlib.Tactic.FinCases

/-! A worked case not reducible to everyone immediately receiving their first choice.
Agent 0 wants its own house, agent 1 wants house 0 and then 2, and agent 2 wants 1. The
first round consists solely of 0; agents 1 and 2 swap in the second round. -/
@[expose] public section

namespace MatchingMarketsHousing
open MathlibExt.GameTheory.Matching
open HousingMarket
open StableMechanism (rankOrder)

/-- Three agents: the first keeps its endowment, then the other two exchange theirs. -/
def market : HousingMarket (Fin 3) (Fin 3) where
  endowment := Equiv.refl _
  pref i := rankOrder (if i = 0 then ![0,1,2] else if i = 1 then ![0,2,1] else ![1,0,2])
      (by revert i; decide)
instance (i : Fin 3) : DecidableRel (market.pref i).lt := by dsimp [market]; infer_instance
private theorem first : market.topOwner Set.univ = ![0,0,1] := by
  funext i
  fin_cases i
  · exact market.topOwner_eq 0 (Set.mem_univ _) (by decide)
  · exact market.topOwner_eq 1 (Set.mem_univ _) (by decide)
  · exact market.topOwner_eq 2 (Set.mem_univ _) (by decide)

private theorem firstIter (x : Fin 3) (k : ℕ) : (![0,0,1] : Fin 3 → Fin 3)^[k+2] x = 0 := by
  induction k with
  | zero => revert x; decide
  | succ k ih => rw [Function.iterate_succ_apply']; rw [ih]; rfl

private theorem firstCycles : market.topCycleAgents Set.univ = {0} := by
  ext i
  simp only [topCycleAgents,Set.mem_inter_iff,Set.mem_univ,true_and,Set.mem_singleton_iff,first]
  constructor
  · rintro ⟨n,hn,h⟩
    have e : (![0,0,1] : Fin 3 → Fin 3)^[n] i = i := h
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · rw [Function.iterate_one] at e
      exact (by decide : ∀ j : Fin 3, (![0,0,1] : Fin 3 → Fin 3) j = j → j = 0) i e
    · exact (firstIter i n).symm.trans e |>.symm
  · rintro rfl; exact ⟨1,by decide, rfl⟩

private theorem rem_one : market.ttcRemaining 1 = ({1,2} : Set (Fin 3)) := by
  rw [show market.ttcRemaining 1 = Set.univ \ market.topCycleAgents Set.univ by rfl, firstCycles]
  ext i; fin_cases i <;> simp

private theorem second_one : market.topOwner {1,2} 1 = 2 :=
  market.topOwner_eq 1 (by simp) (by intro k hk hn; fin_cases k <;> simp_all; decide)
private theorem second_two : market.topOwner {1,2} 2 = 1 :=
  market.topOwner_eq 2 (by simp) (by intro k hk hn; fin_cases k <;> simp_all; decide)

private theorem no_rem_two : market.ttcRemaining 2 = ∅ := by
  rw [show market.ttcRemaining 2 = market.ttcRemaining 1 \ market.topCycleAgents
      (market.ttcRemaining 1) by rfl,rem_one]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro i ⟨hi, hn⟩
  apply hn; refine ⟨hi,2,by decide,?_⟩
  change (market.topOwner {1,2})^[2] i = i
  rw [Function.iterate_succ_apply',Function.iterate_one]
  rcases hi with h | h
  · subst i; rw [second_one,second_two]
  · obtain rfl : i = 2 := h; rw [second_two,second_one]

private theorem round_at_most_one (i : Fin 3) : market.ttcRound i ≤ 1 := Nat.sInf_le (by
  change i ∉ market.ttcRemaining 2; rw [no_rem_two]; simp)

private theorem round_one_of_present {i : Fin 3} (hi : i ∈ market.ttcRemaining 1)
    : market.ttcRound i = 1 := by
  have ub := round_at_most_one i
  by_contra! hn
  have hz : market.ttcRound i = 0 := by omega
  have m := market.mem_topCycleAgents_ttcRound i
  rw [hz, show market.ttcRemaining 0 = Set.univ from rfl, firstCycles] at m
  rw [rem_one] at hi
  obtain rfl : i = 0 := m
  simp at hi

theorem actual_trades : market.ttcAssign = ![0,2,1] := by
  have r₀ : market.ttcRound 0 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by
    change (0 : Fin 3) ∉ market.ttcRemaining 1; rw [rem_one]; decide))
  have r₁ := round_one_of_present (i := 1) (by rw [rem_one]; simp)
  have r₂ := round_one_of_present (i := 2) (by rw [rem_one]; simp)
  funext i
  change market.endowment (market.topOwner (market.ttcRemaining (market.ttcRound i)) i) = _
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · rw [r₀,show market.ttcRemaining 0 = Set.univ from rfl,first]; rfl
  · rw [r₁,rem_one,second_one]; rfl
  · rw [r₂,rem_one,second_two]; rfl

private theorem allocation_eq_swap : market.ttcAllocation = Equiv.swap (1 : Fin 3) 2 := by
  apply Equiv.ext
  intro i
  rw [market.ttcAllocation_apply, actual_trades]
  exact (by decide : ∀ j : Fin 3, (![0, 2, 1] : Fin 3 → Fin 3) j = Equiv.swap 1 2 j) i

/-- The two-round allocation that swaps `1` and `2` belongs to both cores. -/
example : Equiv.swap (1 : Fin 3) 2 ∈ market.strictCore ∧
    Equiv.swap (1 : Fin 3) 2 ∈ market.weakCore := by
  rw [← allocation_eq_swap]
  exact ⟨market.ttcAllocation_mem_strictCore, market.ttcAllocation_mem_weakCore⟩

-- Agent 1 gets house 2 but prefers house 0; its original owner must have left earlier.
example : market.ttcRound 0 < market.ttcRound 1 := by
  apply market.round_lt_of_improvement
  rw [market.ttcAllocation_apply, actual_trades]; decide

#print axioms actual_trades
end MatchingMarketsHousing
