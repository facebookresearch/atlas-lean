/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.RoundRobin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# From an ownership map to a greedy draft

The examples distinguish a partition from a partial assignment, a monotone valuation from an
additive one, and a legal turn order from an arbitrary enumeration. The round-robin proof is
the draft argument in Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare*,
EC 2016, §3. For valuations see the *Handbook of Computational Social Choice* (2016), §12.1.
-/

@[expose] public section

namespace MathlibExtTest.GameTheory.FairDivision.DraftExercises

open MathlibExt.GameTheory.FairDivision.Indivisible

/-- An ownership map places every good in a unique bundle; some bundles may be empty. -/
theorem unique_holder {ι γ : Type*} [Fintype γ] [DecidableEq ι] (A : γ → ι) (g : γ) :
    ∃! i, g ∈ bundle A i := by
  exact ⟨A g, by simp [bundle], fun i hi => (Finset.mem_filter.mp hi).2.symm⟩

/-- Giving no good to anyone produces disjoint bundles, but not a partition of a nonempty set. -/
theorem disjoint_not_complete : Disjoint (∅ : Finset (Fin 1)) ∅ ∧
    ¬ ∃ i : Fin 2, (0 : Fin 1) ∈ (fun _ : Fin 2 => (∅ : Finset (Fin 1))) i := by simp

/-- A buyer wants at most one good: every nonempty bundle is worth one. -/
def capped (s : Finset (Fin 2)) : ℝ := if s.Nonempty then 1 else 0

/-- Unit demand is monotone but can be worth strictly less than the sum of its singleton values. -/
theorem capped_monotone_not_additive : Monotone capped ∧
    capped ({0, 1} : Finset (Fin 2)) < capped {0} + capped {1} := by
  constructor
  · intro s t h
    by_cases hs : s.Nonempty
    · simp [capped, hs, hs.mono h]
    · unfold capped
      split_ifs <;> norm_num
  · norm_num [capped]

/-- Agent 0 chooses good 0 first. Agent 1 strictly prefers good 2 among those remaining. -/
def weights (i : Fin 2) (g : Fin 3) : ℝ :=
  if i = 0 then (if g = 0 then 8 else if g = 1 then 3 else 2)
  else (if g = 0 then 9 else if g = 1 then 1 else 4)

/-- Chronological picks are goods 0, 2, 1. -/
def picks : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The two-agent draft is legal; its final round contains only the first agent's turn. -/
theorem legal : IsRoundRobinDraft (Equiv.refl (Fin 2)) weights picks := by
  intro t u h
  fin_cases t <;> fin_cases u <;> norm_num [weights, picks, Equiv.swap_apply_def, Fin.ofNat] at *

/-- In chronological order 0, 1, 2, the second pick is not greedy. -/
theorem wrong_pick : ¬ IsRoundRobinDraft (Equiv.refl (Fin 2)) weights (Equiv.refl (Fin 3)) := by
  intro h
  have hn := h 1 2 (by decide)
  norm_num [weights, Fin.ofNat] at hn

/-- The draft assigns good 2 to agent 1 and goods 0 and 1 to agent 0. The draft theorem certifies
EF1; agent 1 nevertheless values the rival bundle at ten and their own at four. -/
theorem outcome : let A := roundRobinAllocation (Equiv.refl (Fin 2)) picks
    bundle A 0 = {0, 1} ∧ bundle A 1 = {2} ∧ IsEF1 weights A ∧ ¬ IsEF weights A := by
  dsimp only
  let A := roundRobinAllocation (Equiv.refl (Fin 2)) picks
  have h0 : bundle A 0 = {0, 1} := by decide
  have h1 : bundle A 1 = {2} := by decide
  refine ⟨h0, h1, legal.isEF1 (fun i g => ?_), ?_⟩
  · fin_cases i <;> fin_cases g <;> norm_num [weights]
  · intro h
    have hn : bundleValue weights 1 (bundle A 0) ≤ bundleValue weights 1 (bundle A 1) := h 1 0
    norm_num [h0, h1, bundleValue, weights] at hn

end MathlibExtTest.GameTheory.FairDivision.DraftExercises
