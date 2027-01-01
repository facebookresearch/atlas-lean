/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowHardness
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Computability.Complexity.CookLevin.SATComplete

/-! # Tests of the reduction from SAT to DIRECTED TWO-COMMODITY INTEGRAL FLOW -/

namespace MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow

open Cslib.Complexity.DenseSAT

-- With membership in NP, the reduction gives NP-completeness.
example : Cslib.Complexity.NPComplete directedTwoCommodityIntegralFlowDec :=
  .mk directedTwoCommodityIntegralFlow_mem_NP
    (.of_polyManyOneRed MetaMathlibExt.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_directedTwoCommodityIntegralFlow)

-- One variable and the clause `x₀`: only the side of the value `true` has an arc to the clause.
example : target 1 1 (fun _ _ b => b) =
    (72, [(2, 4, 1), (12, 18, 1), (2, 5, 1), (13, 18, 1), (4, 6, 1), (6, 12, 1), (0, 4, 1),
      (5, 7, 1), (7, 13, 1), (0, 5, 1), (7, 3, 1), (3, 1, 1)], (2, 18, 1), (0, 1, 1)) := by
  decide

example : DirectedTwoCommodityIntegralFlowFeasible (target 1 1 fun _ _ b => b) :=
  flow_of_assignment one_pos (a := fun _ => true) fun _ _ => ⟨0, one_pos, rfl⟩

-- With the clauses `¬x₀` and `x₀`, commodity 2 would need both sides of the only lobe.
example : ¬ DirectedTwoCommodityIntegralFlowFeasible (target 1 2 fun _ j b => b == (j == 1)) := by
  intro h
  obtain ⟨a, ha⟩ := assignment_of_flow h
  obtain ⟨i, hi, h₀⟩ := ha 0 two_pos
  obtain ⟨k, hk, h₁⟩ := ha 1 one_lt_two
  obtain rfl := Nat.lt_one_iff.mp hi
  obtain rfl := Nat.lt_one_iff.mp hk
  cases h : a 0 <;> simp [h] at h₀ h₁

-- The clause `x₀ ∨ ¬x₂`, then the empty clause.
private abbrev formula : List Bool := encodeCNF [[some true, none, some false], []]

-- The first clause has the literal `x₀`, no literal of `x₁`, the literal `¬x₂` and no more slots.
example : (List.range 4).map (fun i => (occurs formula i 0 true, occurs formula i 0 false)) =
    [(true, false), (false, false), (false, true), (false, false)] := by decide

-- The second clause has no literal. There is no third clause, so every value satisfies it.
example : occurs formula 0 1 true = false ∧ occurs formula 0 1 false = false ∧
    occurs formula 0 2 true = true ∧ occurs formula 0 2 false = true := by decide

private theorem accepts (φ : CNF) :
    directedTwoCommodityIntegralFlowDec (reduce (encodeCNF φ)) = true ↔ ∃ a, cnfSat φ a := by
  simp only [← reduce_correct, denseSatDec, decide_eq_true_eq]
  rw [SAT, decodeCNF_encodeCNF]

-- `x₀ ∧ (¬x₀ ∨ x₁)` is satisfiable, by `[true, true]`.
example : directedTwoCommodityIntegralFlowDec
    (reduce (encodeCNF [[some true], [some false, some true]])) = true := by
  refine (accepts _).mpr ⟨[true, true], fun c hc => ?_⟩
  rcases List.mem_pair.mp hc with rfl | rfl
  exacts [⟨0, true, rfl, rfl⟩, ⟨1, true, rfl, rfl⟩]

-- `x₀ ∧ ¬x₀` is not satisfiable.
example : directedTwoCommodityIntegralFlowDec
    (reduce (encodeCNF [[some true], [some false]])) = false := by
  rw [Bool.eq_false_iff, Ne, accepts]
  rintro ⟨a, h⟩
  obtain ⟨j₁, b₁, hj₁, ha₁⟩ := h [some true] (by simp)
  obtain ⟨j₂, b₂, hj₂, ha₂⟩ := h [some false] (by simp)
  rcases j₁ with _ | j₁ <;> rcases j₂ with _ | j₂ <;> simp at hj₁ hj₂
  subst hj₁ hj₂
  simp [ha₁] at ha₂

-- The empty clause is not satisfiable.
example : directedTwoCommodityIntegralFlowDec (reduce (encodeCNF [[]])) = false := by
  rw [Bool.eq_false_iff, Ne, accepts]
  rintro ⟨a, h⟩
  obtain ⟨j, b, hj, -⟩ := h [] (by simp)
  simp at hj

-- The empty formula is satisfiable, and so is a string that stops inside its first clause.
example : directedTwoCommodityIntegralFlowDec (reduce []) = true ∧
    directedTwoCommodityIntegralFlowDec (reduce [true, false, false]) = true := by
  simp only [← reduce_correct, denseSatDec, decide_eq_true_eq]
  constructor <;> exact ⟨[], fun c hc => by simp [decodeCNF, decodeAux] at hc⟩

end MetaMathlibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlow
