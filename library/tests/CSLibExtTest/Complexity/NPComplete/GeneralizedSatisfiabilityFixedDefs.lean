/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixedDefs
import Mathlib.Algebra.BigOperators.Fin

namespace MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixed

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Logic.LegacyPL

/-- The fixed sequence: the single unary relation `{T}`. -/
private abbrev S : List Relation := [(1, [[true]])]

private theorem accepts_encoding (j : GeneralizedSatisfiabilityFixedInstance) :
    generalizedSatisfiabilityFixedDec S (bitEncode j) = true ↔
      WellFormed S j ∧
        GeneralizedSatisfiability.GeneralizedSatisfiabilityFeasible (toInstance S j) := by
  simp [generalizedSatisfiabilityFixedDec, bitDecode_bitEncode]

/-- A lone continuation bit is a truncated instance encoding, which is rejected. -/
example : generalizedSatisfiabilityFixedDec S [true] = false := by
  have h : bitDecode (α := GeneralizedSatisfiabilityFixedInstance) [true] = none := rfl
  simp [generalizedSatisfiabilityFixedDec, h]

/-- `{T}` contains the all-true tuple, which is Schaefer's first alternative. -/
example : SchaeferCondition S := Or.inl (by decide)

/-- `Holds` reads the coordinates `0, …, k - 1` of the assignment. -/
example : Holds (1, [[true]]) (fun _ => true) := by unfold Holds; decide

/-- Pairing each collection with its relation: `{T}(x₀)` is satisfied by `x₀ = T`. -/
example : generalizedSatisfiabilityFixedDec S (bitEncode (1, [[[0]]])) = true :=
  (accepts_encoding _).2 ⟨by
    unfold WellFormed GeneralizedSatisfiability.WellFormed toInstance; decide,
    fun _ => true, by unfold toInstance; decide⟩

/-- One collection per relation is required: an instance with none is malformed and
rejected. -/
example : generalizedSatisfiabilityFixedDec S
    (bitEncode ((1, []) : GeneralizedSatisfiabilityFixedInstance)) = false := by
  rw [Bool.eq_false_iff]
  intro h
  exact absurd ((accepts_encoding _).1 h).1.1 (by decide)

/-- The relation `x₀ ≠ x₁` on two coordinates; it contains neither constant tuple, so neither
of Schaefer's first two alternatives holds for it. -/
private abbrev Neq : Relation := (2, [[true, false], [false, true]])

example : ¬ List.replicate Neq.1 true ∈ Neq.2 ∧ ¬ List.replicate Neq.1 false ∈ Neq.2 := by
  decide

/-- `x₀ ≠ x₁` is equivalent to the CNF `(x₀ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁)` over the coordinates `0, 1`. -/
private theorem neq_cnf :
    IsEquivalentCNF Neq [[(0, true), (1, true)], [(0, false), (1, false)]] := by
  refine ⟨by decide, fun t => ?_⟩
  unfold CNF.Satisfies CNFClause.Satisfies
  simp only [List.forall_mem_cons, List.not_mem_nil]
  simp only [Holds, CNFLiteral.Satisfies, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
    or_and_right, exists_or, exists_eq_left, false_imp_iff, implies_true, and_true]
  cases h0 : t 0 <;> cases h1 : t 1 <;> simp

/-- `x₀ ≠ x₁` is the solution set of the single equation `x₀ + x₁ = 1` over `GF(2)`, with `T`
read as `1`. -/
private theorem neq_affine : IsAffine Neq :=
  ⟨1, fun _ _ => 1, fun _ => 1, fun t => by
    simp only [Holds, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, funext_iff, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.isValue, one_mul]
    simp only [Fin.val_zero, Fin.val_one]
    rcases Bool.eq_false_or_eq_true (t 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (t 1) with h1 | h1 <;> simp [h0, h1] <;> decide⟩

/-- `[x₀ ≠ x₁]` meets Schaefer's condition through its fifth alternative: the relation is
equivalent to a CNF with at most two literals per clause. -/
example : SchaeferCondition [Neq] :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact ⟨_, neq_cnf, by decide⟩))))

/-- It also meets the last alternative: the relation is affine. -/
example : SchaeferCondition [Neq] :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr fun r hr => by
    simp only [List.mem_singleton] at hr
    subst hr
    exact neq_affine))))

end MetaMathlibExt.Complexity.NPComplete.GeneralizedSatisfiabilityFixed
