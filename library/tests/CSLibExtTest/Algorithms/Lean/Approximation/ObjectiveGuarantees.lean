/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.VertexCover
import CSLibExt.Algorithms.Lean.Approximation.MaxSatRounding
import MathlibExt.Computability.BinaryNatEncoding

/-!
# Worked exercises: input length, feasible outputs, and approximation factors

For minimization the guaranteed upper bound is a multiple of the minimum; for maximization
one seeks a lower bound relative to the maximum. An expected guarantee need not hold on each draw.
Sources: Dasgupta, Papadimitriou and Vazirani, *Algorithms*, §6.4; Cormen, Leiserson, Rivest and
Stein, *Introduction to Algorithms*, third edition, §35.1; Williamson and Shmoys,
*The Design of Approximation Algorithms*, §§5.1, 5.4.
-/

namespace CSLibExtTest.Algorithms.Approximation.Guarantees

open Cslib.Algorithms.Lean.TimeM
open Cslib.Logic.LegacyPL CSLibExt.Algorithms.Approximation.MaxSat

-- A succinct binary count can describe an exponentially longer explicit word. Compare the
-- actual binary and unary codecs; an arbitrary repeated bit gives the same expansion length.
example (k : ℕ) (b : Bool) : (Computability.encodeNat (2 ^ k)).length = k + 1 ∧
    (Computability.unaryEncodeNat (2 ^ k)).length = 2 ^ k ∧
    (List.replicate (2 ^ k) b).length = 2 ^ k := by
  refine ⟨MetaMathlibExt.BinaryNatEncoding.length_encodeNat _ |>.trans Nat.size_pow,
    Computability.unary_decode_encode_nat _, List.length_replicate⟩

private def edge : List (Fin 2 × Fin 2) := [(0, 1)]
private abbrev graph := (⊤ : SimpleGraph (Fin 2))

-- The output is feasible but not optimal: one vertex suffices, whereas the scan selects two.
example : graph.IsVertexCover ↑(approxVertexCover edge).ret ∧
    (approxVertexCover edge).ret.card = 2 ∧ graph.vertexCoverNum = 1 := by
  have hsound : ∀ e ∈ edge, graph.Adj e.1 e.2 := by decide
  have hall : ∀ ⦃u v⦄, graph.Adj u v → (u, v) ∈ edge ∨ (v, u) ∈ edge := by decide
  have hcost : (approxVertexCover edge).ret.card = 2 := by decide
  constructor
  · exact (approxVertexCover_two_approximation graph edge hsound hall).1
  · refine ⟨hcost, ?_⟩
    rw [SimpleGraph.vertexCoverNum_top]
    norm_num [ENat.card_eq_coe_natCard, Nat.card_fin]
    exact_mod_cast (show (2 : ℕ) - 1 = 1 by decide)

-- Distinct variables with probability 1/4 each satisfy this disjunction with probability 7/16.
example : clauseSatProb (fun _ => 1 / 4) (fun _ => by norm_num)
    [(0, true), (1, true)] (by decide) = 7 / 16 := by
  norm_num [clauseSatProb, literalProb]

-- Duplicating a literal does not make a second independent trial.
example (a : ℕ → Bool) : CNFClause.Satisfies a [(0, true), (0, true)] ↔ a 0 = true := by
  simp

-- On the two equally likely values of this single variable, exactly one satisfies the clause.
-- Counting the two literal occurrences as independent trials would instead predict 3/4.
open Classical in
example : (∑ b : Bool, if CNFClause.Satisfies (fun _ => b) [(0, true), (0, true)] then
    (1 / 2 : ℚ) else 0) = 1 / 2 := by
  simp

-- Under a fair bit, a positive unit clause has expected score 1/2, but the false draw scores zero.
example : clauseSatProb (fun _ => 1 / 2) half_mem_Icc [(0, true)] (by decide) = 1 / 2 ∧
    ¬CNFClause.Satisfies (fun _ => false) [(0, true)] := by
  constructor
  · norm_num [clauseSatProb, literalProb]
  · simp

end CSLibExtTest.Algorithms.Approximation.Guarantees
