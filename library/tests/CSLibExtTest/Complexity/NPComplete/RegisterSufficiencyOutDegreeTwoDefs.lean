/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwoDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : RegisterSufficiency.RegisterSufficiencyInstance) :
    registerSufficiencyOutDegreeTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ RegisterSufficiency.RegisterSufficiencyFeasible i := by
  simp [registerSufficiencyOutDegreeTwoDec, bitDecode_bitEncode]

/-- When every arc goes from a larger to a smaller vertex, a nonempty chain of arcs does too. -/
private theorem lt_of_transGen {n : ℕ} {G : Digraph (Fin n)} (h : ∀ u v, G.Adj u v → v < u)
    {u v : Fin n} (huv : Relation.TransGen G.Adj u v) : v < u := by
  induction huv with
  | single h' => exact h _ _ h'
  | tail _ h' ih => exact (h _ _ h').trans ih

/-- Vertex `2` uses the values of `0` and `1`, with `K` registers. -/
private abbrev join (K : ℕ) : RegisterSufficiency.RegisterSufficiencyInstance := (3, [(2, 0), (2,
    1)], K)

/-- The arcs of `join` go from larger to smaller vertices, so it is acyclic. -/
private theorem join_wellFormed (K : ℕ) (hK : 0 < K) : RegisterSufficiency.WellFormed (join K) :=
  ⟨show ([(2, 0), (2, 1)] : List (ℕ × ℕ)).Nodup by decide,
    show ∀ a ∈ ([(2, 0), (2, 1)] : List (ℕ × ℕ)), a.1 < 3 ∧ a.2 < 3 by decide,
    fun v h => lt_irrefl v (lt_of_transGen (fun a b hab => by
      change ((a : ℕ), (b : ℕ)) ∈ ([(2, 0), (2, 1)] : List (ℕ × ℕ)) at hab
      fin_cases a <;> fin_cases b <;> simp_all) h), hK⟩

/-- Computing `0`, `1`, `2` in order with registers `{0}`, `{0, 1}`, `{2}`. -/
private theorem join_feasible : RegisterSufficiency.RegisterSufficiencyFeasible (join 2) := by
  refine ⟨Equiv.refl _, ![∅, {0}, {0, 1}, {2}], by decide, rfl, ?_, ?_⟩ <;>
    simp only [RegisterSufficiency.Graph] <;> decide

/-- Whenever `2` is computed, both of its operands `0` and `1` sit in registers, so one register
is not enough. -/
private theorem join_not_feasible : ¬ RegisterSufficiency.RegisterSufficiencyFeasible (join 1) := by
  rintro ⟨v, S, hcard, -, -, hstep⟩
  obtain ⟨-, -, hops⟩ := hstep (v.symm 2)
  rw [Equiv.apply_symm_apply] at hops
  have h0 := hops 0 (by simp [RegisterSufficiency.Graph])
  have h1 := hops 1 (by simp [RegisterSufficiency.Graph])
  have hsub : ({0, 1} : Finset (Fin 3)) ⊆ S (v.symm 2).castSucc := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h0
    · exact h1
  have := (Finset.card_le_card hsub).trans (hcard _)
  exact absurd this (by decide)

/-- Every vertex of `join` has at most two operands. -/
private theorem join_wellFormed' (K : ℕ) (hK : 0 < K) : WellFormed (join K) :=
  ⟨join_wellFormed K hK, show ∀ a ∈ ([(2, 0), (2, 1)] : List (ℕ × ℕ)),
    ([(2, 0), (2, 1)] : List (ℕ × ℕ)).countP (fun b => b.1 = a.1) ≤ 2 by decide⟩

/-- Two registers suffice for `join`: accepted. -/
example : registerSufficiencyOutDegreeTwoDec (bitEncode (join 2)) = true := by
  simp [registerSufficiencyOutDegreeTwoDec, bitDecode_bitEncode, join_wellFormed' 2 two_pos,
    join_feasible]

/-- One register does not: the well-formed instance is rejected. -/
example : WellFormed (join 1) ∧ registerSufficiencyOutDegreeTwoDec (bitEncode (join 1)) = false :=
  ⟨join_wellFormed' 1 one_pos,
    by simp [registerSufficiencyOutDegreeTwoDec, bitDecode_bitEncode, join_not_feasible]⟩

/-- Vertex `3` with three operands is malformed, although three registers compute it. -/
example : RegisterSufficiency.RegisterSufficiencyFeasible
      ((4, [(3, 0), (3, 1), (3, 2)], 3) : RegisterSufficiency.RegisterSufficiencyInstance) ∧
    ¬ WellFormed ((4, [(3, 0), (3, 1), (3, 2)],
        3) : RegisterSufficiency.RegisterSufficiencyInstance) := by
  refine ⟨⟨Equiv.refl _, ![∅, {0}, {0, 1}, {0, 1, 2}, {3}], by decide, rfl, ?_, ?_⟩, fun h => ?_⟩
  · simp only [RegisterSufficiency.Graph]
    decide
  · simp only [RegisterSufficiency.Graph]
    decide
  · exact absurd (h.2 (3, 0) (by simp)) (by decide)

/-- The bound must be positive: the empty program needs no register, but `K = 0` is
malformed. -/
example : RegisterSufficiency.RegisterSufficiencyFeasible
      ((0, [], 0) : RegisterSufficiency.RegisterSufficiencyInstance) ∧
    ¬ WellFormed ((0, [], 0) : RegisterSufficiency.RegisterSufficiencyInstance) :=
  ⟨⟨Equiv.refl _, fun _ => ∅, fun _ => by simp, rfl, fun u => u.elim0, fun k => k.elim0⟩,
    fun h => absurd h.1.2.2.2 (by decide)⟩

/-- A directed cycle is malformed. -/
example :
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : RegisterSufficiency.RegisterSufficiencyInstance) :=
  fun h => h.1.2.2.1 0 (.tail (b := 1) (.single (by simp [RegisterSufficiency.Graph]))
    (by simp [RegisterSufficiency.Graph]))

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : registerSufficiencyOutDegreeTwoDec [true] = false := by
  have h : bitDecode (α := RegisterSufficiency.RegisterSufficiencyInstance) [true] = none := rfl
  simp [registerSufficiencyOutDegreeTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.RegisterSufficiencyOutDegreeTwo
