/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentDominatingSetInstance) :
    independentDominatingSetDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentDominatingSetFeasible i := by
  simp [independentDominatingSetDec, bitDecode_bitEncode]

/-- A single vertex is an independent set that dominates itself. -/
private theorem feasible_one (es : List (ℕ × ℕ)) : IndependentDominatingSet.IndependentDominatingSetFeasible ((1, es, 1) : IndependentDominatingSet.IndependentDominatingSetInstance) :=
  ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v),
    fun u _ v _ h => absurd (Subsingleton.elim u v) h⟩

/-- Two vertices without an edge each need to be in the dominating set, so `K = 1` fails. -/
private theorem infeasible_two : ¬ IndependentDominatingSet.IndependentDominatingSetFeasible ((2, [], 1) : IndependentDominatingSet.IndependentDominatingSetInstance) := by
  rintro ⟨S, hS, hdom, -⟩
  have hS' : S.card ≤ 1 := hS
  have hmem : ∀ v, v ∈ S := fun v => (hdom v).resolve_right fun ⟨u, _, h⟩ => by
    simp [IndependentDominatingSet.Graph, Cslib.Complexity.Karp.edgeGraph] at h
  have := Finset.card_le_card (fun v (_ : v ∈ (Finset.univ : Finset (Fin 2))) => hmem v)
  simp at this
  omega

/-- A single vertex is an independent set that dominates itself. -/
example : independentDominatingSetDec (bitEncode ((1, [], 1) : IndependentDominatingSetInstance)) =
    true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, feasible_one _⟩

/-- Two isolated vertices are rejected with the bound `1`. -/
example :
    WellFormed ((2, [], 1) : IndependentDominatingSetInstance) ∧
      independentDominatingSetDec (bitEncode ((2, [], 1) : IndependentDominatingSetInstance)) =
        false :=
  ⟨by unfold WellFormed; decide, by
    simp [independentDominatingSetDec, bitDecode_bitEncode, infeasible_two]⟩

/-- Both ends of an edge dominate it, but they are adjacent, so they are not independent. -/
example :
    ¬ ∀ u ∈ ({0, 1} : Finset (Fin 2)), ∀ v ∈ ({0, 1} : Finset (Fin 2)), u ≠ v →
      ¬ (Graph ((2, [(0, 1)], 2) : IndependentDominatingSetInstance)).Adj u v :=
  fun h => h 0 (by simp) 1 (by simp) (by decide) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : IndependentDominatingSetInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentDominatingSetDec [true] = false := by
  have h : bitDecode (α := IndependentDominatingSetInstance) [true] = none := rfl
  simp [independentDominatingSetDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
