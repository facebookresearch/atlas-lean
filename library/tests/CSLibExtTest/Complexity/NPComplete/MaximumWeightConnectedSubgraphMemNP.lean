/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MAXIMUM WEIGHT CONNECTED SUBGRAPH NP membership tests

The tests decide the path `0 - 1 - 2` with weights `2, -1, 2` and bound `3`, a yes-instance only
through the whole path since its two endpoints are not adjacent, an instance whose weights add up
to less than its bound, an instance with too few weights and a bit string that does not decode as
an instance, and they extract the verifier that NP membership provides.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

-- The path `0 - 1 - 2` with weights `2, -1, 2` and bound `3`: the whole path is connected and has
-- weight `3`.
private abbrev path : MaximumWeightConnectedSubgraphInstance :=
  (3, [(0, 1), (1, 2)], [(2, 0), (0, 1), (2, 0)], (3, 0))

private theorem path_accepted : maximumWeightConnectedSubgraphDec (bitEncode path) = true := by
  simp only [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨by unfold WellFormed; decide, Finset.univ, ?_, ?_⟩
  · let G := (Graph path).induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))
    have h₀₁ : G.Adj ⟨0, by simp⟩ ⟨1, by simp⟩ := by
      simp [G, Graph, Cslib.Complexity.Karp.edgeGraph]
    have h₁₂ : G.Adj ⟨1, by simp⟩ ⟨2, by simp⟩ := by
      simp [G, Graph, Cslib.Complexity.Karp.edgeGraph]
    have h : ∀ w, G.Reachable ⟨0, by simp⟩ w := by
      rintro ⟨w, hw⟩
      fin_cases w
      · rfl
      · exact h₀₁.reachable
      · exact h₀₁.reachable.trans h₁₂.reachable
    rw [SimpleGraph.connected_iff]
    exact ⟨fun u v => (h u).symm.trans (h v), ⟨⟨0, by simp⟩⟩⟩
  · simp [bound, weight, Fin.sum_univ_three]

-- Two vertices of weight `1` and the bound `3`: every vertex set weighs at most `2`.
private abbrev light : MaximumWeightConnectedSubgraphInstance :=
  (2, [(0, 1)], [(1, 0), (1, 0)], (3, 0))

private theorem light_rejected : maximumWeightConnectedSubgraphDec (bitEncode light) = false := by
  simp only [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, S, -, hS⟩
  have hle : ∑ v ∈ S, weight light v ≤ ∑ v, weight light v :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun v _ _ => by
      fin_cases v <;> simp [weight]
  have htot : ∑ v, weight light v = 2 := by
    simp [weight, Fin.sum_univ_two]
  have h := hS.trans (hle.trans htot.le)
  simp [bound] at h

-- Two vertices but a single weight: the instance is malformed and rejected.
example : maximumWeightConnectedSubgraphDec
    (bitEncode ((2, [], [(5, 0)], (0, 0)) : MaximumWeightConnectedSubgraphInstance)) = false := by
  simp [maximumWeightConnectedSubgraphDec, bitDecode_bitEncode, WellFormed]

-- A bit string that does not decode as an instance is rejected.
example : maximumWeightConnectedSubgraphDec [true] = false := rfl

-- The verifier that NP membership provides accepts some short certificate for the path and
-- rejects every short certificate for the light instance.
example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ R (bitEncode path, w) = true) ∧
    (∀ w : List Bool, w.length ≤ p.eval (bitEncode light).length →
      R (bitEncode light, w) = false) := by
  obtain ⟨p, R, hR, h⟩ := maximumWeightConnectedSubgraph_mem_NP
  refine ⟨p, R, hR, (h _).mp path_accepted, fun w hw => ?_⟩
  cases hr : R (bitEncode light, w) with
  | false => rfl
  | true =>
    have ha := (h _).mpr ⟨w, hw, hr⟩
    rw [light_rejected] at ha
    contradiction

end CSLibExtTest.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
