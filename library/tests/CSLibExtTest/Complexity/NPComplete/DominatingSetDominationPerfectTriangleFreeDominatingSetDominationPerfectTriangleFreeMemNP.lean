/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeDominatingSetDominationPerfectTriangleFreeMemNP

/-!
# Bounded certificates for restricted DOMINATING SET
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace DominatingSetDominationPerfectTriangleFreeDominatingSetDominationPerfectTriangleFreeMemNP

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.DominatingSet (DominatingSetInstance Graph)
open MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

-- A single verifier works for every well-formed graph with a dominating vertex.
example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
    ∀ (i : DominatingSetInstance), WellFormed i →
      (∃ u : Fin i.1, ∀ t, t = u ∨ (Graph i).Adj u t) →
      ∃ w : List Bool, w.length ≤ p.eval (bitEncode i).length ∧ v (bitEncode i, w) := by
  obtain ⟨p, v, hv, spec⟩ := dominatingSetDominationPerfectTriangleFree_mem_NP
  refine ⟨p, v, hv, fun i hw ⟨u, hu⟩ => (spec _).mp ?_⟩
  simp only [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨hw, {u}, ?_, ?_⟩
  · rw [Finset.card_singleton]
    exact Nat.succ_le_of_lt hw.2.1
  · intro t
    rcases hu t with rfl | hadj
    · exact .inl (by simp)
    · exact .inr ⟨u, by simp, hadj⟩

-- Every vertex dominates the triangle, but the graph fails the class restriction.
private abbrev triangle : DominatingSetInstance := (3, [(0, 1), (1, 2), (0, 2)], 1)

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool), IsPolyTime v ∧
    (∀ x, dominatingSetDominationPerfectTriangleFreeDec x ↔
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ v (x, w)) ∧
    ∀ w : List Bool, w.length ≤ p.eval (bitEncode triangle).length →
      v (bitEncode triangle, w) = false := by
  obtain ⟨p, v, hv, spec⟩ := dominatingSetDominationPerfectTriangleFree_mem_NP
  refine ⟨p, v, hv, spec, fun w hw => ?_⟩
  apply Bool.eq_false_iff.mpr
  intro accepted
  have h := (spec _).mpr ⟨w, hw, accepted⟩
  simp only [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode,
    decide_eq_true_eq] at h
  apply h.1.2.2.2.1 (Finset.univ : Finset (Fin 3))
  refine ⟨?_, by decide⟩
  intro a _ b _ hne
  change a ≠ b ∧ ((a.val, b.val) ∈ triangle.2.1 ∨ (b.val, a.val) ∈ triangle.2.1)
  refine ⟨hne, ?_⟩
  fin_cases a <;> fin_cases b <;> first | exact (hne rfl).elim | decide

end DominatingSetDominationPerfectTriangleFreeDominatingSetDominationPerfectTriangleFreeMemNP
end CSLibExtTest.Complexity.NPComplete
