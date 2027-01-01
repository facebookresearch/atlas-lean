/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Extremes

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The probability of a packing in terms of sets of pairs
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset SimpleGraph unitInterval ProbabilityTheory
  MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/- The packing property read off from the set of edges. -/
private theorem hasHamPacking_of_set {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Sym2 (Fin n))} (hS : ∀ x y, s(x, y) ∈ S ↔ G.Adj x y)
    (h : ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S} ≤ #{u | s(v, u) ∈ S}) ∧
      HasHamPacking (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ S} / 2)) : HasHamPacking G (G.minDegree / 2) := by
  obtain ⟨x₀, h1, h2⟩ := h
  have harena : SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))) = G := by
    ext x y
    have h3 : (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))).Adj x y ↔ s(x, y) ∈ S ∧ x ≠ y :=
        Iff.rfl
    rw [h3, hS]
    exact ⟨fun h => h.1, fun h => ⟨h, h.ne⟩⟩
  have hdeg : ∀ v : Fin n, G.degree v = #{u | s(v, u) ∈ S} := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext u
    rw [mem_filter, hS, SimpleGraph.mem_neighborFinset]
    simp
  rw [harena] at h2
  have : Nonempty (Fin n) := ⟨x₀⟩
  have h3 : G.minDegree = #{u | s(x₀, u) ∈ S} := by
    refine le_antisymm ((G.minDegree_le_degree x₀).trans (hdeg x₀).le)
      (G.le_minDegree_of_forall_le_degree _ fun v => ?_)
    rw [hdeg v]
    exact h1 v
  rw [h3]
  exact h2

open Classical in
/-- If failure of the packing witnessed by a minimum-degree vertex has product probability at most
`ε` on the board, then `packProb n p ≥ 1 - ε`. -/
theorem le_packProb_of_pr {n : ℕ} (p : I) {ε : ℝ}
    (h : pr (completeBoard n) (p : ℝ) (fun S => ¬ ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S} ≤
      #{u | s(v, u) ∈ S}) ∧ HasHamPacking (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ S} / 2)) ≤ ε) :
    1 - ε ≤ packProb n p := by
  let A : Finset (Sym2 (Fin n)) → Prop := fun S => ¬ ∃ x₀, (∀ v, #{u | s(x₀, u) ∈ S} ≤
      #{u | s(v, u) ∈ S}) ∧ HasHamPacking (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))
        (#{u | s(x₀, u) ∈ S} / 2)
  refine le_packProb_of_compl
    {G | A ((completeBoard n).filter fun e => e ∈ G.edgeSet)} ?_ fun G hG inst => ?_
  · rw [binomialRandom_real_eq_pr p A]
    exact h
  · rw [Set.mem_ofPred_eq] at hG
    convert hasHamPacking_of_set (G := G) (fun x y => ?_) (not_not.mp hG)
    clear inst
    rw [mem_filter, SimpleGraph.mem_edgeSet, mem_completeBoard]
    exact ⟨fun h => h.2, fun h => ⟨h.ne, h⟩⟩

end MathlibExt.GraphTheory.HamiltonCyclePacking
