/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# A size bound for dominating defensive alliances

Let `k` be an integer and let `S` be a dominating set of a finite simple graph on `n` vertices
such that every `v ∈ S` has at least `k` more neighbours inside `S` than outside (a global defensive
`k`-alliance). Then `k * #S + n ≤ #S ^ 2`.

Count the edges between `S` and its complement: each outside vertex has a neighbour in `S`, and
each `v ∈ S` has at most `#S - 1` neighbours in `S`, hence at most `#S - 1 - k` outside neighbours.

## Main results

* `SimpleGraph.card_sq_ge_mul_card_add_card_of_dominating_alliance`
-/

@[expose] public section

namespace SimpleGraph

/-- If every vertex outside `S` has a neighbour in `S` and every `v ∈ S` has at least `k` more
neighbours in `S` than outside `S`, then `#S ^ 2 ≥ k * #S + Fintype.card V`. -/
theorem card_sq_ge_mul_card_add_card_of_dominating_alliance {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (k : ℤ)
    (hdom : ∀ v : V, v ∉ S → ∃ u ∈ S, G.Adj v u)
    (halliance : ∀ v ∈ S,
      (↑((S.filter (G.Adj v)).card) : ℤ) ≥
      ↑(((Finset.univ \ S).filter (G.Adj v)).card) + k) :
    (↑S.card : ℤ) ^ 2 ≥ k * ↑S.card + ↑(Fintype.card V) := by
  -- Each `v ∈ S` has at most `#S - 1 - k` neighbours outside `S`.
  have hout : ∀ v ∈ S, (((Finset.univ \ S).filter (G.Adj v)).card : ℤ) ≤ S.card - 1 - k := by
    intro v hv
    have hlt : (S.filter (G.Adj v)).card < S.card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, G.irrefl⟩)
    have := halliance v hv
    omega
  -- By domination, these outside neighbours cover the complement of `S`.
  have hcover : (Finset.univ \ S).card ≤ ∑ v ∈ S, ((Finset.univ \ S).filter (G.Adj v)).card := by
    refine (Finset.card_le_card fun u hu ↦ ?_).trans Finset.card_biUnion_le
    obtain ⟨w, hw, hadj⟩ := hdom u (Finset.mem_sdiff.mp hu).2
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨hu, hadj.symm⟩⟩
  have hsum := Finset.sum_le_card_nsmul S _ _ hout
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [Finset.card_univ] at hcard
  rw [nsmul_eq_mul] at hsum
  zify at hcover hcard
  linarith

end SimpleGraph
