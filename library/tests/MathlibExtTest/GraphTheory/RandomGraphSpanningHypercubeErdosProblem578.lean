/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578

open MathlibExt.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578Wanted

-- The one graph on one vertex contains the zero-dimensional cube.
example : hypercubeContainmentProbability 0 = 1 := by
  classical
  have h : ∀ G : SimpleGraph (Fin (2 ^ 0)), (SimpleGraph.hypercubeGraph 0).IsContained G :=
    fun G => ⟨⟨⟨fun _ => 0, fun {x y} h => absurd h (SimpleGraph.hypercubeGraph_zero_not_adj x y)⟩,
      fun x y _ => Subsingleton.elim x y⟩⟩
  rw [hypercubeContainmentProbability, Finset.filter_true_of_mem fun G _ => h G, Finset.card_univ]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero)

-- Of the two graphs on two vertices, only the complete one contains the one-dimensional cube.
example : hypercubeContainmentProbability 1 = 1 / 2 := by
  classical
  have h : ∀ G : SimpleGraph (Fin (2 ^ 1)),
      (SimpleGraph.hypercubeGraph 1).IsContained G ↔ G = ⊤ := by
    intro G
    constructor
    · rintro ⟨f⟩
      have hadj := f.toHom.map_adj SimpleGraph.hypercubeGraph_one_adj
      ext x y
      rw [SimpleGraph.top_adj]
      refine ⟨SimpleGraph.Adj.ne, fun hxy => ?_⟩
      generalize f.toHom (fun _ => true) = a at hadj
      generalize f.toHom (fun _ => false) = b at hadj
      have hab := hadj.ne
      change Fin 2 at x y a b
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : x = a ∧ y = b ∨ x = b ∧ y = a := by omega
      · exact hadj
      · exact hadj.symm
    · rintro rfl
      let e : (Fin 1 → Bool) ≃ Fin (2 ^ 1) := Fintype.equivOfCardEq (by simp)
      exact ⟨⟨⟨e, fun h => by simpa using h.ne⟩, e.injective⟩⟩
  have hcard : Fintype.card (SimpleGraph (Fin (2 ^ 1))) = 2 := by decide
  rw [hypercubeContainmentProbability, hcard,
    Finset.card_eq_one.mpr ⟨⊤, by ext G; simp [h]⟩]
  norm_num

-- The limit, with an explicit error.
example (ε : ℝ) (hε : 0 < ε) :
    ∃ D, ∀ d ≥ D, |hypercubeContainmentProbability d - 1| < ε :=
  Metric.tendsto_atTop.mp randomGraphContainsHypercube_holds ε hε

end MathlibExtTest.GraphTheory.RandomGraphSpanningHypercubeErdosProblem578
