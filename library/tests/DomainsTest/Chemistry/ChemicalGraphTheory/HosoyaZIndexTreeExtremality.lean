/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.HosoyaZIndexTreeExtremality
import Mathlib.Tactic.FinCases

namespace Domains.Chemistry.ChemicalGraphTheory.HosoyaZIndexTests

open WantedExt.Chemistry.ChemicalGraphTheory

/-!
# Tests for Hosoya's $Z$-index tree extremality theorem
-/

example : hosoyaMatchingIndex (SimpleGraph.starGraph (0 : Fin 1)) = 1 :=
  hosoyaMatchingIndex_starGraph 1 0

example : hosoyaMatchingIndex (SimpleGraph.pathGraph 4) = 5 :=
  (hosoyaMatchingIndex_pathGraph 4).trans (by decide)

example : hosoyaMatchingIndex (SimpleGraph.starGraph (2 : Fin 5)) = 5 :=
  hosoyaMatchingIndex_starGraph 5 2

example : hosoyaMatchingIndex (SimpleGraph.pathGraph 5) = 8 :=
  (hosoyaMatchingIndex_pathGraph 5).trans (by decide)

-- Verify the `n = 1` tree extremality bounds and equalities.
example :
    let T : SimpleGraph (Fin 1) := ⊥
    hosoyaMatchingIndex T = 1 ∧
      (∃ c : Fin 1, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
      Nonempty (T ≃g SimpleGraph.pathGraph 1) := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ by fin_cases a; fin_cases b; exact .refl 0⟩, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    simp
  have h := (extremal_hosoyaMatchingIndex_of_isTree 1 ⊥ hT).2.2.2.2 (by decide)
  exact ⟨h.2.2.1, h.1, h.2.1⟩

-- On `n = 4`, the star and path attain distinct bounds and are non-isomorphic.
example :
    ¬ Nonempty (SimpleGraph.starGraph (0 : Fin 4) ≃g SimpleGraph.pathGraph 4) := by
  intro ⟨e⟩
  have h4 := (extremal_hosoyaMatchingIndex_of_isTree 4 (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.isTree_starGraph 0)).2.2.2.1 (by decide)
  have hz := h4.mpr ⟨e⟩
  rw [hosoyaMatchingIndex_starGraph] at hz
  exact absurd hz (by decide)

-- A 5-vertex tree with strict intermediate Hosoya index `5 < 7 < 8`, isomorphic to neither.
private def yTree5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)

private instance : DecidableRel yTree5.Adj :=
  inferInstanceAs <| DecidableRel (SimpleGraph.fromRel fun a b : Fin 5 ↦
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 4)).Adj

private theorem yTree5_isTree : yTree5.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun a b ↦ ?_⟩, ?_⟩
  · have h1 : ∀ x : Fin 5, yTree5.Reachable x 1 := fun x ↦ by
      fin_cases x
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact .refl 1
      · exact SimpleGraph.Adj.reachable (by decide)
      · exact (SimpleGraph.Adj.reachable (by decide : yTree5.Adj 3 2)).trans
          (SimpleGraph.Adj.reachable (by decide))
      · exact SimpleGraph.Adj.reachable (by decide)
    exact (h1 a).trans (h1 b).symm
  · rw [← yTree5.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    decide

example : hosoyaMatchingIndex yTree5 = 7 := by
  decide +kernel

example : ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g SimpleGraph.starGraph c)) ∧
    ¬ Nonempty (yTree5 ≃g SimpleGraph.pathGraph 5) := by
  have h := extremal_hosoyaMatchingIndex_of_isTree 5 yTree5 yTree5_isTree
  have hz : hosoyaMatchingIndex yTree5 = 7 := by decide +kernel
  constructor
  · intro hc
    have := ((h.2.2.1 (by decide)).mpr hc).symm.trans hz
    omega
  · intro hp
    have := ((h.2.2.2.1 (by decide)).mpr hp).symm.trans hz
    have hfib : Nat.fib (5 + 1) = 8 := by decide
    omega

end Domains.Chemistry.ChemicalGraphTheory.HosoyaZIndexTests
