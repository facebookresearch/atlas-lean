/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexForTrees
import Mathlib.Tactic.FinCases

namespace Domains.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexTests

open MetaMathlibExt.Complexity.NPComplete.MinimumWienerConnector (wienerIndex)
open WantedExt.Chemistry.ChemicalGraphTheory

/-!
# Tests for the Entringer–Jackson–Snyder extremal Wiener index theorem for trees
-/

example : wienerIndex (SimpleGraph.starGraph (0 : Fin 1)) Finset.univ = 0 :=
  wienerIndex_starGraph 1 0

example : wienerIndex (SimpleGraph.starGraph (2 : Fin 5)) Finset.univ = 16 :=
  wienerIndex_starGraph 5 2

example : wienerIndex (SimpleGraph.pathGraph 4) Finset.univ = 10 ∧
    6 * (4 + 1).choose 3 = (4 - 1) * 4 * (4 + 1) := by
  have h := wienerIndex_pathGraph 4
  exact ⟨by simpa [show (4 + 1).choose 3 = 10 by decide] using h.1, h.2⟩

example : wienerIndex (SimpleGraph.pathGraph 5) Finset.univ = 20 ∧
    6 * (5 + 1).choose 3 = (5 - 1) * 5 * (5 + 1) := by
  have h := wienerIndex_pathGraph 5
  exact ⟨by simpa [show (5 + 1).choose 3 = 20 by decide] using h.1, h.2⟩

-- Verify the `n = 1` tree extremality bounds and equalities.
example :
    let T : SimpleGraph (Fin 1) := ⊥
    wienerIndex T Finset.univ = 0 ∧
      (∃ c : Fin 1, Nonempty (T ≃g SimpleGraph.starGraph c)) ∧
      Nonempty (T ≃g SimpleGraph.pathGraph 1) := by
  have hT : (⊥ : SimpleGraph (Fin 1)).IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun a b ↦ by fin_cases a; fin_cases b; exact .refl 0⟩, ?_⟩
    rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Nat.card_fin]
    simp
  have h := (extremal_wienerIndex_of_isTree 1 ⊥ hT).2.2.2.2 (by decide)
  exact ⟨h.2.2.1, h.1, h.2.1⟩

-- On `n = 4`, the star and path attain distinct bounds (`9 < 10`) and are non-isomorphic.
example :
    ¬ Nonempty (SimpleGraph.starGraph (0 : Fin 4) ≃g SimpleGraph.pathGraph 4) := by
  intro ⟨e⟩
  have h4 := (extremal_wienerIndex_of_isTree 4 (SimpleGraph.starGraph (0 : Fin 4))
    (SimpleGraph.isTree_starGraph 0)).2.2.2.1 (by decide)
  have hw := h4.mpr ⟨e⟩
  rw [wienerIndex_starGraph] at hw
  exact absurd hw (by decide)

-- A 5-vertex tree (`Y`-tree) with strict intermediate Wiener index `16 < 18 < 20`.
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

example : 16 < wienerIndex yTree5 Finset.univ ∧ wienerIndex yTree5 Finset.univ < 20 ∧
    ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g SimpleGraph.starGraph c)) ∧
    ¬ Nonempty (yTree5 ≃g SimpleGraph.pathGraph 5) := by
  have h := extremal_wienerIndex_of_isTree 5 yTree5 yTree5_isTree
  have hne_s : ¬ (∃ c : Fin 5, Nonempty (yTree5 ≃g SimpleGraph.starGraph c)) := by
    rintro ⟨c, ⟨e⟩⟩
    have h4 : (SimpleGraph.starGraph c).degree c = 4 := by
      fin_cases c <;> decide
    rw [← e.symm.degree_eq] at h4
    have hle : ∀ j : Fin 5, yTree5.degree j ≤ 3 := fun j ↦ by
      fin_cases j <;> decide
    exact absurd h4 (by have := hle (e.symm c); omega)
  have hne_p : ¬ Nonempty (yTree5 ≃g SimpleGraph.pathGraph 5) := by
    rintro ⟨e⟩
    have hc : (SimpleGraph.pathGraph 5).degree (e 1) = 3 := by
      rw [e.degree_eq]
      decide
    have hle : ∀ j : Fin 5, (SimpleGraph.pathGraph 5).degree j ≤ 2 := by
      intro j
      fin_cases j <;> decide
    exact absurd hc (by have := hle (e 1); omega)
  have hlb := (h.2.2.1 (by decide)).not.mpr hne_s
  have hub := (h.2.2.2.1 (by decide)).not.mpr hne_p
  have h6 : (5 + 1).choose 3 = 20 := by decide
  exact ⟨by omega, by omega, hne_s, hne_p⟩

end Domains.Chemistry.ChemicalGraphTheory.ExtremalWienerIndexTests
