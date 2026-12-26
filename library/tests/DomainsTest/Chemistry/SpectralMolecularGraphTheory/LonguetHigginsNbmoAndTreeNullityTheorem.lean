/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullityTheorem
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Longuet–Higgins nonbonding-orbital bound and the nullity of forests: tests

Wrapper checks verifying the `WantedExt.Chemistry.SpectralMolecularGraphTheory` statements on the
empty graph, the unbalanced star `K_{1,3}`, and the sharpness witnesses `C_4` and `K_3`.
-/

@[expose] public section

namespace DomainsTest.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullity

open Domains.Chemistry.SpectralMolecularGraphTheory
open WantedExt.Chemistry.SpectralMolecularGraphTheory

-- Wrapper check on the empty graph `⊥ : SimpleGraph Empty`.
private theorem empty_nullity :
    (Fintype.card Empty : ℤ) - 2 * (matchingNumber (⊥ : SimpleGraph Empty) : ℤ) ≤
      (nullity (⊥ : SimpleGraph Empty) : ℤ) ∧
    (nullity (⊥ : SimpleGraph Empty) : ℤ) =
      (Fintype.card Empty : ℤ) - 2 * (matchingNumber (⊥ : SimpleGraph Empty) : ℤ) :=
  ⟨(longuetHiggins_nullity_ge (⊥ : SimpleGraph Empty) ∅
      ⟨disjoint_compl_right, fun {_ _} h ↦ False.elim h⟩).1,
    (forest_nullity_eq (⊥ : SimpleGraph Empty)).1 SimpleGraph.isAcyclic_bot⟩

-- Wrapper check on the unbalanced star `K_{1,3}` on `Fin 4`.
private theorem star4_nullity_lower :
    2 ≤ nullity (SimpleGraph.starGraph (0 : Fin 4)) ∧
    ((nullity (SimpleGraph.starGraph (0 : Fin 4)) : ℤ) =
      (4 : ℤ) - 2 * (matchingNumber (SimpleGraph.starGraph (0 : Fin 4)) : ℤ)) := by
  let S : Finset (Fin 4) := {0}
  have hbip : (SimpleGraph.starGraph (0 : Fin 4)).IsBipartiteWith (S : Set (Fin 4))
      (S : Set (Fin 4))ᶜ := by
    refine ⟨disjoint_compl_right, fun {u v} huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> simp_all [S, SimpleGraph.starGraph_adj]
  have hge := (longuetHiggins_nullity_ge (SimpleGraph.starGraph (0 : Fin 4)) S hbip).2
  have hlow := (longuetHiggins_nullity_ge (SimpleGraph.starGraph (0 : Fin 4)) S hbip).1
  have hS1 : S.card = 1 := by decide
  have hS2 : Sᶜ.card = 3 := by decide
  rw [hS1, hS2, Fintype.card_fin] at hge
  rw [Fintype.card_fin] at hlow
  have hfor := (forest_nullity_eq (SimpleGraph.starGraph (0 : Fin 4))).1
    (SimpleGraph.isTree_starGraph 0).isAcyclic
  rw [Fintype.card_fin] at hfor
  norm_num at hge
  exact ⟨by omega, hfor⟩

-- Direct sanity check of `nullity_hypotheses_needed`.
private theorem check_hypotheses_needed :
    matchingNumber (SimpleGraph.cycleGraph 4) = 2 ∧ nullity (SimpleGraph.cycleGraph 4) = 2 ∧
    matchingNumber (⊤ : SimpleGraph (Fin 3)) = 1 ∧ nullity (⊤ : SimpleGraph (Fin 3)) = 0 :=
  nullity_hypotheses_needed.2.2

end DomainsTest.Chemistry.SpectralMolecularGraphTheory.LonguetHigginsNbmoAndTreeNullity
