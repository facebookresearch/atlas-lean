/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.ChemicalGraphTheory.ExtremalEstradaIndexForTrees
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Extremal Estrada index for trees

Checks instantiating `estradaSpectralIndex_pathGraph`, `estradaSpectralIndex_starGraph`, and
`extremal_estradaSpectralIndex_of_isTree` on small paths and stars (`n = 0..4`), including exact
small-`n` evaluations, the `n = 3` path/star isomorphism and spectral index equality, and the
strict inequality `EE(P_4) < EE(S_4)` for `n = 4`.
-/

@[expose] public section

namespace DomainsTest.Chemistry.ChemicalGraphTheory

open Domains.Chemistry.ChemicalGraphTheory
open WantedExt.Chemistry.ChemicalGraphTheory

example : estradaSpectralIndex (SimpleGraph.pathGraph 0) = 0 := by
  rw [estradaSpectralIndex_pathGraph 0]
  simp

example : estradaSpectralIndex (SimpleGraph.pathGraph 1) = 1 := by
  rw [estradaSpectralIndex_pathGraph 1]
  simp
  norm_num [Real.cos_pi_div_two]

example : estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 2)) =
    Real.exp 1 + Real.exp (-1) := by
  rw [estradaSpectralIndex_starGraph 2 0 (by decide)]
  norm_num [Real.cosh_eq]
  ring

example : estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 3)) =
    Real.exp (Real.sqrt 2) + Real.exp (-Real.sqrt 2) + 1 := by
  rw [estradaSpectralIndex_starGraph 3 0 (by decide)]
  norm_num [Real.cosh_eq]
  ring

private theorem star_connected {n : ℕ} (r : Fin n) :
    (SimpleGraph.starGraph r).Connected := by
  refine { preconnected := fun a b => ?_, nonempty := ⟨r⟩ }
  suffices h : ∀ w : Fin n, (SimpleGraph.starGraph r).Reachable r w from
    (h a).symm.trans (h b)
  intro w
  by_cases hw : w = r
  · subst hw; rfl
  · exact ⟨SimpleGraph.Walk.cons
      (SimpleGraph.starGraph_adj.mpr ⟨Ne.symm hw, Or.inl rfl⟩) .nil⟩

private theorem star_isTree {n : ℕ} (r : Fin n)
    (hcard : (SimpleGraph.starGraph r).edgeFinset.card + 1 = n) :
    (SimpleGraph.starGraph r).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨star_connected r, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hcard

example :
    estradaSpectralIndex (SimpleGraph.pathGraph 3) =
      estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 3)) ∧
    Nonempty (SimpleGraph.starGraph (0 : Fin 3) ≃g SimpleGraph.pathGraph 3) := by
  have h := extremal_estradaSpectralIndex_of_isTree 3
    (SimpleGraph.starGraph 0) 0 (star_isTree (0 : Fin 3) (by decide))
  refine ⟨?_, (h.2.2.2.2 (by omega)).1⟩
  rw [estradaSpectralIndex_pathGraph 3, estradaSpectralIndex_starGraph 3 0 (by decide)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  have h0 : 2 * Real.cos (Real.pi * (0 + 1) / (3 + 1)) = Real.sqrt 2 := by
    rw [show Real.pi * (0 + 1) / (3 + 1) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    ring
  have h1 : 2 * Real.cos (Real.pi * (1 + 1) / (3 + 1)) = 0 := by
    rw [show Real.pi * (1 + 1) / (3 + 1) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  have h2 : 2 * Real.cos (Real.pi * (2 + 1) / (3 + 1)) = -Real.sqrt 2 := by
    rw [show Real.pi * (2 + 1) / (3 + 1) = Real.pi - Real.pi / 4 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  rw [h0, h1, h2]
  norm_num [Real.cosh_eq]
  ring

example :
    estradaSpectralIndex (SimpleGraph.pathGraph 4) <
      estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 4)) := by
  have h := extremal_estradaSpectralIndex_of_isTree 4
    (SimpleGraph.starGraph 0) 0 (star_isTree (0 : Fin 4) (by decide))
  refine lt_of_le_of_ne h.1 fun heq => ?_
  obtain ⟨e⟩ := (h.2.2.1 (by omega)).mp heq.symm
  have hdeg3 : (SimpleGraph.starGraph (0 : Fin 4)).degree 0 = 3 := by decide
  have hdeg_le : (SimpleGraph.pathGraph 4).degree (e 0) ≤ 2 := by
    have hall : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ≤ 2 := by
      intro v; fin_cases v <;> decide
    exact hall (e 0)
  have hdeg_eq : (SimpleGraph.pathGraph 4).degree (e 0) =
      (SimpleGraph.starGraph (0 : Fin 4)).degree 0 := e.degree_eq 0
  omega

end DomainsTest.Chemistry.ChemicalGraphTheory
