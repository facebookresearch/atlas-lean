/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.ChemicalGraphTheory.ExtremalEstradaIndexForTrees
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Extremal Estrada index for trees

Wrapper tests for `WantedExt.Chemistry.ChemicalGraphTheory` theorems on small paths and stars
(`n = 0..4`), reusing `SimpleGraph.isTree_starGraph`.
-/

@[expose] public section

namespace DomainsTest.Chemistry.ChemicalGraphTheory

open Domains.Chemistry.ChemicalGraphTheory
open WantedExt.Chemistry.ChemicalGraphTheory

example : estradaSpectralIndex (SimpleGraph.pathGraph 0) = 0 := by
  rw [estradaSpectralIndex_pathGraph 0]
  simp

example : estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 2)) =
    Real.exp 1 + Real.exp (-1) := by
  rw [estradaSpectralIndex_starGraph 2 0 (by decide)]
  norm_num [Real.cosh_eq]
  ring

example :
    estradaSpectralIndex (SimpleGraph.pathGraph 3) =
      estradaSpectralIndex (SimpleGraph.starGraph (0 : Fin 3)) ∧
    Nonempty (SimpleGraph.starGraph (0 : Fin 3) ≃g SimpleGraph.pathGraph 3) := by
  have h := extremal_estradaSpectralIndex_of_isTree 3
    (SimpleGraph.starGraph 0) 0 (SimpleGraph.isTree_starGraph 0)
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
    (SimpleGraph.starGraph 0) 0 (SimpleGraph.isTree_starGraph 0)
  refine lt_of_le_of_ne h.1 fun heq => ?_
  obtain ⟨e⟩ := (h.2.2.1 (by omega)).mp heq.symm
  have hdeg3 : (SimpleGraph.starGraph (0 : Fin 4)).degree 0 = 3 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  have hdeg_le : (SimpleGraph.pathGraph 4).degree (e 0) ≤ 2 := by
    have hall : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ≤ 2 := by
      intro v; fin_cases v <;> decide
    exact hall (e 0)
  have hdeg_eq : (SimpleGraph.pathGraph 4).degree (e 0) =
      (SimpleGraph.starGraph (0 : Fin 4)).degree 0 := e.degree_eq 0
  omega

end DomainsTest.Chemistry.ChemicalGraphTheory
