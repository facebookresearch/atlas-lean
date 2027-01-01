/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.SimpleGraph.EstradaIndex

/-!
# Estrada index extremal theorem tests

Checks `SimpleGraph.estradaIndex`, `SimpleGraph.estradaIndex_pathGraph`,
`SimpleGraph.estradaIndex_starGraph`, and `SimpleGraph.extremal_estradaIndex_of_isTree` on small
paths and stars (`n = 0..4`), reusing `SimpleGraph.isTree_starGraph`.
-/

@[expose] public section

namespace SimpleGraph.EstradaIndexTest

example : (pathGraph 0).estradaIndex = 0 := by
  rw [estradaIndex_pathGraph 0]
  simp

example : (pathGraph 1).estradaIndex = 1 := by
  rw [estradaIndex_pathGraph 1]
  simp
  norm_num [Real.cos_pi_div_two]

example : (starGraph (0 : Fin 2)).estradaIndex = Real.exp 1 + Real.exp (-1) := by
  rw [estradaIndex_starGraph (0 : Fin 2) (by simp)]
  simp only [Fintype.card_fin]
  norm_num [Real.cosh_eq]
  ring

example : (starGraph (0 : Fin 3)).estradaIndex =
    Real.exp (Real.sqrt 2) + Real.exp (-Real.sqrt 2) + 1 := by
  rw [estradaIndex_starGraph (0 : Fin 3) (by simp)]
  simp only [Fintype.card_fin]
  norm_num [Real.cosh_eq]
  ring

example :
    (pathGraph 3).estradaIndex = (starGraph (0 : Fin 3)).estradaIndex ∧
      Nonempty (starGraph (0 : Fin 3) ≃g pathGraph 3) := by
  have h := extremal_estradaIndex_of_isTree (starGraph (0 : Fin 3)) 0 (isTree_starGraph 0)
  have h1 : (pathGraph 3).estradaIndex = (starGraph (0 : Fin 3)).estradaIndex := by
    rw [estradaIndex_pathGraph 3, estradaIndex_starGraph (0 : Fin 3) (by simp)]
    simp only [Fintype.card_fin]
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
  obtain ⟨e⟩ := (h.2.2.2.2 (by simp)).1
  exact ⟨h1, ⟨e.trans
    { toEquiv := finCongr (Fintype.card_fin 3)
      map_rel_iff' := fun {a b} => by simp [pathGraph_adj] }⟩⟩

example : (pathGraph 4).estradaIndex < (starGraph (0 : Fin 4)).estradaIndex := by
  have h := extremal_estradaIndex_of_isTree (starGraph (0 : Fin 4)) 0 (isTree_starGraph 0)
  have hP : (pathGraph (Fintype.card (Fin 4))).estradaIndex = (pathGraph 4).estradaIndex := by
    rw [estradaIndex_pathGraph, estradaIndex_pathGraph, Fintype.card_fin]
  have h1 : (pathGraph 4).estradaIndex ≤ (starGraph (0 : Fin 4)).estradaIndex :=
    hP ▸ h.1
  refine lt_of_le_of_ne h1 fun heq => ?_
  obtain ⟨e₀⟩ := (h.2.2.1 (by simp)).mp (heq.symm.trans hP.symm)
  let e : starGraph (0 : Fin 4) ≃g pathGraph 4 := e₀.trans
    { toEquiv := finCongr (Fintype.card_fin 4)
      map_rel_iff' := fun {a b} => by simp [pathGraph_adj] }
  have hdeg3 : (starGraph (0 : Fin 4)).degree 0 = 3 := by
    rw [degree_starGraph_center, Fintype.card_fin]
  have hdeg_le : (pathGraph 4).degree (e 0) ≤ 2 := by
    have hall : ∀ v : Fin 4, (pathGraph 4).degree v ≤ 2 := by
      intro v; fin_cases v <;> decide
    exact hall (e 0)
  have hdeg_eq : (pathGraph 4).degree (e 0) = (starGraph (0 : Fin 4)).degree 0 := e.degree_eq 0
  omega

end SimpleGraph.EstradaIndexTest
