/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SpernerParity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! # A triangulated triangle with three fully labelled cells -/

open Finset MathlibExt.Combinatorics.SpernerParity

-- Cone three consecutive base edges to a common apex. The two intermediate base vertices
-- have two-color carriers; they do not lie on either of the other ambient edges.
private def triangles : Finset (Finset (Fin 5)) := {{0, 1, 4}, {1, 2, 4}, {2, 3, 4}}
private def isFace (t : Finset (Fin 5)) : Prop := t.Nonempty ∧ ∃ e ∈ triangles, t ⊆ e
private instance (t : Finset (Fin 5)) : Decidable (isFace t) := by unfold isFace; infer_instance

private def fan : AbstractSimplicialComplex (Fin 5) where
  faces := {t | isFace t}
  isRelLowerSet_faces := by
    intro t ht
    obtain ⟨hne, e, he, hte⟩ := ht
    exact ⟨hne, fun s hst hs => ⟨hs, e, he, hst.trans hte⟩⟩
  singleton_mem := by
    change ∀ v : Fin 5, isFace {v}
    decide

private def carriers : Fin 5 → Finset (Fin 3) := ![{0}, {0, 1}, {0, 1}, {1}, {2}]
private def alternating : Fin 5 → Fin 3 := ![0, 1, 0, 1, 2]
private def constantMiddle : Fin 5 → Fin 3 := ![0, 0, 0, 1, 2]

private def cells (F : Finset (Fin 3)) (k : ℕ) : Finset (Finset (Fin 5)) :=
  univ.filter fun t => (t = ∅ ∨ isFace t) ∧ t.biUnion carriers ⊆ F ∧ t.card = k

private theorem cells_eq (F : Finset (Fin 3)) (k : ℕ) : layer fan carriers F k = cells F k := by
  classical
  ext t
  simp only [layer, cells, mem_filter, mem_univ, true_and]
  rfl

-- All hereditary incidence conditions, including those on the three edges, are checked here.
private theorem fan_incidence : HasSimplexIncidence fan carriers univ := by
  unfold HasSimplexIncidence
  simp_rw [cells_eq]
  decide

example : Odd (((topCells fan carriers univ).filter fun t => t.image alternating = univ).card) :=
  odd_fully_labelled fan carriers univ fan_incidence alternating (by decide)

-- Oddness need not mean uniqueness. Changing only one interior base label changes three to one.
example : ((topCells fan carriers univ).filter fun t => t.image alternating = univ).card = 3 ∧
    ((topCells fan carriers univ).filter fun t => t.image constantMiddle = univ).card = 1 := by
  have hm : ∀ t, Maximal (fun u => u ∈ cells univ u.card) t ↔ t ∈ cells univ 3 := by
    unfold Maximal
    decide
  have he : topCells fan carriers univ = cells univ 3 := by
    classical
    ext t
    simp only [topCells, mem_filter, mem_univ, true_and, cells_eq]
    exact hm t
  rw [he]
  decide
