/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Matching
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! # Tests for contracting paths between alternating matchings -/

open Equiv Equiv.Perm
open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open Cslib.Complexity.PermutationConsensus.ClosestSearch

-- A single choice on a wheel of six vertices determines all three pairs.
example (a : Perm (Fin 3)) (h : ∀ i, a i = i ∨ a i = finRotate 3 i)
    (h₀ : a 0 = 1) : a 2 = 0 := by
  rcases matching_on_orbit h 0 with hoff | hon
  · exact ((by decide : (1 : Fin 3) ≠ 0) (h₀.symm.trans (hoff 0 .rfl))).elim
  · exact hon 2 ⟨2, rfl⟩

-- With all switches off we have two triangles. Swapping the two marked successors
-- joins them through one four-point wheel. The two triangles have no other contacts.
example :
    let e : Fin 2 ↪ Fin 2 × Fin 3 := ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩
    let p : Perm (Fin 2 × Fin 3) := Equiv.prodCongr (Equiv.refl (Fin 2)) (finRotate 3)
    let w : Perm (Fin 2) := swap 0 1
    ∃ u : Perm (Fin 2 × Fin 3), u.IsCycleOn Set.univ ∧ ∀ x,
      (u x = p x ∨ u x = p (w.viaEmbedding e x)) ∨
      (x = p (u x) ∨ x = p (w.viaEmbedding e (u x))) := by
  intro e p w
  have gap : ∀ i, p (e i) ∉ Set.range e ∧ p (p (e i)) ∉ Set.range e := by
    intro i
    constructor <;> rintro ⟨j, hj⟩
    · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd hj)
    · exact (by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.snd hj)
  have hr : HasFirstReturn p e 1 := by
    intro i
    refine ⟨3, by decide, rfl, fun k hk hl => ?_⟩
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl
    · exact (gap i).1
    · exact (gap i).2
  have hit : ∀ x, ∃ i, p.SameCycle x (e i) := by
    rintro ⟨i, j⟩
    refine ⟨i, ?_⟩
    fin_cases j
    · exact .rfl
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
  apply (cycle_iff_matching w (by decide) hr hit gap).mpr
  refine ⟨w, fun _ => .inr rfl, ?_⟩
  have h : ({0, 1} : Set (Fin 2)) = Set.univ := Set.eq_univ_of_forall (by decide)
  rw [mul_one, ← h]
  exact isCycleOn_swap

-- With one mark on each fixed point the return is immediate.
example (w : Perm (Fin 2)) :
    (∃ a : Perm (Fin 2), (∀ i, a i = i ∨ a i = w.viaEmbedding (Function.Embedding.refl _) i) ∧
      (a * 1).IsCycleOn Set.univ) ↔
    ∃ a : Perm (Fin 2), (∀ i, a i = i ∨ a i = w i) ∧ (a * 1).IsCycleOn Set.univ :=
  matching_iff_return w (fun _ => ⟨1, by decide, rfl, fun t ht ht' => by omega⟩)
    (fun x => ⟨x, .rfl⟩)
