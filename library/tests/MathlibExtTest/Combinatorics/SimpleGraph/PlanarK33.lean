/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.PlanarK33

/-! # Tests for planar graphs and subdivisions of `K₃,₃` -/

open SimpleGraph

private lemma sum_injective : Function.Injective (Sum.elim Sum.inl Sum.inr : Fin 3 ⊕ Fin 3 → _) :=
  Sum.elim_inl_inr (α := Fin 3) (β := Fin 3) ▸ Function.injective_id

-- `K₃,₃` is not planar: its nine edges meet only at common ends.
example : ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsPlanar := fun h =>
  h.not_subdivision_K33 sum_injective
    (fun i j => (show (completeBipartiteGraph _ _).Adj (.inl i) (.inr j) by simp).toWalk) (by simp)

-- The graph may be infinite.
example : ¬ (completeBipartiteGraph ℕ ℕ).IsPlanar := fun h =>
  h.not_subdivision_K33 (a := fun i => .inl i) (b := fun j => .inr j)
    (by rintro (i | i) (j | j) h <;> simp_all [Fin.ext_iff])
    (fun i j => (show (completeBipartiteGraph ℕ ℕ).Adj (.inl i) (.inr j) by simp).toWalk)
    (by simp [Fin.ext_iff])

-- `K₃,₃` with a new vertex `.inr (i, j)` on every edge, so that the nine walks have length two.
private def subdivided : SimpleGraph ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3) :=
  fromRel fun u v => ∃ i j, v = .inr (i, j) ∧ (u = .inl (.inl i) ∨ u = .inl (.inr j))

private lemma adj_left (i j : Fin 3) : subdivided.Adj (.inl (.inl i)) (.inr (i, j)) := by
  simp [subdivided]

private lemma adj_right (i j : Fin 3) : subdivided.Adj (.inr (i, j)) (.inl (.inr j)) := by
  simp [subdivided]

example : ¬ subdivided.IsPlanar := fun h =>
  h.not_subdivision_K33 (a := fun i => .inl (.inl i)) (b := fun j => .inl (.inr j))
    (by rintro (i | i) (j | j) h <;> simp_all)
    (fun i j => .cons (adj_left i j) (.cons (adj_right i j) .nil)) (by simp)

-- The ends of the nine walks may coincide: for nine constant walks the common vertex is that end.
example (G : SimpleGraph (Fin 1)) (h : G.IsPlanar) :
    ∃ i j k l : Fin 3, i ≠ k ∧ j ≠ l ∧ ∃ v, v ∈ (Walk.nil : G.Walk 0 0).support ∧
      v ∈ (Walk.nil : G.Walk 0 0).support :=
  h.exists_mem_support_inter (a := fun _ => 0) (b := fun _ => 0) fun _ _ => .nil
