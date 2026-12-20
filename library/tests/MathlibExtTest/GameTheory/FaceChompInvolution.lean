/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FaceChompInvolution
import Mathlib.Tactic

/-! # Tests for face Chomp under reflection -/

open Finset MathlibExt.GameTheory.FaceChompInvolution MetaMathlibExt.SpragueGrundy

-- Two filled triangles share the edge {0,1}; reflection exchanges their apices 2 and 3.
private def book : PreAbstractSimplicialComplex (Fin 4) where
  faces := {s | s.Nonempty ∧ ¬ (2 ∈ s ∧ 3 ∈ s)}
  isRelLowerSet_faces := fun _ hs => ⟨hs.1, fun _ ht hn =>
    ⟨hn, fun hp => hs.2 ⟨ht hp.1, ht hp.2⟩⟩⟩

private theorem finite_book : book.faces.Finite := Set.toFinite _

private def swapApices : Equiv.Perm (Fin 4) := Equiv.swap 2 3
private def spine : Finset (Finset (Fin 4)) := {{0}, {1}, {0,1}}

example : nimber finite_book.toFinset = 2 ∧
    MetaMathlibExt.SpragueGrundy.Equiv (game finite_book.toFinset) (nimHeap 2) := by
  have hi : Function.Involutive swapApices := by intro v; simp [swapApices]
  have hbook : ∀ s ∈ book, s.map swapApices.toEmbedding ∈ book := by
    change ∀ s : Finset (Fin 4), s.Nonempty ∧ ¬ (2 ∈ s ∧ 3 ∈ s) →
      (s.map swapApices.toEmbedding).Nonempty ∧
        ¬ (2 ∈ s.map swapApices.toEmbedding ∧ 3 ∈ s.map swapApices.toEmbedding)
    decide
  have hno : ∀ v, swapApices v ≠ v → {v, swapApices v} ∉ book := by
    change ∀ v : Fin 4, swapApices v ≠ v → ¬ (({v, swapApices v} : Finset _).Nonempty ∧
      ¬ (2 ∈ ({v, swapApices v} : Finset _) ∧ 3 ∈ ({v, swapApices v} : Finset _)))
    decide
  have hsp : finite_book.toFinset.filter (fun s => s.map swapApices.toEmbedding = s) =
      spine := by
    ext s
    rw [mem_filter, finite_book.mem_toFinset]
    exact (by decide : ∀ t : Finset (Fin 4),
      (t.Nonempty ∧ ¬ (2 ∈ t ∧ 3 ∈ t)) ∧ t.map swapApices.toEmbedding = t ↔ t ∈ spine) s
  have h := (face_chomp_fixed_nimber book finite_book swapApices hi hbook hno).2
  rw [hsp] at h
  have val := h.trans (by decide : nimber spine = 2)
  exact ⟨val, val ▸ equiv_heap finite_book.toFinset⟩

-- A move at the shared edge erases both triangles but neither apex nor either endpoint.
example : (chomp finite_book.toFinset {0,1}).card = 8 := by
  let b := (univ : Finset (Finset (Fin 4))).filter fun t => t.Nonempty ∧ ¬ (2 ∈ t ∧ 3 ∈ t)
  have he : finite_book.toFinset = b := by ext t; simp [b, book]
  rw [he]; decide

-- Swapping the two endpoints of a single edge fixes the edge setwise but not its singleton
-- subfaces. Keeping that orphan face alone gives heap one rather than heap two.
example :
    let b : Finset (Finset Bool) := {{false}, {true}, {false,true}}
    let e := Equiv.swap false true
    let f := b.filter (fun s => s.map e.toEmbedding = s)
    ({false,true} : Finset Bool) ∈ f ∧ ({false} : Finset Bool) ∉ f ∧
      nimber b = 2 ∧ nimber f = 1 := by decide
