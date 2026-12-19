/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.HoneycombWalkCount
public import MathlibExt.Combinatorics.HoneycombSAW.Walks

/-!
# Direction words and vertex lists count the same walks

A self-avoiding direction word determines the list of its visited vertices, and this is a
bijection onto the self-avoiding vertex lists from the origin.
-/

@[expose] public section

namespace Combinatorics.HoneycombSAW

open MathlibExt.Combinatorics
open HoneycombConnectiveConstantWanted.Combinatorics.HoneycombConnectiveConstant

open Combinatorics.HoneycombBridge

/-- The vertices of a direction word, in order, are its partial walks from the origin. -/
theorem ofFn_vertexAt {n : ℕ} (w : Fin n → Fin 3) :
    List.ofFn (vertexAt w) = List.scanl step origin (List.ofFn w) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_ofFn, List.getElem_scanl]
  rfl

theorem isSelfAvoiding_iff_nodup {n : ℕ} (w : Fin n → Fin 3) :
    IsSelfAvoiding w ↔ (List.ofFn (vertexAt w)).Nodup := by
  rw [List.nodup_ofFn, IsSelfAvoiding, visitedVertices]
  constructor
  · intro h
    have : (Finset.univ.image (vertexAt w)).card = (Finset.univ : Finset (Fin (n + 1))).card := by
      rw [h, Finset.card_univ, Fintype.card_fin]
    rwa [Finset.card_image_iff, Finset.coe_univ, Set.injOn_univ] at this
  · intro h
    rw [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin]

/-- The walk of a self-avoiding direction word. -/
noncomputable def wordWalk {n : ℕ} (w : {w : Fin n → Fin 3 // IsSelfAvoiding w}) : SAW n :=
  ⟨List.ofFn (vertexAt w.1), List.length_ofFn,
    by rw [ofFn_vertexAt, List.head?_scanl],
    ⟨(isSelfAvoiding_iff_nodup w.1).1 w.2, by rw [ofFn_vertexAt]; exact isChain_scanl_step _ _⟩⟩

theorem wordWalk_bijective (n : ℕ) : Function.Bijective (wordWalk (n := n)) := by
  constructor
  · intro a b h
    have h₁ : List.ofFn (vertexAt a.1) = List.ofFn (vertexAt b.1) := congrArg Subtype.val h
    rw [ofFn_vertexAt, ofFn_vertexAt] at h₁
    have h₂ := congrArg stepDirections h₁
    rw [stepDirections_scanl_step, stepDirections_scanl_step] at h₂
    exact Subtype.ext (List.ofFn_injective h₂)
  · intro s
    have hs : List.ofFn (vertexAt s.word) = s.1 := by
      rw [ofFn_vertexAt, s.ofFn_word, scanl_step_stepDirections_of_head s.2.2.1 s.2.2.2.2]
    refine ⟨⟨s.word, (isSelfAvoiding_iff_nodup _).2 (hs ▸ s.2.2.2.1)⟩, ?_⟩
    exact Subtype.ext hs

theorem walkCount_eq_sawCount (n : ℕ) : walkCount n = sawCount n := by
  rw [walkCount, sawCount, ← Nat.card_eq_of_bijective _ (wordWalk_bijective n),
    Nat.card_eq_fintype_card, Fintype.card_subtype]

end Combinatorics.HoneycombSAW
