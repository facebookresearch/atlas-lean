/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.TriangulationMoves

open Geometry MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open MathlibExt.Topology.TriangulationMoves

variable {T K L : Code} {hT : IsSimplicialComplex T}

-- The realization of the reference complex admits the identity PL homeomorphism.
example (h : IsSimplicialComplex T) : Triangulates h T := by
  classical
  have hi : IsPiecewiseAffine (id : realization h → realization h) := by
    let a : ℕ → ℕ → ℝ := fun i => ⇑(Finsupp.single i (1 : ℝ))
    refine ⟨(T.erase ∅).image (fun s => s.image a), ?_,
      fun _ _ => ⟨AffineMap.id ℝ _, fun _ _ => rfl⟩⟩
    simp only [realization, SimplicialComplex.space, Set.image_iUnion, LinearMap.image_convexHull]
    ext x
    simp [SimplicialComplex.onFinsupp, SimplicialComplex.ofAffineIndependent,
      PreAbstractSimplicialComplex.map, a, Finset.nonempty_iff_ne_empty, and_comm, Set.image_image]
  exact ⟨h, Homeomorph.refl _, hi, hi⟩

-- An edge contributes both its vertices and the edge itself, but not the empty face.
example : size ({0, 1} : Finset ℕ).powerset = 3 := by decide

-- The size bound is independent of the representative.
example (h : Isomorphic K L) : size K = size L := by
  obtain ⟨e, rfl⟩ := h
  have h0 : e.finsetCongr.toEmbedding ∅ = ∅ := by simp
  unfold size
  rw [← Finset.card_map e.finsetCongr.toEmbedding (s := K.erase ∅), Finset.map_erase, h0]

-- Relabeling alone takes zero moves.
example (M : MoveSystem hT) : M.Within 0 K L ↔ Isomorphic K L := by simp [MoveSystem.Within]

-- A change of vertex labels is free even when the two codes differ.
example (M : MoveSystem hT) : M.Within 0 {∅, {3}} {∅, {9}} := by
  refine ⟨[], le_rfl, .singleton _, Equiv.swap 3 9, ?_⟩
  simp

-- A rule on representatives applies to the entire pair of isomorphism classes.
example {A B : Code} (h : Isomorphic K A) (h' : Isomorphic B L) :
    Step {fun X Y => X = A ∧ Y = B} K L :=
  ⟨_, Finset.mem_singleton_self _, A, B, h, ⟨rfl, rfl⟩, h'⟩

-- Two moves impose no size comparison between the intermediate complex and the endpoints.
example (M : MoveSystem hT) {P : Code} (hP : Triangulates hT P) (hL : Triangulates hT L)
    (h₁ : Step M.moves K P) (h₂ : Step M.moves P L) : M.Within 2 K L :=
  ⟨[P, L], le_rfl, by simp [List.isChain_cons_cons, h₁, h₂, hP, hL], Equiv.refl _, by simp⟩

private def noMoves (h : IsSimplicialComplex T) : MoveSystem h where
  moves := ∅
  neighbors := fun _ => Part.some []
  effective := (Computable.const ([] : List Code)).partrec
  enumerates _ _ := ⟨[], Part.mem_some _, by simp [Step]⟩

-- With no rules, a computable bound exists exactly when relabeling always suffices.
example (h : IsSimplicialComplex T) : (noMoves h).IsComputationallyErgodic ↔
    ∀ K L, Triangulates h K → Triangulates h L → Isomorphic K L := by
  constructor
  · rintro ⟨r, _, hr⟩ K L hK hL
    obtain ⟨p, _, hp, he⟩ :=
      hr (max (size K) (size L)) K L hK hL (le_max_left _ _) (le_max_right _ _)
    cases p with
    | nil => exact he
    | cons => simp [List.isChain_cons_cons, noMoves, Step] at hp
  · exact fun hall => ⟨fun _ => 0, Computable.const _, fun _ K L hK hL _ _ =>
      ⟨[], le_rfl, .singleton _, hall K L hK hL⟩⟩
