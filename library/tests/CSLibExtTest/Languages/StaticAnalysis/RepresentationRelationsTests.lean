/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.RepresentationRelations

/-!
# Tests for representation relations of distributive functions

The interpretation of a relation that is no representation relation; the representation
relations of the swap of the two elements of `Fin 2` and of a constant function on `Fin 3`; the
swap read back, composed with itself and followed along a two-layer path; the counterexample with
intersections on `Fin 2`; the complement form for `X ↦ X ∩ {1}`; and a function on `ℕ` that
distributes over binary unions without being read back from its representation relation, which is
why the theorems assume `D` finite.
-/

namespace Cslib.StaticAnalysis.RepresentationRelations.Tests

open scoped SetRel

-- `[[R]]` reads any relation: what `X` and `0` reach, with `0` itself left out.
example : interpRel ({(none, none), (none, some 0), (some 0, some 1)} :
    SetRel (Option (Fin 3)) (Option (Fin 3))) {0} = {0, 1} := by
  ext y
  simp
  omega

private def swap (X : Set (Fin 2)) : Set (Fin 2) := Fin.rev '' X

-- The swap sends each element to the other one; as it sends `∅` to `∅`, the new element reaches
-- only itself.
example : reprRel swap = {(none, none), (some 0, some 1), (some 1, some 0)} := by
  ext ⟨u, v⟩
  rcases u with _ | u <;> rcases v with _ | v <;> simp [swap]
  revert u v
  decide

-- A constant function needs only pairs out of `0`.
example : reprRel (fun _ => {0, 2} : Set (Fin 3) → Set (Fin 3)) =
    {(none, none), (none, some 0), (none, some 2)} := by
  ext ⟨u, v⟩
  rcases u with _ | u <;> rcases v with _ | v <;> simp
  omega

example : (reprRel (fun _ => {0, 2} : Set (Fin 3) → Set (Fin 3))).ncard ≤ 16 := by
  simpa using ncard_reprRel_le (fun _ => {0, 2} : Set (Fin 3) → Set (Fin 3))

example : interpRel (reprRel swap) = swap := interpRel_reprRel fun X Y => Set.image_union _ X Y

-- Composing the swap's relation with itself reads back the identity.
example (X : Set (Fin 2)) : interpRel (reprRel swap ○ reprRel swap) X = X := by
  rw [interpRel_reprRel_comp (f := swap) (g := swap) (fun X Y => Set.image_union _ X Y)
    fun X Y => Set.image_union _ X Y]
  simp [swap, Set.image_image]

private theorem swaps_union : ∀ f ∈ [swap, swap], ∀ X Y, f (X ∪ Y) = f X ∪ f Y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq]
  exact fun X Y => Set.image_union _ X Y

-- The path `0 → 1 → 0` through two layers of the swap's relation puts `0` in the composite.
example : (0 : Fin 2) ∈ [swap, swap].foldl (fun S f => f S) {0} := by
  refine (mem_foldl_iff_exists_path swaps_union {0} 0).2
    ⟨fun i => if i = 1 then some 1 else some 0, by simp, by decide,
      Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> simp [swap]

-- `1` is not in the result of applying the swap twice to `{0}`.
example : (1 : Fin 2) ∉ [swap, swap].foldl (fun S f => f S) {0} := by
  simp [swap]

-- Preserving intersections does not suffice (the function with `f D = {a}`, else `∅`).
open scoped Classical in
example : interpRel (reprRel fun X : Set (Fin 2) => if X = Set.univ then {0} else ∅)
    Set.univ = ∅ :=
  (inter_preserving_interpRel_reprRel_univ_eq_empty (a := 0) (b := 1) (by decide)
    (by simp) fun X hX => by simp [hX]).2.1

-- Complements represent a function that preserves intersections: here `X ↦ X ∩ {1}`.
example (X : Set (Fin 2)) :
    (interpRel (reprRel fun Y => (Yᶜ ∩ {1})ᶜ) Xᶜ)ᶜ = X ∩ {1} :=
  compl_interpRel_reprRel_compl (f := fun Y => Y ∩ {1}) (fun _ _ => Set.inter_inter_distrib_right
    _ _ _) X

-- On an infinite `D` a function can distribute over binary unions without being read back.
open scoped Classical in
example : (∀ X Y : Set ℕ, (if (X ∪ Y).Finite then ∅ else {0}) =
      (if X.Finite then ∅ else {0}) ∪ (if Y.Finite then ∅ else ({0} : Set ℕ))) ∧
    interpRel (reprRel fun X : Set ℕ => if X.Finite then ∅ else {0}) ≠
      fun X : Set ℕ => if X.Finite then ∅ else {0} := by
  refine ⟨fun X Y => ?_, fun h => ?_⟩
  · by_cases hX : X.Finite <;> by_cases hY : Y.Finite <;> simp [Set.finite_union, hX, hY]
  · have h' := congrFun h Set.univ
    have hl : interpRel (reprRel fun X : Set ℕ => if X.Finite then ∅ else {0}) Set.univ = ∅ := by
      ext y
      simp
    rw [hl] at h'
    split_ifs at h' with hfin
    · exact Set.infinite_univ hfin
    · exact Set.singleton_ne_empty 0 h'.symm

end Cslib.StaticAnalysis.RepresentationRelations.Tests
