/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all Domains.Biology.Phylogenetics.CherryPicking

open Phylogenetics.CherryPicking

namespace Phylogenetics.CherryPickingTest

private def testFork : CherryNet ℕ :=
  {(.inl 0, .inl 1), (.inl 1, .inr 0), (.inl 1, .inr 1)}

-- Both incoming arcs of the reticulation have the same tail.
private def testParallel : CherryNet ℕ :=
  (.inl 1, .inl 2) ::ₘ (.inl 1, .inl 2) ::ₘ
    {(.inl 0, .inl 1), (.inl 1, .inr 1), (.inl 2, .inr 0)}

example : IsPickingNetwork testParallel := by
  refine ⟨⟨Sum.elim id (fun _ => 3), ?_⟩, ?_⟩
  · simp [testParallel]
  · simp [testParallel, multiplicityIn, multiplicityOut]
    decide

example : pickPair ((.inl 1, .inl 2) ::ₘ testParallel) (0, 1) = testParallel := by decide
example : pickingReticulations testParallel = 1 := by decide
example : cherryTaxa testParallel = {0, 1} := by decide
example : pickPair testParallel (0, 1) = testFork := by decide
example : pickPair testParallel (1, 0) = testParallel := by decide
example : pickPair testFork (0, 0) = testFork := by decide
example : pickPair testFork (2, 1) = testFork := by decide
example : pickPair testFork (0, 1) = {(.inl 0, .inr 1)} := by decide

-- The new leaf first creates a fork. Reusing the tree parent and subdividing the stem of
-- taxon zero then gives two copies of the same arc.
example : BuiltBy (false, false, true) 1 [(0, 1), (0, 1)] testParallel := by
  let seed : CherryNet ℕ := {(.inl 0, .inr 1)}
  let split : CherryNet ℕ := {(.inl 0, .inl 1), (.inl 1, .inr 1)}
  let raised : CherryNet ℕ := (.inl 1, .inl 2) ::ₘ
    {(.inl 0, .inl 1), (.inl 1, .inr 1), (.inl 2, .inr 0)}
  refine ⟨testFork, ⟨seed, rfl, by decide, by decide, .inl 1, split,
    Or.inr ⟨by decide, ⟨0, rfl⟩, by decide, by decide, by decide⟩, ?_⟩,
    by decide, by decide, .inl 1, testFork, Or.inl ⟨by decide, by decide, rfl⟩, ?_⟩
  · rw [ite_eq_right (by decide : 0 ∉ cherryTaxa seed)]
    decide
  · rw [ite_eq_left (by decide : 0 ∈ cherryTaxa testFork)]
    exact ⟨.inl 2, raised, Or.inr ⟨by decide, ⟨1, rfl⟩, by decide, by decide, by decide⟩, rfl⟩

example : IsMinimalCPS testParallel [(0, 1), (0, 1)] := by
  refine ⟨?_, ⟨?_, 1, by decide⟩, ?_⟩
  · rintro (_ | ⟨p, _ | ⟨q, A⟩⟩) u B h
    all_goals simp at h
    · obtain ⟨rfl, rfl⟩ := h
      decide
    · obtain ⟨rfl, rfl, rfl⟩ := h
      decide
  · simp only [List.mem_cons, List.not_mem_nil, or_false, or_self, forall_eq]
    decide
  · rintro (_ | ⟨p, _ | ⟨q, A⟩⟩) u B h
    all_goals simp at h
    · obtain ⟨rfl, rfl⟩ := h
      decide
    · obtain ⟨rfl, rfl, rfl⟩ := h
      decide

-- Minimality by length cannot conceal an ineffective pair, even if both taxa occurred
-- in the input. Deleting one unchanged step still reaches exactly the same root arc.
example {X : Type*} [DecidableEq X] {G : CherryNet X} {S : List (X × X)}
    (h : PicksToLeaf G S) (hmin : ∀ T, PicksToLeaf G T → S.length ≤ T.length) :
    EffectivePicks G S := by
  rintro A p B rfl heq
  obtain ⟨hmem, z, hz⟩ := h
  have hshort : PicksToLeaf G (A ++ B) := by
    refine ⟨fun u hu => hmem u ?_, z, ?_⟩
    · rcases List.mem_append.mp hu with hA | hB
      · exact List.mem_append_left _ hA
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hB)
    · simpa only [List.foldl_append, List.foldl_cons, heq] using hz
  have := hmin _ hshort
  simp only [List.length_append, List.length_cons] at this
  omega

example : IsCPS ([] : List (ℕ × ℕ)) := by simp [IsCPS]

example : ¬ IsCPS [(0, 1), (2, 3)] := by
  intro h
  have := (h [] (0, 1) [(2, 3)] rfl).2
  simp at this

end Phylogenetics.CherryPickingTest
