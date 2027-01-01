/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.Phylo2Vec

/-!
# Phylo2Vec on small leaf sets
-/

namespace DomainsTest.Biology.Phylogenetics.Phylo2Vec

open WantedExt.Biology.Phylo2VecWanted
open MathlibExt.Biology.Phylogenetics.TreeCount

-- The initial cherry is the unique topology, and it has a birth history.
example : Nat.card (RootedBinaryTree (Finset.range 2)) = 1 ∧
    Nat.card {T : RootedBinaryTree (Finset.range 2) // BirthTree 2 T} = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, two, _⟩ := phylo2Vec_bijection 2 le_rfl
  exact (two rfl).2.2

-- Three leaves already suffice for a topology that has a code but no birth history.
example : ∃ v : IntegerVectors 3, ∃ T : RootedBinaryTree (Finset.range 3),
    Encodes 3 v T ∧ ¬ BirthTree 3 T := by
  obtain ⟨f, spec, bij, _, _, _, _, birth, _, _, proper, _⟩ :=
    phylo2Vec_bijection 3 (by decide)
  obtain ⟨T, hT⟩ := not_forall.mp (proper le_rfl).2
  obtain ⟨v, rfl⟩ := bij.surjective T
  exact ⟨v, f v, (spec v _).mp rfl, fun h => hT ⟨⟨v, (birth v).mp h⟩, rfl⟩⟩

-- On four leaves the two nonconstant coordinates contribute two and four neighbors.
example (T : RootedBinaryTree (Finset.range 4)) :
    Nat.card (RootedBinaryTree (Finset.range 4)) = 15 ∧
    Nat.card {U : RootedBinaryTree (Finset.range 4) // BirthTree 4 U} = 6 ∧
    Nat.card {U : RootedBinaryTree (Finset.range 4) // RegraftLike 4 T U} = 6 := by
  obtain ⟨_, _, _, _, _, _, total, _, _, births, _, _, _, degree, _⟩ :=
    phylo2Vec_bijection 4 (by decide)
  exact ⟨total, births, degree T⟩

-- Replacing a pendant attachment by a root attachment leaves the last label unchanged.
example : ∃ T U : RootedBinaryTree (Finset.range 4),
    BirthTree 4 T ∧ ¬ BirthTree 4 U ∧ RegraftLike 4 T U := by
  obtain ⟨f, _, _, _, _, _, _, birth, _, _, _, _, move, _⟩ :=
    phylo2Vec_bijection 4 (by decide)
  let v : IntegerVectors 4 := ⟨fun _ => 0, by simp⟩
  let w : IntegerVectors 4 := ⟨fun k => if k = 1 then 2 else 0, by decide⟩
  refine ⟨f v, f w, (birth v).mpr ?_, fun h => ?_, (move v w).mpr ?_⟩
  · simp [v]
  · have bad := (birth w).mp h 1
    change (2 : ℤ) ≤ 1 at bad
    omega
  · exact ⟨1, by decide, fun k hk => by simp [v, w, hk]⟩

-- Changing both free coordinates gives two distinct trees joined by a path but no edge.
example : ∃ T U : RootedBinaryTree (Finset.range 4), T ≠ U ∧ ¬ RegraftLike 4 T U ∧
    Relation.ReflTransGen (RegraftLike 4) T U := by
  obtain ⟨f, _, bij, _, _, _, _, _, _, _, _, _, move, _, _, connected⟩ :=
    phylo2Vec_bijection 4 (by decide)
  let v : IntegerVectors 4 := ⟨fun _ => 0, by simp⟩
  let w : IntegerVectors 4 := ⟨fun k => k.val, by decide⟩
  refine ⟨f v, f w, ?_, ?_, connected _ _⟩
  · intro h
    have eq := congrArg (fun u : IntegerVectors 4 => u.val 1) (bij.injective h)
    exact (by decide : v.val 1 ≠ w.val 1) eq
  · rw [move]
    unfold OneEntry
    decide

end DomainsTest.Biology.Phylogenetics.Phylo2Vec
