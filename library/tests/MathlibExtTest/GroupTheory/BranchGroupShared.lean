/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BranchGroupShared

namespace MathlibExtTest.GroupTheory.BranchGroupShared

open MathlibExt.GroupTheory.BranchGroupShared

-- Every vertex descends from the unique root, so the rigid stabilizer there is the whole group.
example {T : RootedTree} {G : Type} [Group G] (A : LevelTransitiveFaithfulAction T G) :
    A.rigidLevelStabilizer 0 = ⊤ := by
  let r := T.rootUnique.default
  have desc (m : ℕ) (w : T.Vertex m) : T.IsDescendant r w := by
    induction m with
    | zero => exact (T.rootUnique.uniq w).symm ▸ RootedTree.IsDescendant.refl r
    | succ m ih => exact .child w (ih (T.parent m w))
  exact top_unique fun g _ => Subgroup.subset_closure ⟨r, fun w h => (h (desc _ w)).elim⟩

/-! A level-one case: the automorphism group of the binary tree. -/

/-- Binary words of length `n`; the parent of a word forgets its last letter. -/
private abbrev Word (n : ℕ) := Fin n → Bool

private def binaryTree : RootedTree where
  Vertex := Word
  levelFinite _ := inferInstance
  rootUnique := Pi.uniqueOfIsEmpty _
  parent _ := Fin.init
  twoChildren n v := ⟨Fin.snoc v false, Fin.snoc v true, Fin.init_snoc _ _, Fin.init_snoc _ _,
    fun h => by simpa using congrFun h (Fin.last n)⟩

private abbrev Levels := (n : ℕ) → Equiv.Perm (Word n)

/-- The level permutations that commute with the parent maps. -/
private def automorphisms : Subgroup Levels where
  carrier := {g | ∀ n (w : Word (n + 1)), Fin.init (g (n + 1) w) = g n (Fin.init w)}
  one_mem' _ _ := rfl
  mul_mem' {g h} hg hh n w := (hg n (h (n + 1) w)).trans (congrArg (g n) (hh n w))
  inv_mem' {g} hg n w := by
    apply (g n).injective
    rw [← hg]
    simp

/-- Flip the letters of a word at the positions where `u` is `true`. -/
private def xorAut (u : ℕ → Bool) : automorphisms :=
  ⟨fun n => Function.Involutive.toPerm (fun (x : Word n) i => xor (x i) (u i)) fun x => by
      funext i
      simp,
    fun _ _ => rfl⟩

/-- Flip the first letter of every word. -/
private def flipFirst : automorphisms := xorAut fun i => decide (i = 0)

/-- Swap the two children below the vertex `0`: flip the second letter of every word whose first
letter is `false`. -/
private def swapBelowZero : automorphisms :=
  ⟨fun n => Function.Involutive.toPerm
      (fun (x : Word n) i => if i.val = 1 then xor (x i) (!x ⟨0, i.pos⟩) else x i) fun x => by
      funext i
      by_cases h : i.val = 1 <;> simp [h],
    fun _ _ => rfl⟩

private def action : LevelTransitiveFaithfulAction binaryTree automorphisms where
  levelAction n := (Pi.evalMonoidHom (fun n => Equiv.Perm (Word n)) n).comp automorphisms.subtype
  parent_equivariant g n w := g.2 n w
  faithful g hg := Subtype.ext (funext fun n => Equiv.ext (hg n))
  level_transitive n v w :=
    ⟨xorAut fun i => if h : i < n then xor (v ⟨i, h⟩) (w ⟨i, h⟩) else false,
      funext fun i => by
        change xor (v i) (if h : i.val < n then xor (v ⟨i, h⟩) (w ⟨i, h⟩) else false) = w i
        simp⟩

private theorem action_apply {n : ℕ} (g : automorphisms) (x : binaryTree.Vertex n) :
    action.levelAction n g x = g.1 n x :=
  rfl

/-- A descendant of a word extends it. -/
private theorem prefix_of_isDescendant : ∀ {n m : ℕ} {v : Word n} {w : Word m},
    binaryTree.IsDescendant v w → ∃ hle : n ≤ m, ∀ j, w (Fin.castLE hle j) = v j
  | _, _, _, _, .refl _ => ⟨le_rfl, fun _ => rfl⟩
  | _, m + 1, _, _, .child _ h =>
    have ⟨hle, hv⟩ := prefix_of_isDescendant h
    ⟨hle.trans m.le_succ, hv⟩

/-- A nonempty word whose first letter is `false` descends from the vertex `0`. -/
private theorem isDescendant_zero (m : ℕ) (w : Word (m + 1)) (h : w ⟨0, m.succ_pos⟩ = false) :
    binaryTree.IsDescendant (fun _ => false : Word 1) w := by
  induction m with
  | zero =>
    obtain rfl : w = fun _ => false := funext fun i => by
      rwa [show i = ⟨0, Nat.one_pos⟩ from Fin.ext (Nat.lt_one_iff.mp i.isLt)]
    exact .refl _
  | succ m ih =>
    refine .child (T := binaryTree) (m := m + 1) w ?_
    exact ih (Fin.init w) h

private abbrev vertexZero : binaryTree.Vertex 1 := fun _ => false

private abbrev vertexOne : binaryTree.Vertex 1 := fun _ => true

-- Swapping the two children below `0` fixes every vertex outside the subtree at `0`.
example : action.IsRigidAt vertexZero swapBelowZero := by
  intro m w hw
  rw [action_apply]
  funext i
  change (if i.val = 1 then xor (w i) (!w ⟨0, i.pos⟩) else w i) = w i
  split_ifs with hi
  · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
    have h0 : w ⟨0, i.pos⟩ = true := by
      by_contra h0
      exact hw (isDescendant_zero m w (by simpa using h0))
    rw [h0, Bool.not_true, Bool.xor_false]
  · rfl

-- Flipping the first letter moves the vertex `1`, which lies outside the subtree at `0`.
example : ¬ action.IsRigidAt vertexZero flipFirst := by
  intro h
  have hd : ¬ binaryTree.IsDescendant vertexZero vertexOne := fun hd => by
    obtain ⟨_, hv⟩ := prefix_of_isDescendant hd
    simpa using hv 0
  have := congrFun (h vertexOne hd) 0
  simp [action_apply, flipFirst, xorAut] at this

end MathlibExtTest.GroupTheory.BranchGroupShared
