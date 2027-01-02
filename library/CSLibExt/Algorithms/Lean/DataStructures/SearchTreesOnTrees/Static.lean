/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.SearchTreesOnTrees.Basic

/-!
# Static searches and uniqueness of promotion

Parent depth decreases away from the root in the upward direction. This gives both a
root-to-target path and uniqueness of the depth function for a fixed root and parent map.
-/


@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

namespace StaticProof

variable {n : ℕ}

private theorem from_parent {S : RootedTree n} {P : Fin n → Prop} (root : P S.root)
    (stepP : ∀ v, v ≠ S.root → P (S.parent v) → P v) (v : Fin n) : P v := by
  generalize hd : S.depth v = d
  induction d using Nat.strong_induction_on generalizing v with
  | ind d ih =>
    by_cases eq : v = S.root
    · exact eq ▸ root
    · apply stepP v eq
      exact ih _ (by have := S.parent_depth v eq; omega) _ rfl

private theorem snoc {G : SimpleGraph (Fin n)} {as : List (Primitive n)} {s t u : Tree G × Fin n}
    {visits : List (Fin n)} (w : Walk as s t visits) {a : Primitive n} (next : Step a t u) :
    Walk (as ++ [a]) s u (visits ++ [u.2]) := by
  induction w with
  | nil => exact .cons next (.nil _)
  | cons h _ ih => exact .cons h (ih next)

private theorem child_cost {G : SimpleGraph (Fin n)} {as : List (Primitive n)}
    {s t : Tree G × Fin n} {visits : List (Fin n)} (w : Walk as s t visits)
    (down : ∀ op ∈ as, ∃ p v, op = .child p v) :
    t.1.val.depth t.2 = s.1.val.depth s.2 + as.length := by
  induction w with
  | nil => simp
  | @cons a ops s mid t vs st _ ih =>
    obtain ⟨p, v, rfl⟩ := down a List.mem_cons_self
    have rest := ih (fun b hb => down b (List.mem_cons_of_mem _ hb))
    obtain ⟨S, x⟩ := s; obtain ⟨T, y⟩ := mid
    change T = S ∧ x = p ∧ y = v ∧ Child S.val p v at st
    obtain ⟨hT, hx, hy, ne, hparent⟩ := st
    subst T; subst p; subst v
    have hd := S.val.parent_depth y ne
    dsimp only at rest ⊢; rw [hparent] at hd
    simp only [List.length_cons]; omega

end StaticProof

/-- **Any downward static search costs exactly the target depth.** Starting at the search
tree's root, every child operation increases depth by one. Including the initial visit,
the cost depends only on the target vertex, not on its operation-list certificate.

Source: Bose et al., [§2, Definitions 1 and 3, PDF pp. 7–8](https://arxiv.org/pdf/1908.00848v1#page=7),
for the recursive search tree and pointer moves. Here the root is counted at depth one. -/
theorem StaticSearch.cost_eq {n : ℕ} {G : SimpleGraph (Fin n)} {S : Tree G} {v : Fin n}
    {ops : List (Primitive n)} (h : StaticSearch S v ops) : 1 + ops.length = S.val.depth v := by
  obtain ⟨down, vs, w⟩ := h
  simpa only [S.val.root_depth] using (StaticProof.child_cost w down).symm

/-- **A static search reaches every vertex by child moves.** For a search tree rooted at
depth one, following the child edges from the root to the requested vertex gives a static
search whose cost is its depth, including the initial root visit.

Source: Bose et al., [§2, Definitions 1 and 3, PDF pp. 7–8](https://arxiv.org/pdf/1908.00848v1#page=7),
for the tree and its unit-cost pointer moves. The additional initial visit costs one in the
binary access model used here; Definition 3 charges for the moves and rotations. -/
theorem staticSearch_exists {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n) :
    ∃ ops, StaticSearch S v ops ∧ 1 + ops.length = S.val.depth v := by
  suffices h : ∃ ops, StaticSearch S v ops by obtain ⟨ops, h⟩ := h; exact ⟨ops, h, h.cost_eq⟩
  apply StaticProof.from_parent (S := S.val) (P := fun v => ∃ ops, StaticSearch S v ops) _ _ v
  · exact ⟨[], by simp, _, .nil _⟩
  · rintro w ne ⟨ops, children, vs, walk⟩
    let a := Primitive.child (S.val.parent w) w
    refine ⟨ops ++ [a], ?_, _, StaticProof.snoc walk (a := a) (u := (S, w)) ?_⟩
    · intro op hop; rcases List.mem_append.mp hop with h | h
      · exact children op h
      · obtain rfl := List.mem_singleton.mp h; exact ⟨_, _, rfl⟩
    · exact ⟨rfl, rfl, rfl, ne, rfl⟩

private theorem depth_forced {n : ℕ} {S T : RootedTree n} (hr : S.root = T.root)
    (hp : ∀ v, S.parent v = T.parent v) (v : Fin n) : S.depth v = T.depth v := by
  apply StaticProof.from_parent (S := S) (P := fun v => S.depth v = T.depth v) _ _ v
  · rw [S.root_depth, hr, T.root_depth]
  · intro w ne ih
    rw [S.parent_depth w ne, T.parent_depth w (hr ▸ ne), ← hp, ih]

/-- **A legal promotion at a fixed vertex has a unique result.** The promotion rule fixes
the root and every parent. The rooted-tree depth laws then determine all depths, so two
search trees satisfying the same rotation rule from the same source agree.

Source: Bose et al., [§2, Definition 2, PDF p. 7](https://arxiv.org/pdf/1908.00848v1#page=7),
for rotation at a nonroot vertex; uniqueness in this parent-and-depth encoding is proved here. -/
theorem Rotates.unique {n : ℕ} {G : SimpleGraph (Fin n)} {S T U : Tree G} {v : Fin n}
    (ht : Rotates G S T v) (hu : Rotates G S U v) : T = U := by
  have root := ht.2.1.trans hu.2.1.symm
  have parents (w) := (ht.2.2 w).trans (hu.2.2 w).symm
  have dep := funext (depth_forced root parents)
  apply Subtype.ext
  cases T with | mk T t =>
    cases U with | mk U u =>
      cases T; cases U; congr; exact funext parents

end Cslib.Algorithms.Lean.SearchTreesOnTrees
