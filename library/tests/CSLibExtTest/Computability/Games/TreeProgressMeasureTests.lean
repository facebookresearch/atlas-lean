/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Games.TreeProgressMeasure

/-!
# Tests for ordered trees and progress measures

* The tree of Fearnley and Fijalkow's Figure 2.8 (arXiv:2305.10546v2, p. 85), of height `2`
  (`d = 4`), has eleven leaves: the subtrees of its root have `1`, `2`, `5`, `2` and `1` leaves.
  For the figure's leaves `ℓ₁ = [2, 1]`, `ℓ₂ = [3, 0]` and `ℓ₃ = [3, 1]`, the relations the book
  lists below the figure hold (`ℓ₂ ◁₁ ℓ₃`, `ℓ₂ ◁₂ ℓ₃`, `ℓ₃ ◁₂ ℓ₂`, `ℓ₁ ◁₃ ℓ₂`, `ℓ₁ ◁₂ ℓ₂`),
  while `ℓ₃ ◁₁ ℓ₂`, `ℓ₂ ◁₃ ℓ₃` and `ℓ₂ ◁₁ ℓ₂` fail. The five properties of Lemma 2.12 hold for
  the direction lists of all its leaves, and `⊤` is above every leaf and itself, and below none.
* On that tree, `δ_t(ℓ₁, 3) = ℓ₂`, `δ_t(ℓ₂, 2) = ℓ₂` and `δ_t(ℓ₂, 1) = ℓ₃`, and `δ_t` is `⊤` at the
  last leaf for `p = 1`.
* For the one-position game with a self-loop of priority `2`, the leaf of `[•]` is a progress
  measure, so a pre-fixed point of the progress operator; with priority `1`, every progress
  measure is `⊤`, and the constant map `⊤` is one.
-/

@[expose] public section

namespace CSLibExtTest.Computability.Games.TreeProgressMeasureTests

open Cslib.Games Cslib.UniversalTreeWanted

/-- The tree of height `1` with `n + 1` leaves. -/
theorem hasHeight_fan (n : ℕ) : HasHeight (.node (List.replicate (n + 1) .leaf)) 1 :=
  .node (by simp) fun t ht => by
    rw [List.eq_of_mem_replicate ht]
    exact .leaf

/-- The tree of Figure 2.8: the subtrees of the root have `1`, `2`, `5`, `2` and `1` leaves. -/
abbrev fig : Tree :=
  .node [.node [.leaf], .node [.leaf, .leaf], .node [.leaf, .leaf, .leaf, .leaf, .leaf],
    .node [.leaf, .leaf], .node [.leaf]]

example : HasHeight fig 2 :=
  .node (by simp) fun t ht => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl
    · exact hasHeight_fan 0
    · exact hasHeight_fan 1
    · exact hasHeight_fan 4
    · exact hasHeight_fan 1
    · exact hasHeight_fan 0

/-- Its leaves, as direction lists from the root down, from left to right. -/
theorem fig_leafPaths : fig.leafPaths =
    [[0, 0], [1, 0], [1, 1], [2, 0], [2, 1], [2, 2], [2, 3], [2, 4], [3, 0], [3, 1], [4, 0]] := by
  simp [Tree.leafPaths, Tree.leafPathsFrom]

/-- The leaf `ℓ₁ = [2, 1]` of Figure 2.8. -/
abbrev ℓ₁ : fig.Leaf := ⟨[2, 1], by simp [fig_leafPaths]⟩
/-- The leaf `ℓ₂ = [3, 0]` of Figure 2.8. -/
abbrev ℓ₂ : fig.Leaf := ⟨[3, 0], by simp [fig_leafPaths]⟩
/-- The leaf `ℓ₃ = [3, 1]` of Figure 2.8. -/
abbrev ℓ₃ : fig.Leaf := ⟨[3, 1], by simp [fig_leafPaths]⟩
/-- The last leaf, `[4, 0]`. -/
abbrev last : fig.Leaf := ⟨[4, 0], by simp [fig_leafPaths]⟩

/-- The leaves are ordered from left to right. -/
example : ℓ₁ < ℓ₂ ∧ ℓ₂ < ℓ₃ ∧ ℓ₃ < last := by decide

/-- The relations listed below Figure 2.8. -/
example : fig.LeafRel 2 1 ℓ₂ ℓ₃ ∧ fig.LeafRel 2 2 ℓ₂ ℓ₃ ∧ fig.LeafRel 2 2 ℓ₃ ℓ₂ ∧
    fig.LeafRel 2 3 ℓ₁ ℓ₂ ∧ fig.LeafRel 2 2 ℓ₁ ℓ₂ := by
  simp only [Tree.leafRel_coe_coe]
  decide

/-- `◁₁` is strict, and `◁₃` compares only the first direction, strictly. -/
example : ¬ fig.LeafRel 2 1 ℓ₃ ℓ₂ ∧ ¬ fig.LeafRel 2 3 ℓ₂ ℓ₃ ∧ ¬ fig.LeafRel 2 1 ℓ₂ ℓ₂ := by
  simp only [Tree.leafRel_coe_coe]
  decide

/-- Lemma 2.12 for the direction lists of the leaves, `d = 4`: `◁₄` relates any two of them;
`ℓ ◁_p ℓ'` and `ℓ' ◁_q ℓ''` give `ℓ ◁_{max p q} ℓ''`; `◁₁` and `◁₃` are irreflexive; `◁₁` relates
any two distinct ones one way or the other; and `ℓ ◁₂ ℓ'` exactly when not `ℓ' ◁₃ ℓ`. -/
example : (∀ a ∈ fig.leafPaths, ∀ b ∈ fig.leafPaths, Tree.TruncRel 2 4 a b) ∧
    (∀ p ∈ [1, 2, 3, 4], ∀ q ∈ [1, 2, 3, 4], ∀ a ∈ fig.leafPaths, ∀ b ∈ fig.leafPaths,
      ∀ c ∈ fig.leafPaths, Tree.TruncRel 2 p a b → Tree.TruncRel 2 q b c →
        Tree.TruncRel 2 (max p q) a c) ∧
    (∀ p ∈ [1, 3], ∀ a ∈ fig.leafPaths, ¬ Tree.TruncRel 2 p a a) ∧
    (∀ a ∈ fig.leafPaths, ∀ b ∈ fig.leafPaths, a ≠ b →
      Tree.TruncRel 2 1 a b ∨ Tree.TruncRel 2 1 b a) ∧
    (∀ a ∈ fig.leafPaths, ∀ b ∈ fig.leafPaths,
      (Tree.TruncRel 2 2 a b ↔ ¬ Tree.TruncRel 2 3 b a)) := by
  rw [fig_leafPaths]
  decide

/-- `⊤` is above every leaf for every `◁_p`, and above itself, but no leaf is above `⊤`. -/
example (p : ℕ) : fig.LeafRel 2 p ℓ₃ ⊤ ∧ fig.LeafRel 2 p ⊤ ⊤ ∧ ¬ fig.LeafRel 2 p ⊤ ℓ₁ :=
  ⟨fig.leafRel_top 2 p _, fig.leafRel_top 2 p _, fig.not_leafRel_top_coe 2 p _⟩

/-- `δ_t(y, p)` is the leaf `ℓ` when `y ◁_p ℓ` and `ℓ` is at most every leaf `ℓ'` with
`y ◁_p ℓ'`. -/
theorem leafStep_eq_of_isLeast {t : Tree} {h p : ℕ} {y : WithTop t.Leaf} {ℓ : t.Leaf}
    (hrel : t.LeafRel h p y ℓ) (hmin : ∀ ℓ' : t.Leaf, t.LeafRel h p y ℓ' → ℓ ≤ ℓ') :
    t.leafStep h y p = ℓ := by
  refine le_antisymm ((t.leafStep_le_iff h y ℓ p).mpr hrel) ?_
  have hstep := t.leafRel_leafStep h y p
  induction hs : t.leafStep h y p using WithTop.recTopCoe with
  | top => exact le_top
  | coe ℓ' => exact WithTop.coe_le_coe.mpr (hmin ℓ' (hs ▸ hstep))

/-- On the tree of Figure 2.8, `δ_t(ℓ, p) = ℓ'` follows from a check over the direction lists of
its leaves. -/
theorem fig_leafStep {a b : List ℕ} {ha : a ∈ fig.leafPaths} {hb : b ∈ fig.leafPaths} {p : ℕ}
    (hrel : Tree.TruncRel 2 p a b) (hmin : ∀ l ∈ fig.leafPaths, Tree.TruncRel 2 p a l → b ≤ l) :
    fig.leafStep 2 (⟨a, ha⟩ : fig.Leaf) p = (⟨b, hb⟩ : fig.Leaf) :=
  leafStep_eq_of_isLeast ((fig.leafRel_coe_coe 2 p _ _).mpr hrel) fun ℓ'' h'' =>
    Subtype.coe_le_coe.mp (hmin ℓ''.1 ℓ''.2 ((fig.leafRel_coe_coe 2 p _ ℓ'').mp h''))

/-- `δ_t(ℓ₁, 3) = ℓ₂`: the first leaf of the subtrees of the root to the right of that of `ℓ₁`. -/
example : fig.leafStep 2 ℓ₁ 3 = ℓ₂ :=
  fig_leafStep (by decide) (by rw [fig_leafPaths]; decide)

/-- `δ_t(ℓ₂, 2) = ℓ₂`: for even `p` the comparison is non-strict. -/
example : fig.leafStep 2 ℓ₂ 2 = ℓ₂ :=
  fig_leafStep (by decide) (by rw [fig_leafPaths]; decide)

/-- `δ_t(ℓ₂, 1) = ℓ₃`: for `p = 1`, the next leaf to the right. -/
example : fig.leafStep 2 ℓ₂ 1 = ℓ₃ :=
  fig_leafStep (by decide) (by rw [fig_leafPaths]; decide)

/-- No leaf is strictly to the right of the last one. -/
theorem not_leafRel_last (ℓ : fig.Leaf) : ¬ fig.LeafRel 2 1 last ℓ := by
  rw [Tree.leafRel_coe_coe]
  have key : ∀ l ∈ fig.leafPaths, ¬ Tree.TruncRel 2 1 [4, 0] l := by
    rw [fig_leafPaths]
    decide
  exact key ℓ.1 ℓ.2

/-- So `δ_t` is `⊤` at the last leaf for `p = 1`. -/
example : fig.leafStep 2 last 1 = ⊤ := by
  have hrel := fig.leafRel_leafStep 2 last 1
  induction h : fig.leafStep 2 last 1 using WithTop.recTopCoe with
  | top => rfl
  | coe ℓ => exact absurd (h ▸ hrel) (not_leafRel_last ℓ)

/-- The one-position game whose position belongs to `owner`, with a self-loop and priority `p`. -/
def loopGame (owner : Player) (p : ℕ) : ParityGame Unit where
  owner _ := owner
  Move _ _ := True
  priority _ := p
  serial _ := ⟨(), trivial⟩

/-- The tree `[•]`, of height `1`, and its leaf `[0]`. -/
abbrev one : Tree := .node [.leaf]

/-- The leaf `[0]` of `[•]`. -/
abbrev leaf₀ : one.Leaf := ⟨[0], by simp [Tree.leafPaths, Tree.leafPathsFrom]⟩

/-- The map from the one position to the leaf `[0]`. -/
abbrev toLeaf₀ : Unit → WithTop one.Leaf := fun _ => (leaf₀ : WithTop one.Leaf)

/-- With priority `2`, the map to the leaf `[0]` is a progress measure for Eve's self-loop. -/
theorem even_loop_progress : (loopGame .even 2).IsTreeProgressMeasure one 1 toLeaf₀ := by
  intro u
  refine ⟨fun _ => ⟨(), trivial, ?_⟩, fun h => by simp [loopGame] at h⟩
  simp only [loopGame, toLeaf₀, Tree.leafRel_coe_coe]
  decide

/-- So it is a pre-fixed point of the progress operator. -/
example : (loopGame .even 2).treeProgressOperator one 1 toLeaf₀ ≤ toLeaf₀ :=
  ((loopGame .even 2).isTreeProgressMeasure_iff_le_and_monotone one 1).1 _ |>.mp
    even_loop_progress

/-- With priority `1`, every progress measure over `[•]` maps the position to `⊤`. -/
example (μ : Unit → WithTop one.Leaf) (hμ : (loopGame .even 1).IsTreeProgressMeasure one 1 μ) :
    μ () = ⊤ := by
  obtain ⟨⟨⟩, -, hrel⟩ := (hμ ()).1 rfl
  induction h : μ () using WithTop.recTopCoe with
  | top => rfl
  | coe ℓ =>
    rw [h] at hrel
    obtain ⟨l, hl⟩ := ℓ
    simp only [loopGame, Tree.leafRel_coe_coe] at hrel
    simp only [Tree.leafPaths, Tree.leafPathsFrom, List.map_cons, List.map_nil, List.append_nil,
      List.mem_singleton] at hl
    subst hl
    exact absurd hrel (by decide)

/-- The constant map `⊤` is a progress measure, there as everywhere. -/
example : (loopGame .even 1).IsTreeProgressMeasure one 1 fun _ => ⊤ :=
  fun _ => ⟨fun _ => ⟨(), trivial, one.leafRel_top 1 1 _⟩, fun h => by simp [loopGame] at h⟩

/-- The progress operator is monotone. -/
example : Monotone ((loopGame .odd 3).treeProgressOperator fig 2) :=
  ((loopGame .odd 3).isTreeProgressMeasure_iff_le_and_monotone fig 2).2

/-! ### Two edges with the same endpoints but different priorities -/

private abbrev parallelLoops (player : Player) : Arena where
  Vertex := Unit
  Edge := Bool
  source _ := ()
  target _ := ()
  total _ := ⟨true, rfl⟩
  owner _ := player

private def loopPriority : Bool → Set.Icc 1 (2 * 1 : ℕ)
  | false => ⟨1, by decide⟩
  | true => ⟨2, by decide⟩

private abbrev oneTree : {t : Tree // HasHeight t 1} := ⟨one, hasHeight_fan 0⟩

-- Eve can choose the priority-two loop, so the unique leaf is a pre-fixed point.
example : (parallelLoops .even).treeProgressOperator loopPriority oneTree toLeaf₀ ≤ toLeaf₀ := by
  rw [← ((parallelLoops .even).isTreeProgressMeasure_iff_le_and_monotone loopPriority oneTree).1]
  rintro ⟨⟩
  refine ⟨fun _ => ⟨⟨true, rfl⟩, ?_⟩, fun h => by cases h⟩
  rw [Tree.leafRel_coe_coe]
  decide

-- At Adam's vertex the priority-one loop rules out the very same labelling.
example : ¬ (parallelLoops .odd).IsTreeProgressMeasure loopPriority oneTree toLeaf₀ := by
  intro h
  have hrel := (h ()).2 rfl ⟨false, rfl⟩
  rw [Tree.leafRel_coe_coe] at hrel
  exact (by decide : ¬ Tree.TruncRel 1 1 [0] [0]) hrel

-- Top still passes both comparisons, including the strict one.
example : (parallelLoops .odd).IsTreeProgressMeasure loopPriority oneTree (fun _ => ⊤) := by
  intro u
  exact ⟨(fun h => by cases h), fun _ _ => one.leafRel_top _ _ _⟩

#print axioms Cslib.Games.ParityGame.isTreeProgressMeasure_iff_le_and_monotone
#print axioms Cslib.Games.Arena.isTreeProgressMeasure_iff_le_and_monotone
#print axioms Cslib.Games.Arena.isTreeProgressMeasure_source_iff

end CSLibExtTest.Computability.Games.TreeProgressMeasureTests
