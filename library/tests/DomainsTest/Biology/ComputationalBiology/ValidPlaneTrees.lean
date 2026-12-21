/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.ValidPlaneTreeGreedy

/-! # Valid plane trees of small Watson–Crick words -/

@[expose] public section

open Domains.Biology.ComputationalBiology.ValidPlaneTrees

namespace DomainsTest.Biology.ComputationalBiology.ValidPlaneTrees

/-- The four RNA bases. -/
inductive Base
  | A | U | C | G
  deriving DecidableEq

/-- Watson–Crick complement: `A ↔ U`, `C ↔ G`. -/
def Base.wc : Base → Base
  | .A => .U
  | .U => .A
  | .C => .G
  | .G => .C

/-- The Watson–Crick complementary alphabet on the four bases. -/
def W : ComplementaryAlphabet Base where
  compl := Base.wc
  compl_compl := by intro B; cases B <;> rfl
  compl_ne := by intro B; cases B <;> decide

/-- The word `l` read from position `1`: `P k = l[k - 1]`, with `A` past its end. -/
def word (l : List Base) : ℕ → Base := fun k => l.getD (k - 1) .A

/-! ## Complementary alphabets -/

example : W.compl .C = .G := rfl

/-- No complementary alphabet exists on a type with one element. -/
example : ¬ Nonempty (ComplementaryAlphabet Unit) :=
  fun ⟨A⟩ => A.compl_ne () (Subsingleton.elim _ _)

/-! ## Edge sets of plane trees -/

/-- Two edges at the root: `e(1, 2)`, `e(3, 4)`. -/
def cherry : Finset (ℕ × ℕ) := {(1, 2), (3, 4)}

/-- A path of two edges: `e(2, 3)` hangs from the lower vertex of `e(1, 4)`. -/
def path2 : Finset (ℕ × ℕ) := {(1, 4), (2, 3)}

/-- Three edges at the root. -/
def star : Finset (ℕ × ℕ) := {(1, 2), (3, 4), (5, 6)}

/-- The edges `e(2, 3)` and `e(4, 5)` hang from the lower vertex of `e(1, 6)`. -/
def fork : Finset (ℕ × ℕ) := {(1, 6), (2, 3), (4, 5)}

/-- A path of three edges. -/
def path3 : Finset (ℕ × ℕ) := {(1, 6), (2, 5), (3, 4)}

theorem cherry_isPlaneTree : IsPlaneTree 2 cherry := ⟨by decide, by decide, by decide, by decide⟩

theorem path2_isPlaneTree : IsPlaneTree 2 path2 := ⟨by decide, by decide, by decide, by decide⟩

theorem star_isPlaneTree : IsPlaneTree 3 star := ⟨by decide, by decide, by decide, by decide⟩

theorem fork_isPlaneTree : IsPlaneTree 3 fork := ⟨by decide, by decide, by decide, by decide⟩

theorem path3_isPlaneTree : IsPlaneTree 3 path3 := ⟨by decide, by decide, by decide, by decide⟩

/-- Crossing pairs are not the edge set of a plane tree. -/
example : ¬ IsPlaneTree 2 {(1, 3), (2, 4)} := fun h => absurd h.noncrossing (by decide)

/-- A matching that misses positions `3` and `4` is not the edge set of a plane tree with two
edges. -/
example : ¬ IsPlaneTree 2 {(1, 2)} := fun h => absurd h.covers (by decide)

/-- Two pairs sharing the entry `2`. -/
example : ¬ IsPlaneTree 2 {(1, 2), (2, 3), (4, 4)} := fun h => absurd h.disjoint (by decide)

/-- A pair beyond `2n`. -/
example : ¬ IsPlaneTree 1 {(1, 4)} := fun h => absurd h.bounds (by decide)

/-- `P`-validity of a finite edge set is decidable. -/
instance {α : Type*} [DecidableEq α] (A : ComplementaryAlphabet α) (P : ℕ → α)
    (S : Finset (ℕ × ℕ)) : Decidable (IsValid A P S) :=
  inferInstanceAs (Decidable (∀ e ∈ S, P e.2 = A.compl (P e.1)))

/-! ## Validity (Figure 2 of the source: only the cherry is valid for `B B̄ B̄ B`) -/

/-- `B B̄ B̄ B` with `B = A`. -/
def P₁ : ℕ → Base := word [.A, .U, .U, .A]

example : IsValid W P₁ cherry := by decide

example : ¬ IsValid W P₁ path2 := by decide

example : cherry ∈ validTrees W P₁ 2 := ⟨cherry_isPlaneTree, by decide⟩

example : path2 ∉ validTrees W P₁ 2 := fun h => absurd h.2 (by decide)

/-- `B B̄ B B̄` with `B = A`: both trees with two edges are valid. -/
def P₂ : ℕ → Base := word [.A, .U, .A, .U]

theorem cherry_mem₂ : cherry ∈ validTrees W P₂ 2 := ⟨cherry_isPlaneTree, by decide⟩

theorem path2_mem₂ : path2 ∈ validTrees W P₂ 2 := ⟨path2_isPlaneTree, by decide⟩

/-- `B B B̄ B̄` with `B = A`: only the path is valid. -/
def P₃ : ℕ → Base := word [.A, .A, .U, .U]

theorem path2_mem₃ : path2 ∈ validTrees W P₃ 2 := ⟨path2_isPlaneTree, by decide⟩

example : cherry ∉ validTrees W P₃ 2 := fun h => absurd h.2 (by decide)

/-! ## Local moves -/

example : type1Result cherry 1 2 3 4 = path2 := by decide

example : type2Result path2 1 2 3 4 = cherry := by decide

example : type2Result path3 1 2 5 6 = star := by decide

theorem cherry_type1 : IsType1Move cherry path2 :=
  ⟨1, 2, 3, 4, by omega, by omega, by omega, by decide, by decide, by decide, by decide⟩

theorem path2_type2 : IsType2Move path2 cherry :=
  ⟨1, 2, 3, 4, by omega, by omega, by omega, by decide, by decide, by decide, by decide⟩

/-- In `{(1, 4), (2, 3), (5, 6)}` the pair `(1, 4)` encloses `(2, 3)` but not `(5, 6)`, so
these two edges fail the adjacency condition of a type 1 move. -/
example : ¬ ∀ e ∈ ({(1, 4), (2, 3), (5, 6)} : Finset (ℕ × ℕ)),
    (e.1 < 2 ∧ 3 < e.2) ↔ (e.1 < 5 ∧ 6 < e.2) := by decide

/-- In the path of three edges, `(2, 5)` lies strictly between `(1, 6)` and `(3, 4)`, so
these two edges fail the adjacency condition of a type 2 move. -/
example : ¬ ∀ e ∈ path3, ¬ (1 < e.1 ∧ e.1 < 3 ∧ 4 < e.2 ∧ e.2 < 6) := by decide

/-- No type 1 move starts at the path of two edges: its two pairs are nested. -/
example (T : Finset (ℕ × ℕ)) : ¬ IsType1Move path2 T := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, -⟩
  simp only [path2, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  omega

/-- No type 2 move starts at the cherry: its two pairs are not nested. -/
example (T : Finset (ℕ × ℕ)) : ¬ IsType2Move cherry T := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, -⟩
  simp only [cherry, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  omega

theorem not_type1_star_fork : ¬ IsType1Move star fork := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, hT⟩
  simp only [star, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | omega | exact absurd hT (by decide)

theorem not_type2_star_fork : ¬ IsType2Move star fork := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, -⟩
  simp only [star, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  omega

theorem not_type1_fork_star : ¬ IsType1Move fork star := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, hT⟩
  simp only [fork, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | omega | exact absurd hT (by decide)

theorem not_type2_fork_star : ¬ IsType2Move fork star := by
  rintro ⟨i, j, i', j', h1, h2, h3, hm1, hm2, -, hT⟩
  simp only [fork, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm1 hm2
  rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hm2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  first | omega | exact absurd hT (by decide)

/-! ## The graphs `𝒢_P` and `𝒢_P⁺` -/

/-- Valid type 2 move from the path to the cherry for `B B̄ B B̄`. -/
example : ValidType2Move W P₂ 2 path2 cherry := ⟨path2_mem₂, cherry_mem₂, path2_type2⟩

/-- For `B B B̄ B̄` the same type 2 move is not valid: the cherry is not `P`-valid. -/
example : ¬ ValidType2Move W P₃ 2 path2 cherry := fun h => absurd h.2.1.2 (by decide)

example : (localMoveGraph W P₂ 2).Adj ⟨path2, path2_mem₂⟩ ⟨cherry, cherry_mem₂⟩ := by
  rw [localMoveGraph, SimpleGraph.fromRel_adj]
  exact ⟨fun h => absurd (congrArg Subtype.val h) (by decide), Or.inl (Or.inr path2_type2)⟩

/-- `B B̄ B B̄ B B̄`: every tree with three edges is valid. -/
def P₄ : ℕ → Base := word [.A, .U, .A, .U, .A, .U]

theorem star_mem₄ : star ∈ validTrees W P₄ 3 := ⟨star_isPlaneTree, by decide⟩

theorem fork_mem₄ : fork ∈ validTrees W P₄ 3 := ⟨fork_isPlaneTree, by decide⟩

/-- The star and the fork share no edge, so no single local move joins them. -/
example : ¬ (localMoveGraph W P₄ 3).Adj ⟨star, star_mem₄⟩ ⟨fork, fork_mem₄⟩ := by
  rw [localMoveGraph, SimpleGraph.fromRel_adj]
  rintro ⟨-, (h | h) | (h | h)⟩
  · exact not_type1_star_fork h
  · exact not_type2_star_fork h
  · exact not_type1_fork_star h
  · exact not_type2_fork_star h

/-! ## Total distance -/

example : totalDistance cherry = 2 := by decide

example : totalDistance path2 = 3 := by decide

example : totalDistance path3 = 6 := by decide

example : totalDistance fork = 5 := by decide

/-! ## The greedy algorithm -/

/-- Pop: the top `A` is the complement of the `U` read. -/
example : greedyStep W P₁ ([1], ∅) 2 = ([], {(1, 2)}) := by decide

/-- Push: the top `A` is not the complement of the `A` read. -/
example : greedyStep W P₃ ([1], ∅) 2 = ([2, 1], ∅) := by decide

/-- Push on the empty stack. -/
example : greedyStep W P₃ ([], {(5, 6)}) 3 = ([3], {(5, 6)}) := by decide

example : greedyRun W P₁ 4 = ([], cherry) := by decide

example : greedyRun W P₃ 4 = ([], path2) := by decide

example : greedyTree W P₂ 2 = cherry := by decide

/-- `B B B̄ B̄ A Ā B B̄` with `B = A`, `A = C`: the greedy tree of the source's Section 3
example. -/
def P₅ : ℕ → Base := word [.A, .A, .U, .U, .C, .G, .A, .U]

example : greedyTree W P₅ 4 = {(1, 4), (2, 3), (5, 6), (7, 8)} := by decide

/-- `A A` has no valid plane tree, and the greedy algorithm ends with a nonempty stack. -/
example : greedyRun W (word [.A, .A]) 2 = ([2, 1], ∅) := by decide

/-- The greedy tree of `B B̄ B B̄ B B̄` is the star, which has the least total distance. -/
example : greedyTree W P₄ 3 = star := by decide

example : ∀ T ∈ validTrees W P₄ 3, totalDistance star ≤ totalDistance T := by
  have h := forall_totalDistance_le_iff star_mem₄
  have hg : star = greedyTree W P₄ 3 := by decide
  exact h.2 hg

end DomainsTest.Biology.ComputationalBiology.ValidPlaneTrees
