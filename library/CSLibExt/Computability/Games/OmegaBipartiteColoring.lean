/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.PNat.Basic

/-!
# The ω bipartite coloring problem

An ω bipartite coloring colors every pair of positive integers. A coloring constraint fixes the
allowed initial colors and forbids some diagonal, horizontal and vertical pairs of neighboring
colors. The ω bipartite coloring problem asks, for a finite set of colors and a constraint over it,
whether some coloring satisfies the constraint.

## References

* Paul Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, in
  Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal
  Verification (GandALF 2023), Electronic Proceedings in Theoretical Computer Science 390,
  pp. 115–131, [arXiv:2310.01000v1](https://arxiv.org/abs/2310.01000v1), §4, Definition 4.1 and
  the problem defined after it, p. 126.
-/

public section

set_option autoImplicit false

namespace Cslib.Games

/-- **Coloring constraint.** For a set `C` of colors, a coloring constraint `(C_i, DP, HP, VP)`
consists of a finite set `C_i ⊆ C` of allowed initial colors and three finite sets
`DP, HP, VP ⊆ C × C` of forbidden diagonal, horizontal and vertical patterns.

Source: Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*,
Definition 4.1 (p. 126 of arXiv:2310.01000v1). -/
structure ColoringConstraint (C : Type*) where
  /-- The set `C_i` of allowed initial colors. -/
  initial : Finset C
  /-- The set `DP` of forbidden diagonal patterns. -/
  diagonal : Finset (C × C)
  /-- The set `HP` of forbidden horizontal patterns. -/
  horizontal : Finset (C × C)
  /-- The set `VP` of forbidden vertical patterns. -/
  vertical : Finset (C × C)

/-- **Satisfying a coloring constraint.** An ω bipartite coloring is a map `f` assigning a color
`f x y` to each pair `(x, y)` of positive integers; its initial color is `f 1 1`, and its
diagonal, horizontal and vertical patterns are the pairs `(f x y, f (x + 1) (y + 1))`,
`(f x y, f (x + 1) y)` and `(f x y, f x (y + 1))` for all positive integers `x` and `y`. The
coloring satisfies the constraint `K` when its initial color lies in `K.initial` and none of its
diagonal, horizontal or vertical patterns lies in `K.diagonal`, `K.horizontal` or `K.vertical`,
respectively; `ColoringConstraint.isSatisfiedBy_iff` states these conditions.

Source: Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*,
Definition 4.1 (p. 126 of arXiv:2310.01000v1). -/
def ColoringConstraint.IsSatisfiedBy {C : Type*} (K : ColoringConstraint C)
    (f : ℕ+ → ℕ+ → C) : Prop :=
  f 1 1 ∈ K.initial ∧ ∀ x y : ℕ+,
    (f x y, f (x + 1) (y + 1)) ∉ K.diagonal ∧ (f x y, f (x + 1) y) ∉ K.horizontal ∧
      (f x y, f x (y + 1)) ∉ K.vertical

/-- **The ω bipartite coloring problem.** An instance is a finite set of colors, taken as
`Fin k` for some `k : ℕ`, together with a coloring constraint over it; the instance is a
yes-instance when some ω bipartite coloring with colors in `Fin k` satisfies the constraint, in
the sense of `ColoringConstraint.IsSatisfiedBy`; `mem_omegaBipartiteColoringProblem_iff` states this
condition.

Source: Hannibal, *(Un)decidability bounds of the synthesis problem for Petri games*, the problem
defined after Definition 4.1 (p. 126 of arXiv:2310.01000v1). -/
def omegaBipartiteColoringProblem : Set (Σ k : ℕ, ColoringConstraint (Fin k)) :=
  {I | ∃ f : ℕ+ → ℕ+ → Fin I.1, I.2.IsSatisfiedBy f}

/-- **Satisfying a coloring constraint, unfolded.** An ω bipartite coloring `f`, assigning a color
`f x y` to each pair of positive integers, satisfies the coloring constraint `K` exactly when
`f 1 1 ∈ K.initial` and, for all positive integers `x` and `y`, the pairs
`(f x y, f (x + 1) (y + 1))`, `(f x y, f (x + 1) y)` and `(f x y, f x (y + 1))` lie outside
`K.diagonal`, `K.horizontal` and `K.vertical`, respectively. -/
theorem ColoringConstraint.isSatisfiedBy_iff {C : Type*} (K : ColoringConstraint C)
    (f : ℕ+ → ℕ+ → C) :
    K.IsSatisfiedBy f ↔ f 1 1 ∈ K.initial ∧ ∀ x y : ℕ+,
      (f x y, f (x + 1) (y + 1)) ∉ K.diagonal ∧ (f x y, f (x + 1) y) ∉ K.horizontal ∧
        (f x y, f x (y + 1)) ∉ K.vertical := by
  rw [ColoringConstraint.IsSatisfiedBy]

/-- **Instances of the ω bipartite coloring problem, unfolded.** An instance `I`, a finite set of
colors `Fin I.1` with a coloring constraint `I.2` over it, is a yes-instance exactly when some ω
bipartite coloring `f : ℕ+ → ℕ+ → Fin I.1` satisfies `I.2`. -/
theorem mem_omegaBipartiteColoringProblem_iff (I : Σ k : ℕ, ColoringConstraint (Fin k)) :
    I ∈ omegaBipartiteColoringProblem ↔ ∃ f : ℕ+ → ℕ+ → Fin I.1, I.2.IsSatisfiedBy f := by
  rw [omegaBipartiteColoringProblem, Set.mem_ofPred_eq]

end Cslib.Games
