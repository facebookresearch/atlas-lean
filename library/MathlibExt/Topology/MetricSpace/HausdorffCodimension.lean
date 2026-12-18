/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Hausdorff codimension at least `c` in dimension `n`

`Set.HasHausdorffCodimAtLeast S n c` means `S = ∅ ∨ dimH S + c ≤ n` in `ℝ≥0∞`.
The `S = ∅` disjunct implements `dimH ∅ = -∞` (Mathlib has `dimH ∅ = 0`).
Truncated `↑(n - c)` is avoided in the definition: it would accept e.g. a point
as codimension 3 in dimension 2; see `hasHausdorffCodimAtLeast_iff`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Set

variable {X : Type*} [EMetricSpace X]

/-- **Lower bound on Hausdorff codimension.** Let $S$ be a subset of an extended metric space
and let $n, c$ be natural numbers. The set $S$ has Hausdorff codimension at least $c$ in
dimension $n$ if $S$ is empty or its Hausdorff dimension satisfies $\dim_H S + c \le n$, the
inequality being taken in $[0, \infty]$.

The empty-set case plays the role of the convention $\dim_H \emptyset = -\infty$. -/
def HasHausdorffCodimAtLeast (S : Set X) (n c : ℕ) : Prop :=
  S = ∅ ∨ dimH S + (c : ℝ≥0∞) ≤ (n : ℝ≥0∞)

/-- **The empty set has every codimension.** In an extended metric space, the empty set has
Hausdorff codimension at least $c$ in dimension $n$ for all natural numbers $n$ and $c$. -/
theorem hasHausdorffCodimAtLeast_empty (n c : ℕ) :
    (∅ : Set X).HasHausdorffCodimAtLeast n c :=
  Or.inl rfl

/-- **Subsets inherit a codimension bound.** Let $T \subseteq S$ be subsets of an extended
metric space and let $n, c$ be natural numbers. If $S$ has Hausdorff codimension at least $c$
in dimension $n$, then so does $T$. -/
theorem HasHausdorffCodimAtLeast.mono {S T : Set X} {n c : ℕ}
    (hS : S.HasHausdorffCodimAtLeast n c) (hTS : T ⊆ S) :
    T.HasHausdorffCodimAtLeast n c := by
  rcases hS with rfl | h
  · exact Or.inl (Set.subset_empty_iff.mp hTS)
  · exact Or.inr (le_trans (add_le_add_left (dimH_mono hTS) _) h)

/-- Let $n, c$ be natural numbers and $a \in [0, \infty]$. Then $a + c \le n$ holds if and only
if $c \le n$ and $a \le n - c$, the inequalities being taken in $[0, \infty]$ and $n - c$
denoting subtraction in $\mathbb{N}$. -/
private theorem add_natCast_le_natCast_iff {a : ℝ≥0∞} {n c : ℕ} :
    a + (c : ℝ≥0∞) ≤ (n : ℝ≥0∞) ↔ c ≤ n ∧ a ≤ ((n - c : ℕ) : ℝ≥0∞) := by
  by_cases hcn : c ≤ n
  · rw [ENNReal.natCast_sub,
      ENNReal.le_sub_iff_add_le_right (ENNReal.natCast_ne_top c) (by exact_mod_cast hcn)]
    exact (and_iff_right hcn).symm
  · exact iff_of_false (fun h ↦ hcn (by exact_mod_cast le_of_add_le_right h)) (fun h ↦ hcn h.1)

/-- **Sets of codimension larger than the dimension are empty.** Let $S$ be a subset of an
extended metric space and let $n < c$ be natural numbers. If $S$ has Hausdorff codimension at
least $c$ in dimension $n$, then $S$ is empty. -/
theorem HasHausdorffCodimAtLeast.eq_empty_of_lt {S : Set X} {n c : ℕ}
    (hS : S.HasHausdorffCodimAtLeast n c) (hlt : n < c) : S = ∅ := by
  rcases hS with rfl | h
  · rfl
  · have hcn : c ≤ n := (add_natCast_le_natCast_iff.mp h).1
    exact absurd hcn (by omega)

/-- **A dimension bound gives a codimension bound.** Let $S$ be a subset of an extended metric
space and let $c \le n$ be natural numbers. If the Hausdorff dimension of $S$ satisfies
$\dim_H S \le n - c$, then $S$ has Hausdorff codimension at least $c$ in dimension $n$. -/
theorem hasHausdorffCodimAtLeast_of_dimH_le {S : Set X} {n c : ℕ}
    (hcn : c ≤ n) (hdim : dimH S ≤ ((n - c : ℕ) : ℝ≥0∞)) :
    S.HasHausdorffCodimAtLeast n c :=
  Or.inr (add_natCast_le_natCast_iff.mpr ⟨hcn, hdim⟩)

/-- **Characterization of Hausdorff codimension.** Let $S$ be a subset of an extended metric
space and let $n, c$ be natural numbers. Then $S$ has Hausdorff codimension at least $c$ in
dimension $n$ if and only if either $S$ is empty, or both $c \le n$ and the Hausdorff
dimension of $S$ satisfies $\dim_H S \le n - c$. -/
theorem hasHausdorffCodimAtLeast_iff {S : Set X} {n c : ℕ} :
    S.HasHausdorffCodimAtLeast n c ↔
      S = ∅ ∨ (c ≤ n ∧ dimH S ≤ ((n - c : ℕ) : ℝ≥0∞)) := by
  constructor
  · rintro (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr (add_natCast_le_natCast_iff.mp h)
  · rintro (rfl | ⟨hcn, hdim⟩)
    · exact Or.inl rfl
    · exact hasHausdorffCodimAtLeast_of_dimH_le hcn hdim

end Set
