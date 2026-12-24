/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.TritomyResolutionAngles
import Mathlib.Data.Sym.Card

open Domains.Biology.Phylogenetics.TritomyResolutionAngles
open Finset

/-! ### Dissimilarity maps and pseudometrics -/

-- The space of dissimilarity maps on four leaves has dimension `4 choose 2 = 6`.
example : Module.finrank ℝ (DissimilaritySpace 4) = 6 := by
  rw [finrank_euclideanSpace, Sym2.card_subtype_not_diag]
  decide

-- `δ_{A|B}` is `1` on a pair with one leaf in each block and `0` on a pair inside `A`.
example : blockDelta ({0, 1} : Finset (Fin 4)) {2} ⟨s(1, 2), by decide⟩ = 1 ∧
    blockDelta ({0, 1} : Finset (Fin 4)) {2} ⟨s(0, 1), by decide⟩ = 0 := by
  simp [blockDelta_def, pairIndicator_apply, mk_mem_crossPairs]

-- `‖δ_{A|B}‖² = |A| |B|`: here `2 · 3`, each unordered pair counted once.
example : ‖blockDelta ({0, 1} : Finset (Fin 5)) {2, 3, 4}‖ ^ 2 = 6 := by
  rw [norm_blockDelta_sq (by decide)]
  norm_num

-- The partition pseudometric of the partition `{0, 1} | {2} | {3}` separates `0` from `2` but
-- not from `1`.
example : partitionDelta (Setoid.ker ![0, 0, 1, 2]) ⟨s(0, 2), by decide⟩ = 1 ∧
    partitionDelta (Setoid.ker ![0, 0, 1, 2]) ⟨s(0, 1), by decide⟩ = 0 := by
  simp [partitionDelta_def, pairIndicator_apply, mk_mem_separatedPairs, Setoid.ker_def]

-- The split pseudometric does not depend on the side naming the split.
example : splitDelta ({0, 1} : Finset (Fin 4)) = splitDelta {2, 3} := by
  rw [← splitDelta_compl]
  congr 1

/-! ### A ranked rooted tree with clades of sizes `2, 1, 1` -/

/-- The chain of partitions $0|1|2|3$, $01|2|3$, $0123$ of a ranked rooted tree on four leaves
whose root is a tritomy with daughter clades $\{0, 1\}$, $\{2\}$ and $\{3\}$. -/
def rootedExample : EquidistantTritomy 4 where
  K := {Setoid.ker ![0, 1, 2, 3], Setoid.ker ![0, 0, 1, 2], Setoid.ker ![0, 0, 0, 0]}
  below := Setoid.ker ![0, 0, 1, 2]
  above := Setoid.ker ![0, 0, 0, 0]
  A := {0, 1}
  B := {2}
  C := {3}
  below_mem := by simp
  above_mem := by simp
  A_nonempty := by decide
  B_nonempty := by decide
  C_nonempty := by decide
  disjoint_AB := by decide
  disjoint_AC := by decide
  disjoint_BC := by decide
  below_A := by simp only [Setoid.ker_def]; decide
  below_B := by simp only [Setoid.ker_def]; decide
  below_C := by simp only [Setoid.ker_def]; decide
  above_iff := by simp only [Setoid.ker_def]; decide
  le_below_or_above_le := by
    rintro π (rfl | rfl | rfl) <;> simp only [Setoid.le_def, Setoid.ker_def] <;> decide

-- The partitions inserted by the three binary resolutions.
theorem rootedExample_AB : rootedExample.Resolves {0, 1} {2} (Setoid.ker ![0, 0, 0, 1]) := by
  simp only [EquidistantTritomy.resolves_iff, rootedExample, Setoid.ker_def]
  decide

theorem rootedExample_AC : rootedExample.Resolves {0, 1} {3} (Setoid.ker ![0, 0, 1, 0]) := by
  simp only [EquidistantTritomy.resolves_iff, rootedExample, Setoid.ker_def]
  decide

theorem rootedExample_BC : rootedExample.Resolves {2} {3} (Setoid.ker ![0, 0, 1, 1]) := by
  simp only [EquidistantTritomy.resolves_iff, rootedExample, Setoid.ker_def]
  decide

-- The angle between the cones of the resolutions joining `{3}` with `{0, 1}` and with `{2}` is
-- `arccos (-1 / √((2 + 1)(1 + 1)))`.
example : resolutionAngle (partitionDelta '' rootedExample.K)
    (partitionDelta (Setoid.ker ![0, 0, 1, 0])) (partitionDelta (Setoid.ker ![0, 0, 1, 1])) =
    Real.arccos (-1 / √6) := by
  rw [rootedExample.resolutionAngle_equidistant rootedExample_AC rootedExample_BC]
  norm_num [rootedExample]

-- With clade sizes `2, 1, 1` the three angles are not all equal.
example : ¬(resolutionAngle (partitionDelta '' rootedExample.K)
      (partitionDelta (Setoid.ker ![0, 0, 0, 1])) (partitionDelta (Setoid.ker ![0, 0, 1, 0])) =
    resolutionAngle (partitionDelta '' rootedExample.K)
      (partitionDelta (Setoid.ker ![0, 0, 0, 1])) (partitionDelta (Setoid.ker ![0, 0, 1, 1])) ∧
    resolutionAngle (partitionDelta '' rootedExample.K)
      (partitionDelta (Setoid.ker ![0, 0, 0, 1])) (partitionDelta (Setoid.ker ![0, 0, 1, 1])) =
    resolutionAngle (partitionDelta '' rootedExample.K)
      (partitionDelta (Setoid.ker ![0, 0, 1, 0])) (partitionDelta (Setoid.ker ![0, 0, 1, 1]))) := by
  rw [rootedExample.resolutionAngles_equidistant_eq_iff rootedExample_AB rootedExample_AC
    rootedExample_BC]
  decide

-- The three resolution rays span a plane.
example : Module.finrank ℝ (Submodule.span ℝ
    {resolutionRay (partitionDelta '' rootedExample.K) (partitionDelta (Setoid.ker ![0, 0, 0, 1])),
      resolutionRay (partitionDelta '' rootedExample.K) (partitionDelta (Setoid.ker ![0, 0, 1, 0])),
      resolutionRay (partitionDelta '' rootedExample.K)
        (partitionDelta (Setoid.ker ![0, 0, 1, 1]))}) = 2 :=
  rootedExample.finrank_span_resolutionRay_equidistant rootedExample_AB rootedExample_AC
    rootedExample_BC

/-! ### A rooted star tree on three leaves -/

/-- The chain of partitions $0|1|2$, $012$ of the rooted star tree on three leaves, whose root is a
tritomy with daughter clades $\{0\}$, $\{1\}$ and $\{2\}$. -/
def rootedStar : EquidistantTritomy 3 where
  K := {Setoid.ker ![0, 1, 2], Setoid.ker ![0, 0, 0]}
  below := Setoid.ker ![0, 1, 2]
  above := Setoid.ker ![0, 0, 0]
  A := {0}
  B := {1}
  C := {2}
  below_mem := by simp
  above_mem := by simp
  A_nonempty := by decide
  B_nonempty := by decide
  C_nonempty := by decide
  disjoint_AB := by decide
  disjoint_AC := by decide
  disjoint_BC := by decide
  below_A := by simp only [Setoid.ker_def]; decide
  below_B := by simp only [Setoid.ker_def]; decide
  below_C := by simp only [Setoid.ker_def]; decide
  above_iff := by simp only [Setoid.ker_def]; decide
  le_below_or_above_le := by
    rintro π (rfl | rfl) <;> simp only [Setoid.le_def, Setoid.ker_def] <;> decide

-- Three single-leaf clades: all three angles are `2π / 3`.
example : resolutionAngle (partitionDelta '' rootedStar.K)
    (partitionDelta (Setoid.ker ![0, 1, 0])) (partitionDelta (Setoid.ker ![1, 0, 0])) =
    2 * Real.pi / 3 := by
  refine (rootedStar.resolutionAngles_equidistant_of_card_eq (ρAB := Setoid.ker ![0, 0, 1])
    ?_ ?_ ?_ (by decide) (by decide)).2.2 <;>
  · simp only [EquidistantTritomy.resolves_iff, rootedStar, Setoid.ker_def]
    decide

/-! ### Unrooted trees -/

/-- The splits of an unrooted tree on five leaves whose only polytomy is a vertex of degree four,
with blocks $\{0, 1\}$, $\{2\}$, $\{3\}$ and $\{4\}$; the cherry $\{0, 1\}$ adds the splits
$\{0\}$ and $\{1\}$. -/
def unrootedExample : UnrootedTritomy 5 where
  splits := {{0, 1}, {2}, {3}, {4}, {0}, {1}}
  A := {0, 1}
  B := {2}
  C := {3}
  D := {4}
  A_nonempty := by decide
  B_nonempty := by decide
  C_nonempty := by decide
  D_nonempty := by decide
  disjoint_AB := by decide
  disjoint_AC := by decide
  disjoint_AD := by decide
  disjoint_BC := by decide
  disjoint_BD := by decide
  disjoint_CD := by decide
  union_eq_univ := by decide
  A_mem := by simp
  B_mem := by simp
  C_mem := by simp
  D_mem := by simp
  side_subset := by
    rintro S (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1}, by simp⟩
    · exact ⟨{2}, by simp⟩
    · exact ⟨{3}, by simp⟩
    · exact ⟨{4}, by simp⟩
    · exact ⟨{0, 1}, by simp, Or.inl (by decide)⟩
    · exact ⟨{0, 1}, by simp, Or.inl (by decide)⟩

-- Block sizes `(2, 1, 1, 1)`: each of the three angles is `2π / 3`.
example : resolutionAngle (splitDelta '' unrootedExample.splits)
    (splitDelta ({0, 1} ∪ {2})) (splitDelta ({0, 1} ∪ {3})) = 2 * Real.pi / 3 :=
  (unrootedExample.resolutionAngles_unrooted_of_card_eq_one (by decide) (by decide)
    (by decide)).1

-- The same angle from the general formula: `arccos (-(1 + 2) / √(3 · 3 · 2 · 2))`.
example : resolutionAngle (splitDelta '' unrootedExample.splits)
    (splitDelta ({0, 1} ∪ {2})) (splitDelta ({0, 1} ∪ {3})) =
    Real.arccos (-3 / √36) := by
  refine unrootedExample.resolutionAngle_unrooted.trans ?_
  norm_num [unrootedExample]

-- The three resolution rays span a plane.
example : Module.finrank ℝ (Submodule.span ℝ
    {resolutionRay (splitDelta '' unrootedExample.splits) (splitDelta ({0, 1} ∪ {2})),
      resolutionRay (splitDelta '' unrootedExample.splits) (splitDelta ({0, 1} ∪ {3})),
      resolutionRay (splitDelta '' unrootedExample.splits) (splitDelta ({0, 1} ∪ {4}))}) = 2 :=
  unrootedExample.finrank_span_resolutionRay_unrooted

/-- The splits of an unrooted tree on six leaves whose only polytomy is a vertex of degree four,
with blocks $\{0, 1\}$, $\{2, 3\}$, $\{4\}$ and $\{5\}$ and the two cherries $\{0, 1\}$ and
$\{2, 3\}$. -/
def unrootedExample2 : UnrootedTritomy 6 where
  splits := {{0, 1}, {2, 3}, {4}, {5}, {0}, {1}, {2}, {3}}
  A := {0, 1}
  B := {2, 3}
  C := {4}
  D := {5}
  A_nonempty := by decide
  B_nonempty := by decide
  C_nonempty := by decide
  D_nonempty := by decide
  disjoint_AB := by decide
  disjoint_AC := by decide
  disjoint_AD := by decide
  disjoint_BC := by decide
  disjoint_BD := by decide
  disjoint_CD := by decide
  union_eq_univ := by decide
  A_mem := by simp
  B_mem := by simp
  C_mem := by simp
  D_mem := by simp
  side_subset := by
    rintro S (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨{0, 1}, by simp⟩
    · exact ⟨{2, 3}, by simp⟩
    · exact ⟨{4}, by simp⟩
    · exact ⟨{5}, by simp⟩
    · exact ⟨{0, 1}, by simp, Or.inl (by decide)⟩
    · exact ⟨{0, 1}, by simp, Or.inl (by decide)⟩
    · exact ⟨{2, 3}, by simp, Or.inl (by decide)⟩
    · exact ⟨{2, 3}, by simp, Or.inl (by decide)⟩

-- The angle between the cones of the splits `0123 | 45` and `014 | 235` is
-- `arccos (-(2 + 2) / √(4 · 3 · 3 · 2))`.
example : resolutionAngle (splitDelta '' unrootedExample2.splits)
    (splitDelta ({0, 1} ∪ {2, 3})) (splitDelta ({0, 1} ∪ {4})) = Real.arccos (-4 / √72) := by
  refine unrootedExample2.resolutionAngle_unrooted.trans ?_
  norm_num [unrootedExample2]
