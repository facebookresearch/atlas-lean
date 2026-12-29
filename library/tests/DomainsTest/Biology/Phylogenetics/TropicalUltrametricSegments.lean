/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Phylogenetics.TropicalUltrametricSegments

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for tropical line segments in the space of ultrametrics

On three leaves, the segment between a tree with the cherry $\{0, 1\}$ and one with the cherry
$\{1, 2\}$ passes through the star tree, and the endpoints have the expected clades. On four
leaves, two trees sharing the clade $\{0, 1\}$ keep it at every point of their segment. The tree
with the cherry $\{0, 1\}$ lies in the tropical polytope spanned by itself, and its type there at
the pair $(0, 1)$ is the whole index set.
-/

open Domains.Biology.Phylogenetics.TropicalUltrametricSegments

namespace DomainsTest.Biology.Phylogenetics.TropicalUltrametricSegments

/-- The tree with the cherry $\{0, 1\}$ at height $1/2$ and root height $1$. -/
private noncomputable def cherry01 : Fin 3 → Fin 3 → ℝ := ![![0, 1, 2], ![1, 0, 2], ![2, 2, 0]]

/-- The tree with the cherry $\{1, 2\}$. -/
private noncomputable def cherry12 : Fin 3 → Fin 3 → ℝ := ![![0, 2, 2], ![2, 0, 1], ![2, 1, 0]]

private lemma isTropicalUltrametric_cherry01 : IsTropicalUltrametric cherry01 := by
  refine ⟨fun i j => ?_, fun i j k hij hjk hik => ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cherry01]

private lemma isTropicalUltrametric_cherry12 : IsTropicalUltrametric cherry12 := by
  refine ⟨fun i j => ?_, fun i j k hij hjk hik => ?_⟩
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cherry12]

/-- $\{0, 1\}$ is a clade of the first tree. -/
example : IsClade cherry01 {0, 1} := by
  refine ⟨Finset.subset_univ _, fun i hi j hj hij k _ hk => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [cherry01]

/-- $\{0, 1\}$ is not a clade of the second tree. -/
example : ¬IsClade cherry12 {0, 1} := fun h => by
  have := h.2 0 (by simp) 1 (by simp) (by decide) 2 (Finset.mem_univ _) (by decide)
  norm_num [cherry12] at this

/-- The point $\max(u, v)$ of the segment is the star tree: all distances are $2$. -/
example : ∃ w ∈ tropicalSegment cherry01 cherry12, ∀ i j, i ≠ j → w i j = 2 := by
  refine ⟨_, ⟨(0, 0), rfl⟩, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> simp_all [cherry01, cherry12]

/-- Every point of the segment is an ultrametric. -/
example (w : Fin 3 → Fin 3 → ℝ) (hw : w ∈ tropicalSegment cherry01 cherry12) :
    IsTropicalUltrametric w :=
  isTropicalUltrametric_cherry01.of_mem_tropicalSegment isTropicalUltrametric_cherry12 hw

/-- Two trees on four leaves with the clade $\{0, 1\}$: $(((0, 1), 2), 3)$ and
$((0, 1), (2, 3))$. -/
private noncomputable def caterpillar : Fin 4 → Fin 4 → ℝ :=
  ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 2, 0, 3], ![3, 3, 3, 0]]

private noncomputable def balanced : Fin 4 → Fin 4 → ℝ :=
  ![![0, 2, 4, 4], ![2, 0, 4, 4], ![4, 4, 0, 1], ![4, 4, 1, 0]]

private lemma isClade_pair (u : Fin 4 → Fin 4 → ℝ) (h : ∀ k : Fin 4, k ≠ 0 → k ≠ 1 →
    u 0 1 < u 0 k ∧ u 1 0 < u 1 k) : IsClade u {0, 1} := by
  refine ⟨Finset.subset_univ _, fun i hi j hj hij k _ hk => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
  push Not at hk
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact (h k hk.1 hk.2).1
  · exact (h k hk.1 hk.2).2
  · exact absurd rfl hij

/-- The clade $\{0, 1\}$ of both trees is a clade of every point of their segment. -/
example (w : Fin 4 → Fin 4 → ℝ) (hw : w ∈ tropicalSegment caterpillar balanced) :
    IsClade w {0, 1} := by
  refine IsCladeOn.of_mem_tropicalSegment (isClade_pair _ fun k h0 h1 => ?_)
    (isClade_pair _ fun k h0 h1 => ?_) hw <;>
    fin_cases k <;> simp_all [caterpillar, balanced] <;> norm_num

/-- The left endpoint lies on the segment. -/
example : caterpillar ∈ tropicalSegment caterpillar balanced :=
  left_mem_tropicalSegment _ _

/-- The ultrametric with the cherry $\{0, 1\}$ lies in the tropical polytope spanned by itself. -/
example : cherry01 ∈ tropicalPolytope ![cherry01] :=
  ⟨fun _ => 0, fun i j _ => ⟨fun l => by fin_cases l; simp, ⟨0, by simp⟩⟩⟩

/-- With respect to the one-element family of the ultrametric with the cherry $\{0, 1\}$, the type
of that ultrametric at the pair $(0, 1)$ is the whole index set. -/
example : tropicalType ![cherry01] cherry01 0 1 = Set.univ := by
  ext l
  fin_cases l
  simp [tropicalType]

end DomainsTest.Biology.Phylogenetics.TropicalUltrametricSegments
