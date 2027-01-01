/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsVertexLabelledTreeChildCountEq
import Mathlib.Tactic.NormNum

/-!
# Tests for the counts of vertex-labelled tree-child networks with few reticulations

The three conjuncts of
`WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted.vertexLabelledTreeChildCount_eq`
are evaluated at small numbers of vertices: at the largest odd number with no network and at the
next one.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsVertexLabelledTreeChildCountEq

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

/-- No network with one reticulation has three vertices. -/
example : vertexLabelledTreeChildCount 1 3 = 0 := by
  have h := (vertexLabelledTreeChildCount_eq 1 le_rfl).1
  rw [show Nat.choose (2 * 1) 1 = 2 by decide] at h
  norm_num at h
  exact h

/-- One reticulation and five vertices: `5!` networks. -/
example : vertexLabelledTreeChildCount 1 5 = 120 := by
  have h := (vertexLabelledTreeChildCount_eq 2 one_le_two).1
  rw [show Nat.factorial (2 * 2 + 1) = 120 by decide,
    show Nat.choose (2 * 2) 2 = 6 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- No tree-child network with two reticulations has seven vertices. -/
example : vertexLabelledTreeChildCount 2 7 = 0 := by
  have h := (vertexLabelledTreeChildCount_eq 3 (by norm_num)).2.1
  rw [show Nat.factorial (2 * 3 + 1) = 5040 by decide,
    show Nat.choose (2 * 3) 3 = 20 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- Two reticulations and nine vertices: `7 * 9!` networks. -/
example : vertexLabelledTreeChildCount 2 9 = 7 * 362880 := by
  have h := (vertexLabelledTreeChildCount_eq 4 (by norm_num)).2.1
  rw [show Nat.factorial (2 * 4 + 1) = 362880 by decide,
    show Nat.choose (2 * 4) 4 = 70 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- The range of the third formula starts at five vertices, where the count is zero. -/
example : vertexLabelledTreeChildCount 3 5 = 0 := by
  have h := (vertexLabelledTreeChildCount_eq 2 one_le_two).2.2 le_rfl
  norm_num at h
  exact_mod_cast h

/-- No tree-child network with three reticulations has eleven vertices. -/
example : vertexLabelledTreeChildCount 3 11 = 0 := by
  have h := (vertexLabelledTreeChildCount_eq 5 (by norm_num)).2.2 (by norm_num)
  rw [show Nat.factorial (2 * 5 + 1) = 39916800 by decide,
    show Nat.choose (2 * 5) 5 = 252 by decide] at h
  norm_num at h
  exact_mod_cast h

/-- Three reticulations and thirteen vertices: `106 * 13!` networks. -/
example : vertexLabelledTreeChildCount 3 13 = 106 * 6227020800 := by
  have h := (vertexLabelledTreeChildCount_eq 6 (by norm_num)).2.2 (by norm_num)
  rw [show Nat.factorial (2 * 6 + 1) = 6227020800 by decide,
    show Nat.choose (2 * 6) 6 = 924 by decide] at h
  norm_num at h
  exact_mod_cast h

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkCountsVertexLabelledTreeChildCountEq
