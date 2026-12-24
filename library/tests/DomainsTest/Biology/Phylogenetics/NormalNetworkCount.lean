/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.NormalNetworkCount
import Mathlib.Tactic.NormNum

/-!
# Tests for the counts of normal networks with few reticulations

The closed forms give the first nonzero counts: $N_{1,7} = 2520$ (three leaf-labelled
networks), $N_{2,11} = 2 \cdot 11!$ and $N_{3,15} = 16 \cdot 15!$; and $N_{1,5} = 0$.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.NormalNetworkCount

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

example : vertexLabelledNormalCount 1 5 = 0 := by
  have h := (vertexLabelledNormalCount_eq 2 (by norm_num)).1
  norm_num [Nat.choose, Nat.factorial] at h
  exact_mod_cast h

example : vertexLabelledNormalCount 1 7 = 2520 := by
  have h := (vertexLabelledNormalCount_eq 3 (by norm_num)).1
  norm_num [Nat.choose, Nat.factorial] at h
  exact_mod_cast h

example : vertexLabelledNormalCount 2 11 = 2 * Nat.factorial 11 := by
  have h := (vertexLabelledNormalCount_eq 5 (by norm_num)).2.1
  norm_num [Nat.choose, Nat.factorial] at h ⊢
  exact_mod_cast h

example : vertexLabelledNormalCount 3 15 = 16 * Nat.factorial 15 := by
  have h := (vertexLabelledNormalCount_eq 7 (by norm_num)).2.2 (by norm_num)
  norm_num [Nat.choose, Nat.factorial] at h ⊢
  exact_mod_cast h

end DomainsTest.Biology.Phylogenetics.NormalNetworkCount
