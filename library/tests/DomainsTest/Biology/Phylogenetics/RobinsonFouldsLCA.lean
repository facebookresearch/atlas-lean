/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.RobinsonFouldsLCA

/-!
# Tests for the Robinson–Foulds distance via the LCA mapping

On the leaves `L = {0, 1, 2, 3}`: the tree `S` whose root has the children `{0, 1}`, `2` and `3`,
the fully binary tree `T = (((0, 1), 2), 3)`, which has the cluster `{0, 1}` of `S`, and the
fully binary tree `T' = (((0, 2), 1), 3)`, which does not. The distances are computed directly
and compared with the theorem's formula, and the cluster test of the theorem decides that the
internal cluster `{0, 1}` of `S` is missing from `T'`.
-/

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)
open Domains.Biology.Phylogenetics.RobinsonFouldsLCA

namespace DomainsTest.Biology.Phylogenetics.RobinsonFouldsLCA

section Trees

variable (L : Finset ℕ) (HS HT HT' : Finset (Finset ℕ)) (hL : L = {0, 1, 2, 3})
  (hS : HS = {{0, 1, 2, 3}, {0, 1}, {0}, {1}, {2}, {3}})
  (hT : HT = {{0, 1, 2, 3}, {0, 1, 2}, {0, 1}, {0}, {1}, {2}, {3}})
  (hT' : HT' = {{0, 1, 2, 3}, {0, 1, 2}, {0, 2}, {0}, {1}, {2}, {3}})

include hL hS hT hT'

-- The three trees are encoded by a hierarchy and two binary hierarchies.
example : IsHierarchy L HS ∧ IsBinaryHierarchy L HT ∧ IsBinaryHierarchy L HT' := by
  subst_vars
  unfold IsHierarchy IsBinaryHierarchy
  decide

-- `S` has one non-root internal node, the binary trees two each.
example : internalClusters L HS = {{0, 1}} ∧ internalClusters L HT = {{0, 1, 2}, {0, 1}} ∧
    internalClusters L HT' = {{0, 1, 2}, {0, 2}} := by
  subst_vars
  decide

-- The shared cluster `{0, 1}` is its own least common ancestor in `T`; in `T'` its least common
-- ancestor has the cluster `{0, 1, 2}`.
example : lcaCluster L HT {0, 1} = {0, 1} ∧ lcaCluster L HT' {0, 1} = {0, 1, 2} := by
  subst_vars
  decide

-- The distances: `RF(S, T) = 2 - 1 + 2 · 0 = 1` and `RF(S, T') = 2 - 1 + 2 · 1 = 3`.
example : rfDist L HS HT = 1 ∧ rfDist L HS HT' = 3 := by
  subst_vars
  decide

-- The theorem's formula for `RF(S, T')`, with `F_T' = {{0, 1}}`.
example : (rfDist L HS HT' : ℤ) = 2 - 1 + 2 * 1 := by
  subst_vars
  rw [(rfDist_eq_and_mem_internalClusters_iff (by unfold IsHierarchy; decide)
    (by unfold IsBinaryHierarchy; decide)).1]
  decide

-- The cluster test of the theorem: `{0, 1}` has two leaves and its least common ancestor in `T'`
-- three, so `{0, 1}` is not a cluster of a non-root internal node of `T'`.
example : ({0, 1} : Finset ℕ) ∉ internalClusters L HT' := by
  subst_vars
  rw [(rfDist_eq_and_mem_internalClusters_iff (HS := {{0, 1, 2, 3}, {0, 1}, {0}, {1}, {2}, {3}})
    (by unfold IsHierarchy; decide) (by unfold IsBinaryHierarchy; decide)).2 {0, 1}
    (by decide)]
  decide

end Trees

end DomainsTest.Biology.Phylogenetics.RobinsonFouldsLCA
