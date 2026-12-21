/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CollessLikeIndices
import Mathlib.Tactic.NormNum

/-! # Tests for sound Colless-like balance indices

* The tree whose root has as children the star with four leaves and the fully symmetric tree with
  two cherries is not fully symmetric, but its Colless-like index with the mean deviation from the
  median and the number of leaves as size is $0$; with $f(n) = e^n$ it is positive.
* For the rooted binary tree with three leaves, the Colless-like index with the mean deviation from
  the median is $(f(0) + f(2))/2$.
-/

public section

namespace DomainsTest.Biology.Phylogenetics.CollessLikeIndices

open Domains.Biology.Phylogenetics.CollessLikeIndices RTree
open MathlibExt.Biology.Phylogenetics.TreeCount

-- A leaf, a cherry, the star with four leaves, and the tree with two cherries below its root.
@[nolint docBlame] abbrev leaf : RTree := node []
@[nolint docBlame] abbrev cherry : RTree := node [leaf, leaf]
@[nolint docBlame] abbrev star4 : RTree := node [leaf, leaf, leaf, leaf]
@[nolint docBlame] abbrev twoCherries : RTree := node [cherry, cherry]

/-- The rooted tree whose root has two children, the star with four leaves and the tree whose root
has two children with two leaves each, is not fully symmetric (at the root the two subtrees are not
isomorphic) and has no node of out-degree $1$. Its Colless-like index with the mean deviation from
the median as dissimilarity and the number of leaves as size, $f(0) = 1$ and $f(n) = 0$ for
$n \ge 1$, is $0$, and with $f(n) = e^n$ it is positive. -/
theorem star_and_cherries :
    NoUnary (node [star4, twoCherries]) ∧ ¬FullySymmetric (node [star4, twoCherries]) ∧
      collessLike mdm (fun n => if n = 0 then 1 else 0) (node [star4, twoCherries]) = 0 ∧
      0 < collessLike mdm (fun n => Real.exp n) (node [star4, twoCherries]) := by
  have hD := isDissimilarity_mdm_sampleSd_sampleVar.1
  have hleaf : NoUnary leaf := noUnary_node.2 ⟨by simp, fun i => i.elim0⟩
  have hfleaf : FullySymmetric leaf := fullySymmetric_node.2 ⟨fun i => i.elim0, fun i => i.elim0⟩
  have hcherry : NoUnary cherry := noUnary_node.2 ⟨by simp, fun i => by fin_cases i <;> exact hleaf⟩
  have hstar : NoUnary star4 := noUnary_node.2 ⟨by simp, fun i => by fin_cases i <;> exact hleaf⟩
  have htwo : NoUnary twoCherries :=
    noUnary_node.2 ⟨by simp, fun i => by fin_cases i <;> exact hcherry⟩
  have hNU : NoUnary (node [star4, twoCherries]) :=
    noUnary_node.2 ⟨by simp, fun i => by fin_cases i; exacts [hstar, htwo]⟩
  have hnFS : ¬FullySymmetric (node [star4, twoCherries]) := by
    intro h
    have hiso := (fullySymmetric_node.1 h).2 ⟨0, by simp⟩ ⟨1, by simp⟩
    have := Iso.length_eq (ts := [leaf, leaf, leaf, leaf]) (us := [cherry, cherry]) hiso
    simp at this
  have hfcherry : FullySymmetric cherry :=
    fullySymmetric_node.2 ⟨fun i => by fin_cases i <;> exact hfleaf,
      fun i j => by fin_cases i <;> fin_cases j <;> exact Iso.refl _⟩
  have hfstar : FullySymmetric star4 :=
    fullySymmetric_node.2 ⟨fun i => by fin_cases i <;> exact hfleaf,
      fun i j => by fin_cases i <;> fin_cases j <;> exact Iso.refl _⟩
  have hftwo : FullySymmetric twoCherries :=
    fullySymmetric_node.2 ⟨fun i => by fin_cases i <;> exact hfcherry,
      fun i j => by fin_cases i <;> fin_cases j <;> exact Iso.refl _⟩
  refine ⟨hNU, hnFS, ?_, ?_⟩
  · have hsize : fSize (fun n => if n = 0 then 1 else 0) star4 =
        fSize (fun n => if n = 0 then 1 else 0) twoCherries := by
      simp [star4, twoCherries, cherry, leaf, fSize_node, Fin.sum_univ_four]
      norm_num
    rw [collessLike_node]
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, OfNat.ofNat_ne_zero, ↓reduceIte,
      Fin.sum_univ_two, List.ofFn_succ, List.ofFn_zero, Fin.isValue, Fin.getElem_fin, Fin.val_zero,
      List.getElem_cons_zero, Fin.succ_zero_eq_one, Fin.val_one, List.getElem_cons_succ]
    rw [collessLike_eq_zero_of_fullySymmetric hD _ _ hfstar,
      collessLike_eq_zero_of_fullySymmetric hD _ _ hftwo, hsize, add_zero, add_zero]
    refine (hD.2.2 _ (by simp)).2 ?_
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl
  · exact lt_of_le_of_ne (collessLike_nonneg hD _ _)
      fun h => hnFS (((isSound_exp hD) _ hNU).1 h.symm)

/-- For the rooted binary tree with three leaves, a cherry and a leaf below the root, and every
$f : \mathbb N \to \mathbb R$ with $f(0) + f(2) \ge 0$, the Colless-like index with the mean
deviation from the median as dissimilarity is $(f(0) + f(2))/2$. -/
theorem threeLeaves (f : ℕ → ℝ) (hf : 0 ≤ f 0 + f 2) :
    collessLike mdm f (ofPlaneTree (.node (.node (.leaf ()) (.leaf ())) (.leaf ()))) =
      (f 0 + f 2) / 2 := by
  rw [(collessLike_ofPlaneTree f hf _).1]
  simp [PlaneTree.collessIndex_node, PlaneTree.leaves, Nat.dist]

end DomainsTest.Biology.Phylogenetics.CollessLikeIndices
