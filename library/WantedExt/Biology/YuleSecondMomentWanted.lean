/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.Choose.Basic

/-! # Recursive shape indices under the Yule model -/

@[expose] public section

namespace WantedExt.Biology.YuleSecondMomentWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open scoped BigOperators

/-- Descendant-leaf counts, with one entry for each internal vertex of a planar drawing. -/
def internalLeafCounts : PlaneTree ℕ → Multiset ℕ
  | .leaf _ => 0
  | .node l r =>
      (l.leaves.card + r.leaves.card) ::ₘ (internalLeafCounts l + internalLeafCounts r)

private theorem internalLeafCounts_swap {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t) :
    internalLeafCounts s = internalLeafCounts t := by
  induction h with
  | root l r => simp [internalLeafCounts, add_comm]
  | left r h ih => simp only [internalLeafCounts, swap_leaves h, ih]
  | right l h ih => simp only [internalLeafCounts, swap_leaves h, ih]

/-- The concrete Yule probability formula `2^(n-1)/n! * ∏ᵥ 1/(κ(v)-1)` on unordered,
distinctly labeled rooted binary trees, where `κ(v)` counts the leaves below internal vertex `v`.
The product is independent of the chosen planar drawing. Normalization is a conclusion below.
Source: Cardona, Mir and Rosselló (2012), equation (1),
https://doi.org/10.48550/arXiv.1202.6573. -/
noncomputable def yuleLaw (X : Finset ℕ) : RootedBinaryTree X → ℝ :=
  RootedBinaryTree.lift
    (fun t => (2 : ℝ) ^ (X.card - 1) / (Nat.factorial X.card : ℝ) *
      ((internalLeafCounts t).map (fun k : ℕ => 1 / ((k : ℝ) - 1))).prod)
    (fun h => by simp only [internalLeafCounts_swap h])

/-- A real-valued index on unordered rooted binary trees. -/
def TreeIndex := (X : Finset ℕ) → RootedBinaryTree X → ℝ

/-- A tree index `I` is recursive with symmetric toll `f` when it is unchanged by relabeling the
leaves along any injective map of labels, `f(a, b) = f(b, a)` for all `a, b`, and for trees `l` and
`r` on disjoint nonempty label sets `X` and `Y`, the tree joining them at a new root has index
`I(l) + I(r) + f(|X|, |Y|)`. -/
def IsRecursive (I : TreeIndex) (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ (X : Finset ℕ) (e : ℕ ↪ ℕ) (t : RootedBinaryTree X),
    I (X.map e) (RootedBinaryTree.relabel e t) = I X t) ∧
  (∀ a b : ℕ, f a b = f b a) ∧
  (∀ (X Y : Finset ℕ) (_hX : X.Nonempty) (_hY : Y.Nonempty) (h : Disjoint X Y)
    (l : RootedBinaryTree X) (r : RootedBinaryTree Y),
    I (X.disjUnion Y h) (RootedBinaryTree.join h l r) =
      I X l + I Y r + f X.card Y.card)

/-- The `r`th moment under the concrete Yule weights on leaf labels `{1, …, n}`.
The tree space is finite; the unused zero-leaf moment is set to zero. -/
noncomputable def yuleMoment (I : TreeIndex) (r n : ℕ) : ℝ :=
  if (Finset.Icc 1 n).Nonempty then
    ∑' t : RootedBinaryTree (Finset.Icc 1 n),
      yuleLaw (Finset.Icc 1 n) t * I (Finset.Icc 1 n) t ^ r
  else 0

/-- The toll difference `ε(a,b) = f(a,b+1) - f(a,b)`. -/
def epsilon (f : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := f a (b + 1) - f a b

/-- The mean difference `R(j) = E[I_{j+1}] - E[I_j]`. -/
noncomputable def meanIncrement (I : TreeIndex) (j : ℕ) : ℝ :=
  yuleMoment I 1 (j + 1) - yuleMoment I 1 j

/-- The concrete Yule weights are nonnegative and normalized on every nonempty finite label
set, and satisfy the splitting rule for trees on disjoint nonempty label sets. For every
recursive real-valued shape index with symmetric toll `f`, their second moment satisfies the
sum recursion for every `n ≥ 2`. If the singleton mean is zero, it also satisfies the first-order
recursion, with `epsilon` and `meanIncrement` representing the toll and mean differences.
No singleton normalization of the index is required for the general second-moment recursion.
The source's invariance under isomorphisms and leaf relabelings is encoded by the tree quotient
and `IsRecursive`; finiteness makes all moments finite without integrability assumptions.

Source: Gabriel Cardona, Arnau Mir and Francesc Rosselló, "Exact formulas for the variance of
several balance indices under the Yule model" (2012), equation (1), Lemma 1 (which states the
splitting rule for a subset of `{1, …, n}` and its complement), Lemma 3 and Corollary 1,
https://doi.org/10.48550/arXiv.1202.6573. -/
public theorem_wanted yule_secondMoment_recursion :
    (∀ (X : Finset ℕ) (_hX : X.Nonempty),
      (∀ t : RootedBinaryTree X, 0 ≤ yuleLaw X t) ∧
        (∑' t : RootedBinaryTree X, yuleLaw X t) = 1) ∧
    (∀ (X Y : Finset ℕ) (_hX : X.Nonempty) (_hY : Y.Nonempty) (h : Disjoint X Y)
      (l : RootedBinaryTree X) (r : RootedBinaryTree Y),
      yuleLaw (X.disjUnion Y h) (RootedBinaryTree.join h l r) =
        2 / ((((X.card + Y.card : ℕ) : ℝ) - 1) *
          (Nat.choose (X.card + Y.card) X.card : ℝ)) * yuleLaw X l * yuleLaw Y r) ∧
    (∀ (I : TreeIndex) (f : ℕ → ℕ → ℝ) (_hRecursive : IsRecursive I f),
      let m := yuleMoment I 1
      let q := yuleMoment I 2
      ∀ (n : ℕ) (_hn : 2 ≤ n),
        (q n = 1 / ((n : ℝ) - 1) *
          ∑ k ∈ Finset.Icc 1 (n - 1),
            (2 * q k + 4 * f k (n - k) * m k +
              2 * m k * m (n - k) + f k (n - k) ^ 2)) ∧
        (m 1 = 0 →
          q n = (n : ℝ) / ((n : ℝ) - 1) * q (n - 1) +
            4 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2), epsilon f k (n - 1 - k) * m k) +
            4 / ((n : ℝ) - 1) * f (n - 1) 1 * m (n - 1) +
            2 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2), m k * meanIncrement I (n - k - 1)) +
            f (n - 1) 1 ^ 2 / ((n : ℝ) - 1) +
            1 / ((n : ℝ) - 1) *
              (∑ k ∈ Finset.Icc 1 (n - 2),
                (f k (n - k) ^ 2 - f k (n - k - 1) ^ 2))))

end WantedExt.Biology.YuleSecondMomentWanted
