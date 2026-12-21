/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.NNIDistanceDefs
public import Domains.Biology.Phylogenetics.StateConcatenation
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Dist

/-! # Maximum parsimony on the nearest-neighbour interchanges of a tree -/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (UnrootedBinaryTree)
open MetaMathlibExt.Complexity.NPComplete.NNIDistance (IsNNIStep)
open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted (charLength)
open WantedExt.Biology.StateConcatenationWanted (alignmentScore)

open Classical in
/-- Let $T$ be an unrooted tree with all inner vertices of degree three and leaves labelled
bijectively by a finite set $X$ of size $n$. For $k \in \mathbb{N}$, the alignment $A_k(T)$
contains the binary characters whose minimum number of edge changes over extensions to all
vertices is $k$. Fixing the state at any one taxon $x$ to `false` counts each complementary
pair once. An alignment's score is the sum of its character scores, counting repetitions.

* For $0 < k < b(n) = n/8 + 11/9 - \sqrt{9(n/4)^2+16}/18$, $T$ scores strictly less on
  $A_k(T)$ than any tree obtained by exchanging two subtrees across an internal edge.
  The cutoff satisfies $b(n) = n/12 + O(1)$.
* If $n > 9k-11+\sqrt{9k^2-22k+17}$, no such neighbour scores less than $T$ on any
  concatenation of copies of $A_0(T),\ldots,A_k(T)$. Each scores strictly more if at least
  one block of positive index occurs. The empty concatenation is allowed.
* For every $n \ge 8$, some $T$ has a neighbour scoring strictly less on $A_k(T)$ for
  $k=(n-|r-4|)/2$, where $r$ is the remainder of $n$ modulo $8$.
* For $k=1$, and also for $k=2$ when $n \ge 9$, $T$ uniquely minimises the score on
  $A_k(T)$ among all unrooted binary trees on $X$, up to label-preserving isomorphism.

Source: [M. Fischer, *On the Correctness of Maximum Parsimony for Data with Few Substitutions
in the NNI Neighborhood of Phylogenetic Trees* (arXiv:2403.01282, Theorems 1–4, Proposition 1
and Corollary 2) (not read; unverified)][fischer2025nniparsimony]. -/
theorem_wanted parsimonyAlignment_nni {X : Type} [Fintype X] (x : X) :
    let n := Fintype.card X
    let A (T : UnrootedBinaryTree X) (k : ℕ) :=
      Finset.univ.filter fun f : X → Bool =>
        f x = false ∧ charLength T.G (fun y => (T.label y).val) f = k
    let b (m : ℝ) := m / 8 + 11 / 9 - Real.sqrt (9 * (m / 4) ^ 2 + 16) / 18
    (∀ T U : UnrootedBinaryTree X, IsNNIStep T U → ∀ k : ℕ, 0 < k → (k : ℝ) < b n →
      alignmentScore (A T k) T < alignmentScore (A T k) U) ∧
    Asymptotics.IsBigO Filter.atTop (fun m : ℕ => b m - (m : ℝ) / 12) (fun _ => (1 : ℝ)) ∧
    (∀ T U : UnrootedBinaryTree X, IsNNIStep T U → ∀ k : ℕ,
      9 * (k : ℝ) - 11 + Real.sqrt (9 * (k : ℝ) ^ 2 - 22 * (k : ℝ) + 17) < (n : ℝ) →
      ∀ copies : Fin (k + 1) → ℕ,
        let score (V : UnrootedBinaryTree X) := ∑ i, copies i * alignmentScore (A T i.val) V
        score T ≤ score U ∧ ((∃ i, 0 < i.val ∧ 0 < copies i) → score T < score U)) ∧
    (8 ≤ n → ∃ T U : UnrootedBinaryTree X, IsNNIStep T U ∧
      let k := (n - Nat.dist (n % 8) 4) / 2
      alignmentScore (A T k) U < alignmentScore (A T k) T) ∧
    ∀ T U : UnrootedBinaryTree X, ¬ T.Iso U → ∀ k : ℕ, k = 1 ∨ (k = 2 ∧ 9 ≤ n) →
      alignmentScore (A T k) T < alignmentScore (A T k) U

end WantedExt.Biology.Phylogenetics
