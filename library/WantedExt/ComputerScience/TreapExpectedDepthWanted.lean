/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.Treap
public import CSLibExt.Algorithms.Lean.Random.ExpectedCost
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Probability.Independence.Basic

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace Cslib.Algorithms.Lean.Treap

/-- Number of priorities strictly smaller than the priority of the indexed key. -/
noncomputable def priorityRank {n : ℕ} (priorities : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter fun j => priorities j < priorities i).card

/-- Edge depth of a present key in an ordered key tree; the root has depth zero.
The empty tree is assigned zero. -/
def edgeDepth {κ : Type*} [LinearOrder κ] (key : κ) : BinaryTree κ → ℕ
  | .nil => 0
  | .node root left right =>
      if key < root then edgeDepth key left + 1
      else if root < key then edgeDepth key right + 1
      else 0

/-- **Treap law and exact expected edge depth.** For strictly increasing keys and
independent measurable real priorities with a common atomless probability law, a valid
min-heap treap containing exactly those keys with their priority ranks has the same key-tree
law as insertion in uniformly random order. Ranking preserves the priority comparisons
almost surely; atomlessness expresses the continuous-distribution assumption and makes ties
null. The supplied tree is any realization of this rank representation, with invariants and
entries required almost everywhere.

For the one-based key index `k.val + 1`, the expected number of edges from the root is
`H_(k.val + 1) + H_(n - k.val) - 2` in both models, where `harmonic` is the harmonic sum.
Expectations are in `ℝ≥0∞`; the finite rational formula is embedded using `ENNReal.ofReal`.
The `TimeM` annotation records edge depth alone. `BinarySearchTree.fromList` inserts from
the end of its list; reversing a uniform rearrangement preserves its law.

Source: R. Seidel and C. R. Aragon, *Randomized Search Trees*, Algorithmica 16(4–5),
464–497 (1996), ancestor lemma and §4.1, Corollary 4.5 and Theorem 4.7(i).
https://rtheunissen.github.io/bst/docs/references/1996_seidel_aragon.pdf
The source's ancestor count includes the key itself and uses the opposite heap convention;
edge depth excludes the key, and reversing a uniform priority order preserves its law. -/
theorem_wanted key_tree_law_and_expected_depth
    {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω]
    (n : ℕ) (hn : 1 ≤ n) (keys : Fin n → κ) (hkeys : StrictMono keys)
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ν : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure ν]
    [MeasureTheory.NoAtoms ν]
    (priorities : Fin n → Ω → ℝ)
    (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ)
    (trees : Ω → Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin n, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i) :
    (∀ tree : BinaryTree κ,
      μ {ω | Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree) ∧
    (∀ k : Fin n,
      (∫⁻ ω, (edgeDepth (keys k) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ) ∧
      TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys k) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) =
        ENNReal.ofReal ((harmonic (k.val + 1) + harmonic (n - k.val) - 2 : ℚ) : ℝ))

end Cslib.Algorithms.Lean.Treap
