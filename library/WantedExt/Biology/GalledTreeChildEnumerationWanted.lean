/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.GalledTreeChildEnumeration
public import Domains.Biology.Phylogenetics.TreeChildNetworkGrowth
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-! # Enumeration and reticulation laws of galled tree-child networks

The presentations used below already enforce a simple rooted binary DAG, a unary root, a
bijection between the leaves and the labels, and a non-reticulate child for every non-leaf.
Galls in this class need not be vertex-disjoint from each other.
-/

@[expose] public section

namespace GalledTreeChild

open WantedExt.Biology.TreeChildNetworkGrowthWanted
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction

/-- On a finite digraph, an arm from `a` to `b` is a directed sequence of `k` edges with
endpoints `a,b` and every interior vertex of indegree one and outdegree two. In a DAG it
cannot repeat a vertex.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, before Definition 3,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def treeArm {V : Type*} [Fintype V] (G : Digraph V) (a b : V) (k : ℕ)
    (p : Fin (k + 1) → V) : Prop :=
  p 0 = a ∧ p (Fin.last k) = b ∧ (∀ j : Fin k, G.Adj (p j.castSucc) (p j.succ)) ∧
    ∀ j, j ≠ 0 → j ≠ Fin.last k → inDegree G (p j) = 1 ∧ outDegree G (p j) = 2

/-- In a finite tree-child network `G`, every indegree-two vertex `r` is the common end of
two edge-disjoint directed paths from the same tree vertex, with only tree vertices in their
interiors. A tree vertex has indegree one and outdegree two. This predicate only imposes the
gall condition; binarity and acyclicity belong to the underlying network presentation.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Definitions 1, 3 and 5,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
def IsGalled {V : Type*} [Fintype V] (G : Digraph V) : Prop :=
  ∀ r, inDegree G r = 2 → ∃ a, (inDegree G a = 1 ∧ outDegree G a = 2) ∧
    ∃ (k l : ℕ) (p : Fin (k + 1) → V) (q : Fin (l + 1) → V),
      treeArm G a r k p ∧ treeArm G a r l q ∧ ∀ (i : Fin k) (j : Fin l),
        (p i.castSucc, p i.succ) ≠ (q j.castSucc, q j.succ)

/-- On a finite digraph, count the indegree-two vertices with a child of positive outdegree.
On a binary network these are precisely the reticulations not followed by a leaf.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Theorem 31,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def innerCount {V : Type*} [Fintype V] (G : Digraph V) : ℕ :=
  Nat.card {r : V // inDegree G r = 2 ∧ ∃ w, G.Adj r w ∧ outDegree G w ≠ 0}

/-- `jointCount n k i` counts leaf-labelled binary tree-child networks with `n` leaves, `k`
reticulations, all in tree cycles, and exactly `i` reticulations whose child is not a leaf.
Vertices other than the labelled leaves have no names: presentations are counted up to
root-, adjacency- and leaf-label-preserving isomorphism.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Definitions 1, 3, 5
and Theorem 31, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def jointCount (n k i : ℕ) : ℕ :=
  let P := {p : LeafLabelledPresentation n k // IsGalled p.val.1 ∧ innerCount p.val.1 = i}
  Nat.card (Quot (fun a b : P => LeafLabelledIso n k a.val b.val))

/-- For every leaf count `n` and reticulation count `k`, the number of galled tree-child DAGs
with these counts and no reticulation followed by an internal vertex equals the one-component
weight `choose(n,k) B(n,k)`. The DAGs are counted up to root- and leaf-label-preserving
isomorphism; the set of labels below reticulations is not prescribed.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Definition 11, Lemma 14,
equation (6) and Proposition 17(i), https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
public theorem_wanted jointCount_zero_eq_oneComponentCount :
    ∀ n k : ℕ, jointCount n k 0 = oneComponentCount n k

/-- `GTC(n,k)` sums the joint counts for `i = 0,…,k`: the number not followed by a leaf
cannot exceed the total number of reticulations.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §§1, 4,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def countWithReticulations (n k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), jointCount n k i

/-- `GTC(n) = ∑_{0 ≤ k < n} GTC(n,k)`, zero for `n = 0`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, §1 before Theorem 6,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def networkCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, countWithReticulations n k

/-- For every positive size `n`, enumerating isomorphism classes of galled tree-child DAGs
gives both the cardinality of the decorated labelled hierarchies and the recursive component
count. For these same sizes, no class with `k ≥ n` exists
and the class with `k = n−1` is nonempty.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Proposition 15 and
Lemma 19, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
public theorem_wanted networkCount_componentDecomposition :
    ∀ n : ℕ, 0 < n → networkCount n = Nat.card (DecoratedHierarchy n) ∧
    networkCount n = componentCount n ∧
    (∀ k, n ≤ k → countWithReticulations n k = 0) ∧ 0 < countWithReticulations n (n - 1)

/-- As the number of labelled leaves `n` tends to infinity, with `Dₙ = (2/e²)ⁿ n²ⁿ`, the
total count is equivalent to `Dₙ exp(2√n) n^(−5/4)/(2 exp(1/4))` and the maximally
reticulated count to `Dₙ √(eπ) n^(−1/2)`. The latter is little-o of the total. For each fixed
natural `k`, including zero, the count at `k` is equivalent to
`2^(k−1) √2 / k! · (2/e)ⁿ n^(n+2k−1)`.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Theorems 6, 22, 24
and Remark 23, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
public theorem_wanted networkCount_asymptotics :
    let D := fun n : ℕ => (2 / Real.exp 2) ^ n * (n : ℝ) ^ (2 * n)
    (fun n : ℕ => (networkCount n : ℝ)) ~[atTop]
        (fun n => 1 / (2 * Real.exp (1 / 4)) * (n : ℝ) ^ (-(5 / 4) : ℝ) *
          Real.exp (2 * Real.sqrt n) * D n) ∧
    (fun n : ℕ => (countWithReticulations n (n - 1) : ℝ)) ~[atTop]
        (fun n => Real.sqrt (Real.exp 1 * Real.pi) * (n : ℝ) ^ (-(1 / 2) : ℝ) * D n) ∧
    (fun n : ℕ => (countWithReticulations n (n - 1) : ℝ)) =o[atTop]
        (fun n => (networkCount n : ℝ)) ∧
    ∀ k : ℕ, (fun n : ℕ => (countWithReticulations n k : ℝ)) ~[atTop]
      (fun n => ((2 : ℝ) ^ k / 2 * Real.sqrt 2 / k.factorial) * (2 / Real.exp 1) ^ n *
        (n : ℝ) ^ (n + 2 * k - 1))

/-- Sum `f(i,k)` over uniform isomorphism classes at leaf count `n`, each pair weighted by
its joint count divided by the total. The first argument counts reticulations not followed by
a leaf; the second counts all reticulations. Division by zero is totalized at the empty size.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, uniform model before
Theorem 8 and Theorem 31, https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
noncomputable def uniformAverage (n : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (k + 1), (jointCount n k i : ℝ) * f i k) /
    networkCount n

/-- For uniform networks of size `n` as `n → ∞`, write `R` for the total reticulations,
`I` for those not followed by a leaf, and `μₙ, vₙ` for the mean and variance of `R`.
Then `μₙ = n − √n + o(√n)` and `vₙ ∼ √n/2`. The standardized `R` tends in distribution
to a standard Gaussian, and `(I,(R−n+√n)/(n/4)^(1/4))` tends to the product of the
Poisson law of mean `1/4` and the standard Gaussian. Both weak limits test all bounded
continuous functions on their respective spaces.

Sources: Chang, Fuchs and Yu, *Galled Tree-Child Networks*, AofA 2024, Theorems 8 and 31,
https://doi.org/10.4230/LIPIcs.AofA.2024.8. -/
public theorem_wanted reticulation_limitLaws :
    let μ := fun n => uniformAverage n (fun _ k => k)
    let v := fun n => uniformAverage n (fun _ k => ((k : ℝ) - μ n) ^ 2)
    (fun n : ℕ => μ n - ((n : ℝ) - Real.sqrt n)) =o[atTop] (fun n => Real.sqrt n) ∧
    v ~[atTop] (fun n : ℕ => Real.sqrt n / 2) ∧
    (∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => uniformAverage n
        (fun _ k => f (((k : ℝ) - μ n) / Real.sqrt (v n)))) atTop
      (𝓝 (∫ x, f x ∂(gaussianReal 0 1)))) ∧
    ∀ f : (ℕ × ℝ) →ᵇ ℝ, Tendsto (fun n => uniformAverage n
        (fun i k => f (i, ((k : ℝ) - n + Real.sqrt n) / ((n : ℝ) / 4) ^ (1 / 4 : ℝ)))) atTop
      (𝓝 (∫ p, f p ∂((poissonMeasure (1 / 4)).prod (gaussianReal 0 1))))

end GalledTreeChild
