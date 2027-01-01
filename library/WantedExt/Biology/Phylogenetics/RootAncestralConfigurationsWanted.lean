/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.AncestralConfigurationLattice
public import Mathlib.Analysis.Asymptotics.ExpGrowth
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import WantedExt.Biology.SpeciationCountsWanted
import Domains.Biology.PopulationGenetics.AncestralConfigurationProduct

/-!
# Root ancestral configurations of random matching trees

A gene tree and a species tree share one rooted binary topology, with one gene copy per taxon.
The two sampling schemes below use the ordered, unlabeled representations of the trees. The
lineages of the matching pair are identified by addresses, not by the values stored at leaves.
-/

@[expose] public section

namespace WantedExt.Biology.Phylogenetics.AncestralConfiguration

open Domains.Biology.PopulationGenetics.AncestralConfiguration
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.SpeciationCountsWanted (SplitHistory treeExpectation yuleTree
  splitLeaf_nil yuleTree_eq)
open ExpGrowth Filter ProbabilityTheory
open scoped Asymptotics BigOperators Topology

/-- The ordered topology as a planar tree with a unit label at each leaf. The left and right
children retain their order, and `BinaryTree.nil` represents a leaf. -/
def drawing : BinaryTree Unit → PlaneTree Unit
  | .nil => .leaf ()
  | .node _ l r => .node (drawing l) (drawing r)

/-- Number of distinct sets of gene lineages possible just below the species root for a
matching pair with ordered topology `t`. A single leaf has no configurations.

Source: [F. Disanto, M. Fuchs, A. R. Paningbatan and N. A. Rosenberg, *The distributions under
two species-tree models of the number of root ancestral configurations for matching gene trees
and species trees* (§2.4.1, (8)–(10))][disanto2020rootConfigurations]. -/
noncomputable def rootCount (t : BinaryTree Unit) : ℕ :=
  Nat.card (SubtreeRootConfig (drawing t))

/-- Total number of ancestral configurations for a matching pair: sum the root counts of the
subtrees rooted at all nodes of `t`, with zero contribution from each leaf.

Source: [F. Disanto, M. Fuchs, A. R. Paningbatan and N. A. Rosenberg, *The distributions under
two species-tree models of the number of root ancestral configurations for matching gene trees
and species trees* (§§2.4.1–2.4.3, (11)–(12))][disanto2020rootConfigurations]. -/
noncomputable def totalCount : BinaryTree Unit → ℕ
  | .nil => 0
  | .node a l r => rootCount (.node a l r) + totalCount l + totalCount r

/-- For `n ≥ 1`, the average of `f` over ordered unlabeled binary topologies with `n` leaves,
each given equal weight. At `n = 0` the same convention as for one leaf is used.

Source: [F. Disanto, M. Fuchs, A. R. Paningbatan and N. A. Rosenberg, *The distributions under
two species-tree models of the number of root ancestral configurations for matching gene trees
and species trees* (§2.1.2, Lemma 1 and Proposition 1)][disanto2020rootConfigurations]. -/
noncomputable def uniformExpectation (n : ℕ) (f : BinaryTree Unit → ℝ) : ℝ :=
  𝔼 t ∈ BinaryTree.treesOfNumNodesEq (n - 1), f t

/-- For `n ≥ 1`, the average of `f` on the topology of a uniform ordered history with `n`
leaves. The Yule process splits a uniformly chosen leaf at each step; its internal ranks are
forgotten before evaluating `f`. At `n = 0` this also evaluates `f` on a single leaf.

Source: [F. Disanto, M. Fuchs, A. R. Paningbatan and N. A. Rosenberg, *The distributions under
two species-tree models of the number of root ancestral configurations for matching gene trees
and species trees* (§§2.1.4, 2.2, Lemma 3 and Proposition 2)][disanto2020rootConfigurations]. -/
noncomputable def yuleExpectation (n : ℕ) (f : BinaryTree Unit → ℝ) : ℝ :=
  treeExpectation 1 n fun t => f (t.map fun _ => ())

/-- For a matching gene tree and species tree with one gene copy per taxon, write $R_n$ for
the root configuration count on $n$ leaves. Use either uniform labeled topologies (uniform
ordered unlabeled topologies) or Yule–Harding topologies (uniform ordered unlabeled histories).

In each model $R_1 = 0$. For $n \ge 2$ the left subtree has $j$ leaves, $1 \le j < n$, with
probability $C_{j-1} C_{n-j-1}/C_{n-1}$ in the uniform model and $1/(n-1)$ under Yule–Harding,
where $C_i$ denotes the Catalan number of index $i$. The law of $R_n$ is the mixture with
these weights of the laws of $(R_j+1)(R'_{n-j}+1)$ for independent draws of the two counts.

In each model there are positive constants $\mu,v$ such that the mean and variance of
$\log R_n$ are asymptotic to $\mu n$ and $vn$, respectively. The natural logarithm centered
by its actual mean and divided by its actual standard deviation converges in distribution to
the standard normal. In this standardization, $\log 0 = 0$ and division by zero gives zero.

Under Yule–Harding, the mean and variance of $R_n$ are asymptotic to $k_e^n$ and $k_v^n$,
where $k_e = 1/(1-\exp(-2\pi\sqrt{3}/9))$ and $k_v > 1$. For the total count over all nodes,
the mean and variance have exponential orders $k_e$ and $k_v$: the limsups of their logarithms
divided by $n$ are $\log k_e$ and $\log k_v$, respectively, using $\log 0 = -\infty$ here.

Source: [F. Disanto, M. Fuchs, A. R. Paningbatan and N. A. Rosenberg, *The distributions under
two species-tree models of the number of root ancestral configurations for matching gene trees
and species trees* (arXiv:2006.09106v1, 2020, §§2.3–2.4, Lemmas 1 and 3,
Propositions 1–4, 6 and 7)][disanto2020rootConfigurations]. -/
public theorem_wanted rootCount_lognormal_law :
    let splitLaw (E : ℕ → (BinaryTree Unit → ℝ) → ℝ) (p : ℕ → ℕ → ℝ) :=
      E 1 (fun t => if rootCount t = 0 then 1 else 0) = 1 ∧
      ∀ n : ℕ, 2 ≤ n →
        (∀ j ∈ Finset.Ico 1 n, E n (fun t => if t.left.numLeaves = j then 1 else 0) = p n j) ∧
        ∀ k : ℕ, E n (fun t => if rootCount t = k then 1 else 0) =
          ∑ j ∈ Finset.Ico 1 n, p n j * E j (fun l => E (n - j) fun r =>
            if (rootCount l + 1) * (rootCount r + 1) = k then 1 else 0)
    let var (E : ℕ → (BinaryTree Unit → ℝ) → ℝ) (f : BinaryTree Unit → ℝ) (n : ℕ) :=
      E n fun t => (f t - E n f) ^ 2
    let logLaw (E : ℕ → (BinaryTree Unit → ℝ) → ℝ) :=
      let X := fun t => Real.log (rootCount t)
      let m := fun n => E n X
      let V := var E X
      ∃ μ v : ℝ, 0 < μ ∧ 0 < v ∧ m ~[atTop] (fun n => μ * n) ∧
        V ~[atTop] (fun n => v * n) ∧
        ∀ x : ℝ, Tendsto (fun n => E n fun t =>
          if (X t - m n) / Real.sqrt (V n) ≤ x then 1 else 0) atTop
            (𝓝 (cdf (gaussianReal 0 1) x))
    let R := fun t => (rootCount t : ℝ)
    let T := fun t => (totalCount t : ℝ)
    let ke := 1 / (1 - Real.exp (-2 * Real.pi * Real.sqrt 3 / 9))
    splitLaw uniformExpectation (fun n j =>
      (catalan (j - 1) : ℝ) * catalan (n - j - 1) / catalan (n - 1)) ∧
    splitLaw yuleExpectation (fun n _ => 1 / ((n : ℝ) - 1)) ∧
    logLaw uniformExpectation ∧ logLaw yuleExpectation ∧
    ∃ kv : ℝ, 1 < kv ∧
      (fun n => yuleExpectation n R) ~[atTop] (fun n => ke ^ n) ∧
      var yuleExpectation R ~[atTop] (fun n => kv ^ n) ∧
      expGrowthSup (fun n => ENNReal.ofReal (yuleExpectation n T)) = Real.log ke ∧
      expGrowthSup (fun n => ENNReal.ofReal (var yuleExpectation T n)) = Real.log kv

/-! ### Checks on the encodings -/

example (t : BinaryTree Unit) : (drawing t).shape = t := by
  induction t with
  | nil => rfl
  | node a l r hl hr => simp [drawing, PlaneTree.shape, hl, hr]

example (f : BinaryTree Unit → ℝ) : uniformExpectation 1 f = f .nil := by
  simp [uniformExpectation]

example (f : BinaryTree Unit → ℝ) : yuleExpectation 2 f = f (.node () .nil .nil) := by
  have two (h : SplitHistory 2) : yuleTree 2 h = .node 1 .nil .nil := by
    rw [yuleTree_eq]
    exact splitLeaf_nil 1 _
  simp [yuleExpectation, treeExpectation, two, BinaryTree.map]

example : totalCount (.node () (.node () .nil .nil) (.node () .nil .nil)) = 6 := by
  have leaf : rootCount .nil = 0 := by
    rw [rootCount, drawing]
    exact Nat.card_of_isEmpty
  have node (l r : BinaryTree Unit) :
      rootCount (.node () l r) = (rootCount l + 1) * (rootCount r + 1) := by
    simp only [rootCount, drawing]
    rw [Nat.card_congr (SubtreeRootConfig.orderIsoNode _ _).toEquiv, RootConfig.card_node]
  simp [totalCount, node, leaf]

end WantedExt.Biology.Phylogenetics.AncestralConfiguration
