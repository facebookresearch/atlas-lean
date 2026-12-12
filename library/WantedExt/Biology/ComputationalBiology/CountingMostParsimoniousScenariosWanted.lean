/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SteinerProblemInPhylogenyDefs
public import Domains.Biology.Ecology.AspirationDynamics
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.Hamming
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Counting most parsimonious scenarios

For a multiset of equal-length binary strings, an optimal median minimizes the sum of its Hamming
distances to the strings.  The factorially weighted partition function sums, over optimal medians,
the product of the factorials of these distances.  It counts a choice of an optimal center state
and an ordering of the substitutions on every edge of the corresponding star tree.

The analogous construction below for a rooted binary tree sums over all most parsimonious vertex
labelings.  The finite encoding numbers vertices topologically: the entry at position `k` of
`parents` is the parent of vertex `k + 1`.  This makes every well-formed encoded tree rooted at
vertex zero.

For general positive rational weights, this file also states the threshold-counting and decision
results, and the obstruction to an FPRAS or to an efficiently samplable rapidly mixing chain with
the weighted-median stationary distribution.

## References

* I. Miklós and H. Smith, "The computational complexity of calculating partition functions of
  optimal medians with Hamming distance", arXiv:1506.06107v2, with the numbering of that version,
  <https://arxiv.org/abs/1506.06107>. Published in *Advances in Applied Mathematics* 102 (2019),
  18–82, <https://doi.org/10.1016/j.aam.2018.09.002>.
-/

@[expose] public section

open Cslib.Complexity Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.SteinerProblemInPhylogeny (toVertex)
open Domains.Biology.Ecology.AspirationDynamics (switchAt)

namespace WantedExt.Biology.ComputationalBiology.CountingMostParsimoniousScenarios

/-! ## Optimal medians on star trees -/

/-- An encoded star-tree instance: a unary width followed by the multiset of leaf strings.
`toVertex` reads a leaf string at that width; well-formed instances never use its default. -/
abbrev StarInstance := List Bool × List (List Bool)

/-- Star instances have positive width, at least one leaf, and equal-length leaf strings. -/
def StarInstance.WellFormed (i : StarInstance) : Prop :=
  0 < i.1.length ∧ i.2 ≠ [] ∧ ∀ s ∈ i.2, s.length = i.1.length

/-- Sum of Hamming distances from `μ` to the leaf strings. -/
def medianCost (i : StarInstance) (μ : Fin i.1.length → Bool) : ℕ :=
  (i.2.map fun s => hammingDist (toVertex i.1.length s) μ).sum

/-- An optimal median minimizes the total Hamming distance. -/
def IsOptimalMedian (i : StarInstance) (μ : Fin i.1.length → Bool) : Prop :=
  ∀ η : Fin i.1.length → Bool, medianCost i μ ≤ medianCost i η

open Classical in
/-- The finite set of optimal medians. -/
noncomputable def optimalMedians (i : StarInstance) : Finset (Fin i.1.length → Bool) :=
  Finset.univ.filter (IsOptimalMedian i)

/-- An encoding, not necessarily reduced, of a nonnegative rational: numerator and predecessor of
its positive denominator. -/
abbrev WeightCode := ℕ × ℕ

/-- The nonnegative rational represented by a weight code. -/
def weightValue (w : WeightCode) : ℚ :=
  (w.1 : ℚ) / (w.2 + 1 : ℕ)

/-- An encoding, not necessarily reduced, of a rational threshold: a sign bit and a nonnegative
magnitude. -/
abbrev RationalCode := Bool × WeightCode

/-- The rational represented by a threshold code; `true` denotes a negated magnitude. -/
def rationalValue (q : RationalCode) : ℚ :=
  if q.1 then -weightValue q.2 else weightValue q.2

/-- Product of edge weights at a median. -/
def medianProduct (f : ℕ → WeightCode) (i : StarInstance)
    (μ : Fin i.1.length → Bool) : ℚ :=
  (i.2.map fun s => weightValue (f (hammingDist (toVertex i.1.length s) μ))).prod

open Classical in
/-- The weighted optimal-median partition function. -/
noncomputable def weightedPartition (f : ℕ → WeightCode) (i : StarInstance) : ℚ :=
  ∑ μ ∈ optimalMedians i, medianProduct f i μ

open Classical in
/-- The number of most parsimonious substitution scenarios on the star tree: for each optimal
median and each edge, every ordering of the differing coordinates is a scenario. -/
noncomputable def starScenarioCount (i : StarInstance) : ℕ :=
  ∑ μ ∈ optimalMedians i,
    (i.2.map fun s => (hammingDist (toVertex i.1.length s) μ).factorial).prod

open Classical in
/-- The star-tree scenario-counting function on the canonical bitstring encoding. -/
noncomputable def starScenarioCountFun (x : List Bool) : ℕ :=
  match bitDecode (α := StarInstance) x with
  | some i => if i.WellFormed then starScenarioCount i else 0
  | none => 0

open Classical in
/-- The weighted star partition function on the canonical bitstring encoding. -/
noncomputable def weightedPartitionFun (f : ℕ → WeightCode) (x : List Bool) : ℚ :=
  match bitDecode (α := StarInstance) x with
  | some i => if i.WellFormed then weightedPartition f i else 0
  | none => 0

/-! ## Most parsimonious labelings of binary trees -/

/-- An encoded rooted binary-tree instance: unary string width, the parent of every non-root
vertex in topological order, and the leaf strings in increasing leaf-vertex order. -/
abbrev BinaryTreeInstance := List Bool × List ℕ × List (List Bool)

/-- Number of vertices represented by a parent list. -/
def vertexCount (parents : List ℕ) : ℕ := parents.length + 1

/-- Number of children of a vertex in an encoded rooted tree. -/
def childCount (parents : List ℕ) (v : ℕ) : ℕ :=
  ((Finset.range parents.length).filter fun k => parents.getD k 0 = v).card

/-- Leaf vertices, in increasing order. -/
def leafVertices (parents : List ℕ) : List ℕ :=
  (List.range (vertexCount parents)).filter fun v => childCount parents v = 0

/-- The leaf string assigned to a leaf vertex. -/
def leafString (i : BinaryTreeInstance) (v : ℕ) : List Bool :=
  i.2.2.getD ((leafVertices i.2.1).idxOf v) []

/-- A well-formed encoded rooted binary tree has positive string width, at least two leaves,
every parent precedes its child, every vertex has zero or two children, and precisely one string of
that width labels each leaf. -/
noncomputable def BinaryTreeInstance.WellFormed (i : BinaryTreeInstance) : Prop :=
  0 < i.1.length ∧
    2 ≤ i.2.2.length ∧
    (∀ s ∈ i.2.2, s.length = i.1.length) ∧
    (∀ k < i.2.1.length, i.2.1.getD k 0 < k + 1) ∧
    (∀ v < vertexCount i.2.1,
      childCount i.2.1 v = 0 ∨ childCount i.2.1 v = 2) ∧
    i.2.2.length = (leafVertices i.2.1).length

/-- The parent vertex of the child represented at position `k`.  Reduction modulo the positive
vertex count only supplies a total value for malformed data. -/
def parentVertex (parents : List ℕ) (k : Fin parents.length) : Fin (vertexCount parents) :=
  ⟨parents.getD k 0 % vertexCount parents, Nat.mod_lt _ (by simp [vertexCount])⟩

/-- The child vertex represented at position `k`. -/
def childVertex (parents : List ℕ) (k : Fin parents.length) : Fin (vertexCount parents) :=
  ⟨k + 1, Nat.succ_lt_succ k.isLt⟩

/-- A vertex labeling extends the encoded leaf labeling. -/
noncomputable def ExtendsLeafLabels (i : BinaryTreeInstance)
    (φ : Fin (vertexCount i.2.1) → Fin i.1.length → Bool) : Prop :=
  ∀ v : Fin (vertexCount i.2.1), childCount i.2.1 v = 0 →
    φ v = toVertex i.1.length (leafString i v)

/-- Sum of Hamming distances on the edges of a parent-list tree. -/
def labelingParsimonyCost (parents : List ℕ) {n : ℕ}
    (φ : Fin (vertexCount parents) → Fin n → Bool) : ℕ :=
  ∑ k : Fin parents.length,
    hammingDist (φ (parentVertex parents k)) (φ (childVertex parents k))

/-- Sum of Hamming distances on the edges of the encoded tree. -/
def treeParsimonyCost (i : BinaryTreeInstance)
    (φ : Fin (vertexCount i.2.1) → Fin i.1.length → Bool) : ℕ :=
  labelingParsimonyCost i.2.1 φ

/-- A most parsimonious labeling extends the leaves and minimizes the edge-distance sum among all
extensions. -/
noncomputable def IsMostParsimoniousLabeling (i : BinaryTreeInstance)
    (φ : Fin (vertexCount i.2.1) → Fin i.1.length → Bool) : Prop :=
  ExtendsLeafLabels i φ ∧
    ∀ ψ, ExtendsLeafLabels i ψ → treeParsimonyCost i φ ≤ treeParsimonyCost i ψ

open Classical in
/-- The finite set of most parsimonious vertex labelings. -/
noncomputable def mostParsimoniousLabelings (i : BinaryTreeInstance) :
    Finset (Fin (vertexCount i.2.1) → Fin i.1.length → Bool) :=
  Finset.univ.filter (IsMostParsimoniousLabeling i)

/-- The number of most parsimonious substitution scenarios on an encoded rooted binary tree. -/
noncomputable def binaryTreeScenarioCount (i : BinaryTreeInstance) : ℕ :=
  ∑ φ ∈ mostParsimoniousLabelings i,
    ∏ k : Fin i.2.1.length,
      (hammingDist (φ (parentVertex i.2.1 k)) (φ (childVertex i.2.1 k))).factorial

open Classical in
/-- Binary-tree scenario counting on the canonical bitstring encoding. -/
noncomputable def binaryTreeScenarioCountFun (x : List Bool) : ℕ :=
  match bitDecode (α := BinaryTreeInstance) x with
  | some i => if i.WellFormed then binaryTreeScenarioCount i else 0
  | none => 0

/-! ## Single cut-or-join scenarios -/

/-- A potential adjacency is represented by its two distinct marker extremities. -/
abbrev Adjacency := ℕ × ℕ

/-- A genome selects a matching from the potential adjacencies: selected adjacencies have pairwise
disjoint marker extremities. -/
def IsValidGenome (coordinates : List Adjacency) (g : Fin coordinates.length → Bool) : Prop :=
  ∀ a b : Fin coordinates.length, g a = true → g b = true → a ≠ b →
    let x := coordinates.get a
    let y := coordinates.get b
    x.1 ≠ y.1 ∧ x.1 ≠ y.2 ∧ x.2 ≠ y.1 ∧ x.2 ≠ y.2

/-- The coordinates on which two genomes differ. -/
noncomputable def differingCoordinates {n : ℕ} (a b : Fin n → Bool) : List (Fin n) :=
  ((Finset.univ.filter fun j => a j ≠ b j).toList)

/-- Every intermediate genome in an SCJ ordering is valid; each step toggles one adjacency
coordinate (`switchAt`). -/
def IsValidSCJOrder (coordinates : List Adjacency) :
    (Fin coordinates.length → Bool) → List (Fin coordinates.length) → Prop
  | g, [] => IsValidGenome coordinates g
  | g, j :: order =>
      IsValidGenome coordinates g ∧ IsValidSCJOrder coordinates (switchAt g j) order

open Classical in
/-- Number of valid SCJ orderings between two genomes. -/
noncomputable def scjScenarioCount (coordinates : List Adjacency)
    (a b : Fin coordinates.length → Bool) : ℕ :=
  (((differingCoordinates a b).permutations.toFinset.filter
    (IsValidSCJOrder coordinates a))).card

/-- An encoded star-tree SCJ instance: unary marker-extremity count, potential adjacencies, and
leaf genomes. -/
abbrev SCJStarInstance := List Bool × List Adjacency × List (List Bool)

/-- A well-formed SCJ star instance has a positive marker-extremity count, at least one
potential adjacency and leaf, distinct normalized potential adjacencies whose extremities are below
that count, and valid leaf genomes with one bit per potential adjacency. -/
def SCJStarInstance.WellFormed (i : SCJStarInstance) : Prop :=
  0 < i.1.length ∧ 0 < i.2.1.length ∧ i.2.2 ≠ [] ∧
    i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < e.2 ∧ e.2 < i.1.length) ∧
    (∀ s ∈ i.2.2, s.length = i.2.1.length ∧
      IsValidGenome i.2.1 (toVertex i.2.1.length s))

/-- Total SCJ parsimony cost on a star. -/
def scjMedianCost (i : SCJStarInstance) (μ : Fin i.2.1.length → Bool) : ℕ :=
  (i.2.2.map fun s => hammingDist (toVertex i.2.1.length s) μ).sum

/-- An optimal SCJ median is a valid genome minimizing the Hamming-distance sum among valid
genomes. -/
def IsOptimalSCJMedian (i : SCJStarInstance) (μ : Fin i.2.1.length → Bool) : Prop :=
  IsValidGenome i.2.1 μ ∧
    ∀ η, IsValidGenome i.2.1 η → scjMedianCost i μ ≤ scjMedianCost i η

open Classical in
/-- The exact number of most parsimonious valid SCJ scenarios on a star tree. -/
noncomputable def scjStarScenarioCount (i : SCJStarInstance) : ℕ :=
  ∑ μ ∈ (Finset.univ.filter (IsOptimalSCJMedian i)),
    (i.2.2.map fun s =>
      scjScenarioCount i.2.1 μ (toVertex i.2.1.length s)).prod

open Classical in
/-- Star-tree SCJ scenario counting on the canonical bitstring encoding. -/
noncomputable def scjStarScenarioCountFun (x : List Bool) : ℕ :=
  match bitDecode (α := SCJStarInstance) x with
  | some i => if i.WellFormed then scjStarScenarioCount i else 0
  | none => 0

/-- An encoded binary-tree SCJ instance: unary marker-extremity count, potential adjacencies,
parent list, and leaf genomes. -/
abbrev SCJBinaryTreeInstance := List Bool × List Adjacency × List ℕ × List (List Bool)

/-- The ordinary binary-tree data underlying an SCJ instance. -/
def SCJBinaryTreeInstance.toBinaryTreeInstance (i : SCJBinaryTreeInstance) : BinaryTreeInstance :=
  (List.replicate i.2.1.length false, i.2.2.1, i.2.2.2)

/-- A well-formed binary-tree SCJ instance has a positive marker-extremity count and at least
one potential adjacency; the potential adjacencies `(a, b)` are distinct and satisfy
`a < b <` the extremity count. The parent list and leaf strings form a well-formed binary-tree
instance whose width is the number of potential adjacencies, and every leaf genome is valid. -/
noncomputable def SCJBinaryTreeInstance.WellFormed (i : SCJBinaryTreeInstance) : Prop :=
  0 < i.1.length ∧ 0 < i.2.1.length ∧ i.2.1.Nodup ∧
    (∀ e ∈ i.2.1, e.1 < e.2 ∧ e.2 < i.1.length) ∧
    i.toBinaryTreeInstance.WellFormed ∧
    ∀ s ∈ i.2.2.2,
      IsValidGenome i.2.1 (toVertex i.2.1.length s)

/-- A binary-tree labeling consists entirely of valid genomes and extends the leaf genomes. -/
noncomputable def ExtendsSCJLeafLabels (i : SCJBinaryTreeInstance)
    (φ : Fin (vertexCount i.2.2.1) → Fin i.2.1.length → Bool) : Prop :=
  (∀ v, IsValidGenome i.2.1 (φ v)) ∧
    ∀ v : Fin (vertexCount i.2.2.1), childCount i.2.2.1 v = 0 →
      φ v = toVertex i.2.1.length
        (i.2.2.2.getD ((leafVertices i.2.2.1).idxOf (v : ℕ)) [])

/-- An SCJ vertex labeling is most parsimonious among the valid extensions. -/
noncomputable def IsMostParsimoniousSCJLabeling (i : SCJBinaryTreeInstance)
    (φ : Fin (vertexCount i.2.2.1) → Fin i.2.1.length → Bool) : Prop :=
  ExtendsSCJLeafLabels i φ ∧
    ∀ ψ, ExtendsSCJLeafLabels i ψ →
      labelingParsimonyCost i.2.2.1 φ ≤ labelingParsimonyCost i.2.2.1 ψ

open Classical in
/-- The exact number of most parsimonious valid SCJ scenarios on an encoded binary tree. -/
noncomputable def scjBinaryTreeScenarioCount (i : SCJBinaryTreeInstance) : ℕ :=
  ∑ φ ∈ (Finset.univ.filter (IsMostParsimoniousSCJLabeling i)),
    ∏ k : Fin i.2.2.1.length,
      scjScenarioCount i.2.1 (φ (parentVertex i.2.2.1 k)) (φ (childVertex i.2.2.1 k))

open Classical in
/-- Binary-tree SCJ scenario counting on the canonical bitstring encoding. -/
noncomputable def scjBinaryTreeScenarioCountFun (x : List Bool) : ℕ :=
  match bitDecode (α := SCJBinaryTreeInstance) x with
  | some i => if i.WellFormed then scjBinaryTreeScenarioCount i else 0
  | none => 0

/-! ## General weights -/

/-- The positive rational sequence encoded by `f` is the restriction to nonnegative integers of
a positive real function whose logarithm is strictly convex.  This is the source's "strictly
concave up" hypothesis. -/
def StrictlyLogConvex (f : ℕ → WeightCode) : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ x ∈ Set.Ici (0 : ℝ), 0 < F x) ∧
      StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (F x)) ∧
      ∀ n : ℕ, F n = (weightValue (f n) : ℝ)

/-- The positive rational sequence encoded by `f` is the restriction to nonnegative integers of
a positive real function whose logarithm is strictly concave.  This is the source's "strictly
concave down" hypothesis. -/
def StrictlyLogConcave (f : ℕ → WeightCode) : Prop :=
  ∃ F : ℝ → ℝ,
    (∀ x ∈ Set.Ici (0 : ℝ), 0 < F x) ∧
      StrictConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x => Real.log (F x)) ∧
      ∀ n : ℕ, F n = (weightValue (f n) : ℝ)

/-- The numerator of the clause-gadget ratio, namely
`f(n - 2) · f(n + 1)³ · f(n + 2)³ · f(n + 5)` after decoding the weights. -/
def ratioNumerator (f : ℕ → WeightCode) (n : ℕ) : ℚ :=
  weightValue (f (n - 2)) * weightValue (f (n + 1)) ^ 3 *
    weightValue (f (n + 2)) ^ 3 * weightValue (f (n + 5))

/-- The denominator of the clause-gadget ratio, namely
`f(n - 1) · f(n)³ · f(n + 3)³ · f(n + 4)` after decoding the weights. -/
def ratioDenominator (f : ℕ → WeightCode) (n : ℕ) : ℚ :=
  weightValue (f (n - 1)) * weightValue (f n) ^ 3 *
    weightValue (f (n + 3)) ^ 3 * weightValue (f (n + 4))

/-- There is an `N` such that, for all `n ≥ max(N, 2)`, the denominator is less than the
numerator; the ratio exceeds one when the weights are positive. -/
def RatioEventuallyGreater (f : ℕ → WeightCode) : Prop :=
  ∃ N, ∀ n, N ≤ n → 2 ≤ n → ratioDenominator f n < ratioNumerator f n

/-- There is an `N` such that, for all `n ≥ max(N, 2)`, the numerator is less than the
denominator; the ratio is below one when the weights are positive. -/
def RatioEventuallyLess (f : ℕ → WeightCode) : Prop :=
  ∃ N, ∀ n, N ≤ n → 2 ≤ n → ratioNumerator f n < ratioDenominator f n

/-- There is an `N` such that, for all `n ≥ max(N, 2)`, the numerator and denominator differ;
the ratio differs from one when the weights are positive. -/
def RatioEventuallyNeOne (f : ℕ → WeightCode) : Prop :=
  ∃ N, ∀ n, N ≤ n → 2 ≤ n → ratioNumerator f n ≠ ratioDenominator f n

/-- Either there are a rational `0 < ε < 1` and an `N` such that, for all `n ≥ max(N, 2)`,
the numerator is less than `(1 - ε)` times the denominator, or there are a rational `ε > 0` and an
`N` such that, for all `n ≥ max(N, 2)`, the numerator is greater than `(1 + ε)` times the
denominator. -/
def RatioEventuallySeparated (f : ℕ → WeightCode) : Prop :=
  (∃ ε : ℚ, 0 < ε ∧ ε < 1 ∧ ∃ N, ∀ n, N ≤ n → 2 ≤ n →
    ratioNumerator f n < (1 - ε) * ratioDenominator f n) ∨
  (∃ ε : ℚ, 0 < ε ∧ ∃ N, ∀ n, N ≤ n → 2 ≤ n →
    (1 + ε) * ratioDenominator f n < ratioNumerator f n)

/-- A threshold instance consists of a star instance and a rational threshold. -/
abbrev ThresholdInstance := StarInstance × RationalCode

open Classical in
/-- Number of optimal medians whose weight product is at most the threshold. -/
noncomputable def atMostThresholdCount (f : ℕ → WeightCode) (x : List Bool) : ℕ :=
  match bitDecode (α := ThresholdInstance) x with
  | some (i, D) =>
      if i.WellFormed then
        Set.ncard {μ : Fin i.1.length → Bool |
          IsOptimalMedian i μ ∧ medianProduct f i μ ≤ rationalValue D}
      else 0
  | none => 0

open Classical in
/-- Whether some optimal median has weight product at most the threshold. -/
noncomputable def atMostThresholdDec (f : ℕ → WeightCode) : DecisionProblem :=
  fun x =>
    match bitDecode (α := ThresholdInstance) x with
    | some (i, D) => decide (i.WellFormed ∧
        ∃ μ : Fin i.1.length → Bool,
          IsOptimalMedian i μ ∧ medianProduct f i μ ≤ rationalValue D)
    | none => false

open Classical in
/-- Number of optimal medians whose weight product is at least the threshold. -/
noncomputable def atLeastThresholdCount (f : ℕ → WeightCode) (x : List Bool) : ℕ :=
  match bitDecode (α := ThresholdInstance) x with
  | some (i, D) =>
      if i.WellFormed then
        Set.ncard {μ : Fin i.1.length → Bool |
          IsOptimalMedian i μ ∧ rationalValue D ≤ medianProduct f i μ}
      else 0
  | none => 0

open Classical in
/-- Whether some optimal median has weight product at least the threshold.  This is the maximum
threshold problem; the minimum version printed in Corollary 6.15 of the source has the opposite
certificate behavior. -/
noncomputable def atLeastThresholdDec (f : ℕ → WeightCode) : DecisionProblem :=
  fun x =>
    match bitDecode (α := ThresholdInstance) x with
    | some (i, D) => decide (i.WellFormed ∧
        ∃ μ : Fin i.1.length → Bool,
          IsOptimalMedian i μ ∧ rationalValue D ≤ medianProduct f i μ)
    | none => false

/-- An FPRAS predicate for a rational-valued function. For every input `x` and unary precision
`k ≥ 1`, one polynomial-time estimator, given a uniformly random string of length
`p.eval (x.length + k)`, returns an estimate within `F x / k` of `F x` with probability at least
`2 / 3`. Rational estimates use `WeightCode`. This is equivalent by standard amplification to
Definition 5.2 of arXiv:1506.06107v2 with `δ = 1 / 3` fixed. -/
def HasFPRAS (F : List Bool → ℚ) : Prop :=
  ∃ p : Polynomial ℕ, ∃ estimate : List Bool × List Bool × List Bool → WeightCode,
    IsPolyTime estimate ∧
      ∀ (x : List Bool) (prec : List Bool), 1 ≤ prec.length →
        3 * Set.ncard {r : Fin (p.eval (x.length + prec.length)) → Bool |
          |weightValue (estimate (x, List.ofFn r, prec)) - F x| ≤
            F x / (prec.length : ℚ)} ≥
              2 * 2 ^ (p.eval (x.length + prec.length))

open Classical in
/-- An **approximate weighted-median sampler**. A single polynomial-time randomized algorithm
outputs an optimal median, and its law is within total variation `1/4` of the distribution on
optimal medians proportional to their weight products. An efficiently simulable rapidly mixing
Markov chain with that stationary distribution provides such a sampler by running for a
polynomial number of steps. -/
def HasApproximateWeightedMedianSampler (f : ℕ → WeightCode) : Prop :=
  ∃ p : Polynomial ℕ, ∃ sample : List Bool × List Bool → List Bool,
    IsPolyTime sample ∧
      ∀ (x : List Bool) (i : StarInstance), bitDecode x = some i → i.WellFormed →
        0 < weightedPartition f i ∧
        (∀ r : Fin (p.eval x.length) → Bool,
          IsOptimalMedian i (toVertex i.1.length (sample (x, List.ofFn r)))) ∧
        (∑ μ : Fin i.1.length → Bool,
          |((Set.ncard {r : Fin (p.eval x.length) → Bool |
                toVertex i.1.length (sample (x, List.ofFn r)) = μ} : ℚ) /
              (2 ^ (p.eval x.length) : ℚ)) -
            if IsOptimalMedian i μ then
              medianProduct f i μ / weightedPartition f i
            else 0|) ≤ 1 / 2

/-! ## Complexity theorems -/

/-- **Counting most parsimonious scenarios on star trees is `#P`-complete.** This is the
factorially weighted optimal-median partition function, equivalently the exact substitution
scenario count.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Lemma 2.13 and Theorem 4.4. -/
public theorem_wanted star_scenario_count_sharpP_complete :
    SharpPComplete starScenarioCountFun

/-- **Counting most parsimonious scenarios on arbitrary rooted binary trees is `#P`-complete.**

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Definition 8.2 and Theorem 9.1. -/
public theorem_wanted binary_tree_scenario_count_sharpP_complete :
    SharpPComplete binaryTreeScenarioCountFun

/-- **Counting valid most parsimonious SCJ scenarios is `#P`-complete**, already on star trees and
also on arbitrary rooted binary trees. Instances without conflicting adjacencies specialize to
the substitution counts above, giving hardness. The source defines exact SCJ scenarios but does
not prove their membership in `#P`.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Definitions 2.11–2.12, Lemma 2.13, Theorem 4.4 and Theorem 9.1. -/
public theorem_wanted scj_scenario_counts_sharpP_complete :
    SharpPComplete scjStarScenarioCountFun ∧ SharpPComplete scjBinaryTreeScenarioCountFun

/-- **Positive rational weights computable in polynomial time on unary distances and admitting a
positive extension to the nonnegative reals with strictly convex logarithm.** If the ratio is
eventually strictly on either side of one, counting optimal medians of product at most a threshold
is `#P`-complete, and deciding whether such a median exists is NP-complete. Polynomial-time
computability is measured in the distance argument written in unary, as it is inside the
binary-string instance; in particular this includes `f(n) = n!`. Weights and thresholds are
rational here so that they have exact finite encodings, whereas the source states nonnegative real
weights and real thresholds.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Theorems 6.5 and 6.12 and Corollaries 6.11 and 6.13. -/
public theorem_wanted log_convex_threshold_complexity (f : ℕ → WeightCode)
    (hpoly : IsPolyTime (fun s : List Bool => f s.length))
    (hconvex : StrictlyLogConvex f)
    (hratio : RatioEventuallyGreater f ∨ RatioEventuallyLess f) :
    SharpPComplete (atMostThresholdCount f) ∧ NPComplete (atMostThresholdDec f)

/-- **Positive rational weights computable in polynomial time on unary distances and admitting a
positive extension to the nonnegative reals with strictly concave logarithm.** If the ratio is
eventually different from one, counting optimal medians of product at least a threshold is
`#P`-complete. The NP-complete decision problem asks whether some optimal median has product at
least the threshold, equivalently whether the maximum product is at least it. Corollary 6.15
prints a minimum here. For ratios eventually on one fixed side of one, the maximum form follows
from Corollaries 6.11 and 6.13 applied to `1 / f`, just as Corollary 6.14 applies the two preceding
theorems to `1 / f`; ratios that are eventually different from one but keep changing side need a
separate argument. Polynomial time is measured in the unary distance argument. Weights and
thresholds are rational here for exact finite encoding, whereas the source allows nonnegative real
weights and real thresholds.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Corollaries 6.11 and 6.13–6.15. -/
public theorem_wanted log_concave_threshold_complexity (f : ℕ → WeightCode)
    (hpoly : IsPolyTime (fun s : List Bool => f s.length))
    (hconcave : StrictlyLogConcave f) (hratio : RatioEventuallyNeOne f) :
    SharpPComplete (atLeastThresholdCount f) ∧ NPComplete (atLeastThresholdDec f)

/-- **No FPRAS unless RP equals NP.** For positive rational strictly log-concave weights computable
in polynomial time on unary distances whose ratio eventually stays uniformly on one fixed side of
one, an FPRAS for the weighted optimal-median partition function implies `RP = NP`. Polynomial
time is measured in the unary distance argument, and rational weights are used here for exact
finite encoding.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Theorems 7.6–7.7. -/
public theorem_wanted fpras_implies_rp_eq_np (f : ℕ → WeightCode)
    (hpoly : IsPolyTime (fun s : List Bool => f s.length))
    (hconcave : StrictlyLogConcave f)
    (hgap : RatioEventuallySeparated f) :
    HasFPRAS (weightedPartitionFun f) → RP = NP

/-- **For strictly log-concave weights computable in polynomial time on unary distances, with ratio
eventually separated from one on a fixed side, an approximate weighted-median sampler would imply
`RP = NP`.** The hypothesis is a polynomial-time sampler within total variation `1/4` of the
weighted optimal-median distribution. This is the algorithmic consequence needed from the source's
efficiently simulable rapidly mixing Markov chain, and any such chain provides this sampler after
polynomially many steps. Polynomial time is measured in the unary distance argument, and rational
weights are used here for exact finite encoding.

Source: arXiv:1506.06107v2, with the numbering of that version; published as Miklós and Smith
(2019): Theorems 7.4–7.5. -/
public theorem_wanted approximate_weighted_median_sampler_implies_rp_eq_np
    (f : ℕ → WeightCode) (hpoly : IsPolyTime (fun s : List Bool => f s.length))
    (hconcave : StrictlyLogConcave f) (hgap : RatioEventuallySeparated f) :
    HasApproximateWeightedMedianSampler f → RP = NP

end WantedExt.Biology.ComputationalBiology.CountingMostParsimoniousScenarios
