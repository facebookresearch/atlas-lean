/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.IndependentContrasts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import MathlibExt.Probability.FiniteProbability
public import WantedExt.Biology.SpeciationCountsWanted

/-!
# Estimating the evolutionary rate on a conditioned Yule tree

The topology is given by `SpeciationCountsWanted.yuleTree`. The holding times date its
splits and determine both the branch lengths for `IndependentContrasts.centeredLeafLaw`
and the backward times for random pairs of tips. The observation is made **after** the
holding interval with `n` lineages, not at the split that produces the `n`th lineage.

## References

* [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
  (arXiv:1408.5007v1, §§2–4)][bartoszekSagitov2014rate].
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open Cslib.Bioinformatics.Phylogenetics (BranchLengthTree)
open Domains.Biology.Phylogenetics.IndependentContrasts (centeredLeafLaw)
open MathlibExt.Probability.FiniteProbability (sampleVarUnbiased)
open WantedExt.Biology.SpeciationCountsWanted (SplitHistory splitLeaf yuleTree lineage commonEvents
  splitLeaf_nil splitLeaf_node yuleTree_eq lineage_nil lineage_node)

namespace WantedExt.Biology.Phylogenetics.YuleBrownianMotion

/-- For birth rate $λ > 0$ and $n ≥ 1$, the conditioned Yule tree has a uniform split
history (at each split, a uniformly chosen current lineage divides) and independent holding
intervals, independent also of the history. Coordinate $k-1$ is the duration $T_k$ with $k$
lineages, exponential of rate $kλ$, for $1 ≤ k ≤ n$. This is the observation convention with
an improper uniform prior on the time of origin.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, p. 3; §3, pp. 7–8, Fig. 3 and the paragraph below it)][bartoszekSagitov2014rate]. -/
def treeLaw (rate : ℝ) (n : ℕ) : Measure (SplitHistory n × (Fin n → ℝ)) :=
  (uniformOn (Set.univ : Set (SplitHistory n))).prod
    (Measure.pi fun i : Fin n => expMeasure (((i.val : ℝ) + 1) * rate))

/-- Time from the origin to split $k$: the sum of the first $k$ intervals, capped at the
observation time (the sum of all $n$ intervals) for $k ≥ n$.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(Fig. 3 and §4, before (8))][bartoszekSagitov2014rate]. -/
def timeAtRank {n : ℕ} (t : Fin n → ℝ) (k : ℕ) : ℝ :=
  Fin.partialSum t ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩

/-- Date a ranked binary tree. Return the time of its root measured from the origin and the
same tree with each branch labelled by the child's time minus the parent's. A leaf is at the
observation time; an internal node labelled $k$ is at the end of interval $k$. For the full
Yule tree the first component is the length of the stem above the first split.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§3, Fig. 3; §4, (8))][bartoszekSagitov2014rate]. -/
def datedTree {n : ℕ} (t : Fin n → ℝ) : BinaryTree ℕ → ℝ × BranchLengthTree Unit
  | .nil => (timeAtRank t n, .leaf ())
  | .node k l r =>
    let u := timeAtRank t k
    let a := datedTree t l
    let b := datedTree t r
    (u, .node (a.1 - u) a.2 (b.1 - u) b.2)

/-- Law of the sample variance $S_n^2$ for $n ≥ 2$ and birth rate $λ > 0$. Given the tree,
the trait starts at $X_0$ and gains an independent centered Gaussian increment of variance
$σ^2$ times length on each branch, including the stem shared by all tips. For the resulting
tip values $X_i$, `sampleVarUnbiased` takes the sum of $(X_i - \bar X_n)^2$ divided by $n-1$,
where $\bar X_n$ is their arithmetic mean. The law averages over the tree as well as the trait.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§1, p. 1; §2, p. 3; §3, (4)–(6) and Fig. 3)][bartoszekSagitov2014rate]. -/
def sampleVarianceLaw (rate : ℝ) (σ2 : ℝ≥0) (x₀ : ℝ) (n : ℕ) : Measure ℝ :=
  (treeLaw rate n).bind fun p =>
    let tree := datedTree p.2 (yuleTree n p.1)
    ((gaussianReal x₀ (σ2 * tree.1.toNNReal)).prod (centeredLeafLaw σ2 tree.2)).map
      fun z => sampleVarUnbiased (fun i => z.1 + z.2 i)

/-- The factor $(n+1)H_n/(n-1) - 2n/(n-1)$ multiplying the evolutionary rate in the mean
sample variance for $n ≥ 2$, with $H_n = \sum_{k=1}^n 1/k$. Division by zero gives zero.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, display before (1); §5, (9))][bartoszekSagitov2014rate]. -/
def harmonicFactor (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) / (n - 1 : ℝ) * (harmonic n : ℝ) - 2 * n / (n - 1 : ℝ)

/-- The evolutionary-rate estimate $R_n^2$ from a sample variance `s` on $n ≥ 2$ tips:
multiply `s` by the reciprocal of the harmonic factor. The inverse of zero is zero.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, (1))][bartoszekSagitov2014rate]. -/
def rateEstimate (n : ℕ) (s : ℝ) : ℝ := (harmonicFactor n)⁻¹ * s

/-- On a conditioned Yule tree with $n ≥ 2$ tips and birth rate $λ > 0$, let the ancestral
trait be $X_0$ and the Brownian variance per unit time be $σ^2 ≥ 0$. With $ρ^2 = σ^2 / λ$,
the sample variance is integrable with mean $((n+1)H_n/(n-1) - 2n/(n-1))ρ^2$, and the
rescaled sample variance $R_n^2$ is unbiased for $ρ^2$. The zero-variance case uses point
masses for the Gaussian laws; the source does not treat this case separately.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, p. 3, (1) and the surrounding displays and text)][bartoszekSagitov2014rate]. -/
public theorem_wanted rateEstimate_unbiased (rate : ℝ) (σ2 : ℝ≥0) (x₀ : ℝ) (n : ℕ)
    (hrate : 0 < rate) (hn : 2 ≤ n) :
    let μ := sampleVarianceLaw rate σ2 x₀ n
    let ρ2 := (σ2 : ℝ) / rate
    Integrable id μ ∧ (∫ s, s ∂μ) = harmonicFactor n * ρ2 ∧
      (∫ s, rateEstimate n s ∂μ) = ρ2

/-- For fixed birth rate $λ > 0$, Brownian variance rate $σ^2 > 0$ and ancestral trait $X_0$,
let $ρ^2 = σ^2 / λ$. Under the conditioned Yule–Brownian model the variance of $S_n^2/ρ^2$
differs from $1 + π^2/6$ by $O(n^{-1} \log^2 n)$ as $n$ tends to infinity.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, Theorem 2.1)][bartoszekSagitov2014rate]. -/
public theorem_wanted variance_sampleVariance_asymptotic (rate : ℝ) (σ2 : ℝ≥0) (x₀ : ℝ)
    (hrate : 0 < rate) (hσ : 0 < σ2) :
    let ρ2 := (σ2 : ℝ) / rate
    (fun n : ℕ => variance (fun s => s / ρ2) (sampleVarianceLaw rate σ2 x₀ n) -
      (1 + Real.pi ^ 2 / 6)) =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹ * Real.log n ^ 2)

/-- The large-sample plug-in standard error for $R_n^2$, evaluated at sample variance `s`, is
$\sqrt{1 + π^2/6}\, R_n^2 / (\log n + γ - 2)$ with $γ$ Euler's constant.
The numerical prescription $1.626 R_n^2 / (\log n - 1.423)$ uses coefficients rounded to
three decimal places; the definition uses the unrounded coefficients.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, (2))][bartoszekSagitov2014rate]. -/
def estimatedSE (n : ℕ) (s : ℝ) : ℝ :=
  Real.sqrt (1 + Real.pi ^ 2 / 6) * rateEstimate n s /
    (Real.log n + Real.eulerMascheroniConstant - 2)

/-- For fixed birth rate $λ > 0$, Brownian variance rate $σ^2 > 0$ and ancestral trait $X_0$,
put $ρ^2 = σ^2 / λ$. In the conditioned Yule–Brownian model, the variance of $R_n^2/ρ^2$ is
$(1 + π^2/6)/(\log n + γ - 2)^2 + O(n^{-1})$ with $γ$ Euler's constant. The estimator
$R_n^2$ converges in probability to $ρ^2$. The standard-error approximation is expressed as
convergence in probability of the unrounded plug-in estimate divided by the standard deviation
of $R_n^2$ to one. This is the interpretation here of the approximation sign in (2);
the source gives a plug-in formula there, not an explicit ratio limit.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§2, p. 4, text after Theorem 2.1 and (2))][bartoszekSagitov2014rate]. -/
public theorem_wanted rateEstimate_consistent (rate : ℝ) (σ2 : ℝ≥0) (x₀ : ℝ)
    (hrate : 0 < rate) (hσ : 0 < σ2) :
    let μ := sampleVarianceLaw rate σ2 x₀
    let ρ2 := (σ2 : ℝ) / rate
    ((fun n : ℕ => variance (fun s => rateEstimate n s / ρ2) (μ n) -
        (1 + Real.pi ^ 2 / 6) / (Real.log n + Real.eulerMascheroniConstant - 2) ^ 2)
      =O[atTop] (fun n : ℕ => (n : ℝ)⁻¹)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n {s | ε ≤ |rateEstimate n s - ρ2|}) atTop (𝓝 0)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ n
      {s | ε ≤ |estimatedSE n s / Real.sqrt (variance (rateEstimate n) (μ n)) - 1|})
      atTop (𝓝 0))

/-- For distinct tips `i` and `j` in a Yule history with intervals `t`, the backward time
from observation to their most recent common ancestor. Its split rank is the last shared
entry of the two root-to-tip lineages.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§3, (6)–(7), Fig. 3; §4, (8))][bartoszekSagitov2014rate]. -/
def coalescenceTime {n : ℕ} (h : SplitHistory n) (t : Fin n → ℝ) (i j : Fin n) : ℝ :=
  let tree := yuleTree n h
  let shared := commonEvents (lineage tree i.val) (lineage tree j.val)
  timeAtRank t n - timeAtRank t (shared.getLastD 0)

/-- For $n ≥ 4$, sample an ordered quadruple $(i,j,k,l)$ uniformly without replacement,
independently of the unit-rate Yule tree. The three coordinates are the coalescence times of
$(i,j)$, $(i,k)$ and $(l,k)$ on that same tree. For $n < 4$ the measure is zero.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§3, (7))][bartoszekSagitov2014rate]. -/
def coalescenceLaw (n : ℕ) : Measure (ℝ × ℝ × ℝ) :=
  ((treeLaw 1 n).prod (uniformOn {q : Fin 4 → Fin n | Function.Injective q})).map fun p =>
    let τ := coalescenceTime p.1.1 p.1.2
    let q := p.2
    (τ (q 0) (q 1), τ (q 0) (q 2), τ (q 3) (q 2))

/-- On the standard Yule tree, for a uniform sample of four distinct tips $(i,j,k,l)$, the
variance of the backward time for $(i,j)$ and its covariances with those for $(i,k)$ and
$(l,k)$ differ from $π^2/6$, $2-π^2/6$ and $3-5π^2/18$, respectively, by
$O(n^{-1} \log^2 n)$ as the number $n$ of tips tends to infinity.

Source: [K. Bartoszek and S. Sagitov, *A Consistent Estimator of the Evolutionary Rate*
(§3, (7) and Proposition 3.1)][bartoszekSagitov2014rate]. -/
public theorem_wanted coalescenceTime_moments :
    let error := fun n : ℕ => (n : ℝ)⁻¹ * Real.log n ^ 2
    ((fun n => variance Prod.fst (coalescenceLaw n) - Real.pi ^ 2 / 6) =O[atTop] error) ∧
    ((fun n => covariance Prod.fst (fun p => p.2.1) (coalescenceLaw n) -
      (2 - Real.pi ^ 2 / 6)) =O[atTop] error) ∧
    ((fun n => covariance Prod.fst (fun p => p.2.2) (coalescenceLaw n) -
      (3 - 5 * Real.pi ^ 2 / 18)) =O[atTop] error)

/-! ### Checks of the model -/

-- Both the split history and the full vector of holding times are sampled with total mass one.
example (rate : ℝ) (hrate : 0 < rate) (n : ℕ) : IsProbabilityMeasure (treeLaw rate n) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (expMeasure (((i.val : ℝ) + 1) * rate)) :=
    fun _ => isProbabilityMeasure_expMeasure (by positivity)
  unfold treeLaw
  infer_instance

-- The first interval is the stem; both daughters run for the entire second interval.
example (t : Fin 2 → ℝ) : datedTree t (yuleTree 2 fun _ => 0) =
    (t 0, .node (t 1) (.leaf ()) (t 1) (.leaf ())) := by
  have tree : yuleTree 2 (fun _ => 0) = .node 1 .nil .nil := by
    rw [yuleTree_eq]
    exact splitLeaf_nil 1 _
  rw [tree]
  change (timeAtRank t 1, BranchLengthTree.node (timeAtRank t 2 - timeAtRank t 1)
    (.leaf ()) (timeAtRank t 2 - timeAtRank t 1) (.leaf ())) = _
  simp [timeAtRank, Fin.partialSum, List.ofFn_succ]

-- Splitting the left daughter gives tips 0 and 1 common split 2, but 0 and 2 common split 1.
example (t : Fin 3 → ℝ) :
    coalescenceTime (fun _ => 0) t 0 1 = timeAtRank t 3 - timeAtRank t 2 ∧
    coalescenceTime (fun _ => 0) t 0 2 = timeAtRank t 3 - timeAtRank t 1 := by
  have tree : yuleTree 3 (fun _ => 0) = .node 1 (.node 2 .nil .nil) .nil := by
    rw [yuleTree_eq]
    change splitLeaf 2 0 (splitLeaf 1 0 .nil) = _
    simp [splitLeaf_nil, splitLeaf_node, BinaryTree.numLeaves]
  constructor <;>
    simp [coalescenceTime, tree, lineage_node, lineage_nil, commonEvents, BinaryTree.numLeaves]

example (s : ℝ) : rateEstimate 2 s = 2 * s := by
  norm_num [rateEstimate, harmonicFactor, harmonic_succ]

end WantedExt.Biology.Phylogenetics.YuleBrownianMotion
