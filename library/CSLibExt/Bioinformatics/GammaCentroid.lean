/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Order.Filter.Extr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Generalized centroid estimators

Many predictions in bioinformatics are binary vectors: which pairs of positions of two sequences
are aligned, which base pairs of an RNA sequence form, which splits a phylogenetic tree has.
Hamada, Kiryu, Iwasaki and Asai treat them in one framework. A prediction is a binary vector
`y : ι → Bool` over a finite index type `ι` (`ι = Fin n` gives `{0, 1}^n`), chosen from a set `𝒴`
of admissible predictions, and `π` gives weights to the binary vectors: a posterior distribution
`p(θ | D)` given data `D` when the weights are nonnegative with total weight `1`.

* `IsMaximumExpectedGainEstimator π G 𝒴 y`: `y ∈ 𝒴` maximizes the weighted gain
  `expectedGain π G y = ∑_θ π(θ) G(θ, y)` over `𝒴` (Definition 3 of the source; the maximizer
  need not be unique).
* `truePositives`, `trueNegatives`, `falsePositives`, `falseNegatives`: the numbers `TP`, `TN`,
  `FP` and `FN` of coordinates `i` with `(θ i, y i) = (1, 1)`, `(0, 0)`, `(0, 1)` and `(1, 0)`.
* `gammaGain γ θ y = γ · TP(θ, y) + TN(θ, y)` and `IsGammaCentroidEstimator π γ 𝒴 y`, the maximum
  expected gain estimators for this gain (Definition 7 of the source); `γ = 1` gives the centroid
  estimator of Carvalho and Lawrence.
* `marginal π i = ∑_{θ : θ i = 1} π(θ)`, the marginal probability `p_i = P(θ i = 1)` when `π` is a
  probability distribution (alignment or base-pairing probabilities), and the consensus estimator
  `consensus π γ`, whose coordinate `i` is `1` exactly when `p_i > 1 / (γ + 1)`.
* `exclusionSpace F`: the binary vectors with at most one coordinate equal to `1` in each index
  set of the family `F`; the source writes the spaces of pairwise alignments and of RNA secondary
  structures in this form (Appendix, "Discrete (binary) spaces in bioinformatics").

## Main results

* `gammaCentroid_characterization`: for a probability distribution `π` on the binary vectors,
  0. the maximum expected gain estimators for the delta gain `[θ = y]` are the maximizers of `π`
     over `𝒴`, the Bayesian maximum likelihood estimators; `G_1` counts the correctly predicted
     coordinates, and the `1`-centroid estimators are the minimizers over `𝒴` of the expected
     Hamming loss;
  1. for `α₁, α₂, α₃, α₄ > 0`, the maximum expected gain estimators for
     `α₁ TP + α₂ TN - α₃ FP - α₄ FN` are exactly the `γ`-centroid estimators with
     `γ = (α₁ + α₄) / (α₂ + α₃)` (Theorem 2 of the source);
  2. `E[G_γ(θ, y)] = ∑_{i : y i = 1} ((γ + 1) p_i - 1) + ∑_i (1 - p_i)`; for `γ > 0` the
     `γ`-centroid estimators are exactly the maximizers over `𝒴` of
     `∑_{i : y i = 1} (p_i - 1 / (γ + 1))`, and if `𝒴` is closed under switching a coordinate
     from `1` to `0`, none of them has a `1` at a coordinate with `p_i < 1 / (γ + 1)` (Eqs. (6)
     and (7) and Theorem 3 of the source);
  3. if `𝒴 = exclusionSpace F` for a family `F` of index sets, `π` is supported on `𝒴` and
     `0 < γ ≤ 1`, the consensus estimator lies in `𝒴` and is a `γ`-centroid estimator, the only one
     when no `p_i` equals `1 / (γ + 1)` (Corollary 1 of the source, with uniqueness).

## Implementation notes

The undocumented component theorems below hold more generally: items 0 and 1 for all real weights
`π`, item 1 whenever `α₂ + α₃ > 0`; the formula of item 2 for real weights of total weight `1`, and
its other two clauses for such weights and `γ > -1`; in item 3, the consensus estimator is a
`γ`-centroid estimator over every `𝒴` that contains it, the only one when no `p_i` equals
`1 / (γ + 1)`, for real weights of total weight `1` and `γ > -1`
(`isGammaCentroidEstimator_consensus`, `eq_consensus_of_isGammaCentroidEstimator`), and it lies in
`exclusionSpace F` for nonnegative weights of total weight `1` supported there and `0 ≤ γ ≤ 1`
(`consensus_mem_exclusionSpace`).

Related notions with another setting: Mathlib's `ProbabilityTheory.IsBayesEstimator` and
`ProbabilityTheory.IsArgminEstimator` take losses in `ℝ≥0∞`, a data kernel and a prior measure;
`Cslib.MachineLearning.Bayesian.IsMAP` is the maximum a posteriori hypothesis of a kernel model; and
the posterior decoding path of a hidden Markov model,
`Cslib.MachineLearning.Sequence.HiddenMarkov.posteriorPath`, has the largest expected number of
correctly decoded states among all state paths (`expectedCorrect_le_posteriorPath`). Here the gains
are real, the posterior is a finite family of real weights on binary vectors, and the predictions
range over an arbitrary set `𝒴` of binary vectors.

## References

* M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
  bioinformatics*, PLoS ONE 6 (2011), e16450, https://doi.org/10.1371/journal.pone.0016450,
  Definitions 1–7, Theorems 1–3, Corollary 1 and their proofs.
* L. E. Carvalho and C. E. Lawrence, *Centroid estimation in discrete high-dimensional spaces with
  applications in biology*, Proc. Natl. Acad. Sci. USA 105 (2008), 3209–3214.
-/

@[expose] public section

set_option autoImplicit false

open Finset

namespace Cslib.Bioinformatics.GammaCentroid

variable {ι : Type*} [Fintype ι]

/-! ### Confusion counts and the gain `G_γ` -/

/-- **True positives.** For binary vectors $\theta$ and $y$ on a finite index set, the number of
true positives $\mathrm{TP}(\theta, y)$ is the number of coordinates $i$ with $\theta_i = 1$ and
$y_i = 1$.

Source: as defined on the repository page `is-gamma-centroid-estimator.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Definitions 4, 5 and 7), and gives no full reference for it (not read;
unverified). -/
def truePositives (θ y : ι → Bool) : ℕ := #{i | θ i = true ∧ y i = true}

/-- **True negatives.** For binary vectors $\theta$ and $y$ on a finite index set, the number of
true negatives $\mathrm{TN}(\theta, y)$ is the number of coordinates $i$ with $\theta_i = 0$ and
$y_i = 0$.

Source: as defined on the repository page `is-gamma-centroid-estimator.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Definitions 4, 5 and 7), and gives no full reference for it (not read;
unverified). -/
def trueNegatives (θ y : ι → Bool) : ℕ := #{i | θ i = false ∧ y i = false}

/-- **False positives.** For binary vectors $\theta$ and $y$ on a finite index set, the number of
false positives $\mathrm{FP}(\theta, y)$ is the number of coordinates $i$ with $\theta_i = 0$ and
$y_i = 1$.

Source: as stated on the repository page `gamma-centroid-characterization.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian
maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3,
item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived on the
page), and gives no full reference for it (not read; unverified). -/
def falsePositives (θ y : ι → Bool) : ℕ := #{i | θ i = false ∧ y i = true}

/-- **False negatives.** For binary vectors $\theta$ and $y$ on a finite index set, the number of
false negatives $\mathrm{FN}(\theta, y)$ is the number of coordinates $i$ with $\theta_i = 1$ and
$y_i = 0$.

Source: as stated on the repository page `gamma-centroid-characterization.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian
maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3,
item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived on the
page), and gives no full reference for it (not read; unverified). -/
def falseNegatives (θ y : ι → Bool) : ℕ := #{i | θ i = true ∧ y i = false}

/-- **The gain $G_\gamma$.** For a real number $\gamma$ and binary vectors $\theta$ and $y$ on a
finite index set, the gain of predicting $y$ when the truth is $\theta$ is
$G_\gamma(\theta, y) = \gamma \cdot \mathrm{TP}(\theta, y) + \mathrm{TN}(\theta, y)$, where
$\mathrm{TP}(\theta, y)$ and $\mathrm{TN}(\theta, y)$ are the numbers of coordinates $i$ with
$\theta_i = y_i = 1$ and with $\theta_i = y_i = 0$.

Source: as defined on the repository page `is-gamma-centroid-estimator.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Definitions 4, 5 and 7), and gives no full reference for it (not read;
unverified). -/
def gammaGain (γ : ℝ) (θ y : ι → Bool) : ℝ := γ * truePositives θ y + trueNegatives θ y

/-- **Binary vectors with at most one 1 in each member of a family.** For a family $F$ of subsets
of a finite index set, $\mathcal{Y}_F$ is the set of binary vectors $y$ with at most one
coordinate equal to $1$ in each member of $F$: for every $S \in F$ and all $i, j \in S$, if
$y_i = y_j = 1$ then $i = j$.

Source: as stated on the repository page `gamma-centroid-characterization.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian
maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3,
item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived on the
page), and gives no full reference for it (not read; unverified). -/
def exclusionSpace (F : Set (Set ι)) : Set (ι → Bool) :=
  {y | ∀ S ∈ F, ∀ i ∈ S, ∀ j ∈ S, y i = true → y j = true → i = j}

-- `G_γ` coordinate by coordinate: `γ` for a true positive, `1` for a true negative.
private theorem gammaGain_eq_sum (γ : ℝ) (θ y : ι → Bool) :
    gammaGain γ θ y =
      ∑ i, if y i = true then (if θ i = true then γ else 0) else (if θ i = true then 0 else 1) := by
  simp only [gammaGain, truePositives, trueNegatives, natCast_card_filter, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases θ i <;> cases y i <;> simp

-- `α₁ TP + α₂ TN - α₃ FP - α₄ FN` coordinate by coordinate.
private theorem linearGain_eq_sum (α₁ α₂ α₃ α₄ : ℝ) (θ y : ι → Bool) :
    α₁ * truePositives θ y + α₂ * trueNegatives θ y - α₃ * falsePositives θ y -
        α₄ * falseNegatives θ y =
      ∑ i, if y i = true then (if θ i = true then α₁ else -α₃)
        else (if θ i = true then -α₄ else α₂) := by
  simp only [truePositives, trueNegatives, falsePositives, falseNegatives, natCast_card_filter,
    mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases θ i <;> cases y i <;> simp

-- `G_1(θ, y)` is the number of correctly predicted coordinates.
theorem gammaGain_one (θ y : ι → Bool) : gammaGain 1 θ y = #{i | θ i = y i} := by
  rw [gammaGain_eq_sum, natCast_card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases θ i <;> cases y i <;> simp

-- Over all binary vectors `z`, the sum `∑_{i : z i = 1} (p_i - t)` is largest at the
-- thresholded vector `[p_i > t]`.
private theorem sum_le_sum_threshold (p : ι → ℝ) (t : ℝ) (z : ι → Bool) :
    ∑ i with z i = true, (p i - t) ≤ ∑ i with decide (t < p i) = true, (p i - t) := by
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hz : z i = true <;> by_cases hp : t < p i <;> simp [hz, hp] <;> linarith

-- A binary vector `y` whose sum `∑_{i : y i = 1} (p_i - t)` is as large as that of the
-- thresholded vector `[p_i > t]` equals it, when no `p_i` equals `t`.
private theorem eq_threshold_of_le_sum (p : ι → ℝ) (t : ℝ) (y : ι → Bool)
    (hge : ∑ i with decide (t < p i) = true, (p i - t) ≤ ∑ i with y i = true, (p i - t))
    (hne : ∀ i, p i ≠ t) : y = fun i => decide (t < p i) := by
  have hle := sum_le_sum_threshold p t y
  -- The two sums agree, so each term of their difference, which is `≤ 0`, vanishes.
  have hterm : ∀ i ∈ (univ : Finset ι),
      (if y i = true then p i - t else 0) -
        (if decide (t < p i) = true then p i - t else 0) ≤ 0 := by
    intro i _
    by_cases hz : y i = true <;> by_cases hp : t < p i <;> simp [hz, hp] <;> linarith
  have hsum : ∑ i, ((if y i = true then p i - t else 0) -
      (if decide (t < p i) = true then p i - t else 0)) = 0 := by
    rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
    linarith
  have hzero := (sum_eq_zero_iff_of_nonpos hterm).mp hsum
  funext i
  have hi := hzero i (mem_univ i)
  by_cases hp : t < p i
  · simp only [hp, decide_true]
    by_contra hz
    simp only [Bool.not_eq_true] at hz
    simp [hz, hp] at hi
    linarith
  · simp only [hp, decide_false]
    by_contra hz
    simp only [Bool.not_eq_false] at hz
    simp [hz, hp] at hi
    exact hne i (by linarith)

/-! ### Maximum expected gain estimators -/

variable [DecidableEq ι]

/-- **Expected gain.** For real weights $\pi(\theta)$ on the binary vectors $\theta$ of a finite
index set, a real gain $G(\theta, y)$ of predicting $y$ when the truth is $\theta$, and a binary
vector $y$, the weighted gain of $y$ is $\sum_\theta \pi(\theta)\, G(\theta, y)$, the expected gain
$\mathbb{E}_{\theta \sim \pi}[G(\theta, y)]$ when $\pi$ is a probability distribution.

Source: as defined on the repository page `is-maximum-expected-gain-estimator.md` in the
folder `mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (Definition 3), and gives no full reference for it (not read; unverified). -/
def expectedGain (π : (ι → Bool) → ℝ) (G : (ι → Bool) → (ι → Bool) → ℝ) (y : ι → Bool) : ℝ :=
  ∑ θ, π θ * G θ y

/-- **Maximum expected gain estimator.** Let `ι` be a finite index type, let `π` assign a real
weight `π(θ)` to each binary vector `θ : ι → Bool`, let `G(θ, y)` be a real gain for predicting `y`
when the truth is `θ`, and let `𝒴` be a set of binary vectors, the admissible predictions. A binary
vector `y` is a maximum expected gain estimator if `y ∈ 𝒴` and `y` maximizes the weighted gain
`z ↦ ∑_θ π(θ) G(θ, z)` over `𝒴`: `∑_θ π(θ) G(θ, z) ≤ ∑_θ π(θ) G(θ, y)` for every `z ∈ 𝒴`. When
`π` is a probability distribution (nonnegative weights with total weight `1`), such as a posterior
distribution `p(θ | D)`, the weighted gain is the expected gain `E_{θ ∼ π}[G(θ, z)]`. The
definition does not require the maximizer to be unique.

The source's version: Hamada et al. take a probability distribution `p(θ | D)` on `𝒴` and a gain
`G : 𝒴 × 𝒴 → ℝ⁺`, and maximize `∫ G(θ, y) p(θ | D) dθ` over `y ∈ 𝒴` (Assumption 1, Definitions 2
and 3).

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Definition 3. -/
def IsMaximumExpectedGainEstimator (π : (ι → Bool) → ℝ) (G : (ι → Bool) → (ι → Bool) → ℝ)
    (𝒴 : Set (ι → Bool)) (y : ι → Bool) : Prop :=
  y ∈ 𝒴 ∧ IsMaxOn (expectedGain π G) 𝒴 y

/-- **γ-centroid estimator.** Let `ι` be a finite index type, let `π` assign a real weight `π(θ)`
to each binary vector `θ : ι → Bool`, let `γ` be a real number and let `𝒴` be a set of binary
vectors. A binary vector `y` is a γ-centroid estimator if it is a maximum expected gain estimator
(`IsMaximumExpectedGainEstimator`) for the gain
`G_γ(θ, y) = γ · TP(θ, y) + TN(θ, y) = ∑_i (γ [θ i = 1] [y i = 1] + [θ i = 0] [y i = 0])`,
where `TP(θ, y)` is the number of coordinates `i` with `θ i = y i = 1` and `TN(θ, y)` the number
with `θ i = y i = 0`: `y ∈ 𝒴` and `y` maximizes `z ↦ ∑_θ π(θ) G_γ(θ, z)` over `𝒴`. The definition
accepts every real `γ` and real weights `π`.

The source's version: Hamada et al. define the γ-centroid estimator for a fixed `γ ≥ 0` and a
probability distribution `p(θ | D)` on `𝒴` (Definition 7); the case `γ = 1` is the centroid
estimator (Definition 5).

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450, Definitions 4, 5 and 7. -/
def IsGammaCentroidEstimator (π : (ι → Bool) → ℝ) (γ : ℝ) (𝒴 : Set (ι → Bool))
    (y : ι → Bool) : Prop :=
  IsMaximumExpectedGainEstimator π (gammaGain γ) 𝒴 y

/-- **Marginal weight of a coordinate.** For real weights $\pi(\theta)$ on the binary vectors
$\theta$ of a finite index set and a coordinate $i$, the marginal weight of $i$ is
$p_i = \sum_{\theta : \theta_i = 1} \pi(\theta)$, the marginal probability that $\theta_i = 1$ when
$\pi$ is a probability distribution.

Allowing arbitrary real weights is introduced here; the page takes a probability distribution.

Source: as stated on the repository page `gamma-centroid-characterization.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian
maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3,
item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived on the
page), and gives no full reference for it (not read; unverified). -/
def marginal (π : (ι → Bool) → ℝ) (i : ι) : ℝ := ∑ θ with θ i = true, π θ

/-- **Consensus estimator.** For real weights $\pi(\theta)$ on the binary vectors $\theta$ of a
finite index set and a real number $\gamma$, the consensus estimator $\hat y$ is the binary vector
with $\hat y_i = 1$ exactly when $p_i > 1 / (\gamma + 1)$, where
$p_i = \sum_{\theta : \theta_i = 1} \pi(\theta)$ is the marginal weight of the coordinate $i$.

Allowing any real $\gamma$ and arbitrary real weights is introduced here; the page takes a
probability distribution and $0 < \gamma \le 1$. Here $1 / 0$ is read as $0$, so that at
$\gamma = -1$ the condition is $p_i > 0$.

Source: as stated on the repository page `gamma-centroid-characterization.md` in the folder
`mccaskill-partition-function-for-rna-folding/` of
`graph/roadmap/Biology/bioinformatics/rna-secondary-structure/`, which credits M. Hamada,
H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in bioinformatics*, PLoS ONE 6
(2011), e16450 (item 0 from the remarks after Definitions 3 and 5 (Definition 1 for the Bayesian
maximum likelihood estimator), item 1 from Theorem 2, item 2 from Eqs. (6) and (7) and Theorem 3,
item 3 from Corollary 1 (through Theorem 1); the uniqueness clause of item 3 is derived on the
page), and gives no full reference for it (not read; unverified). -/
noncomputable def consensus (π : (ι → Bool) → ℝ) (γ : ℝ) : ι → Bool :=
  fun i => decide (1 / (γ + 1) < marginal π i)

-- The `π`-weighted sum of a quantity that depends only on coordinate `i` of `θ`.
private theorem sum_mul_ite (π : (ι → Bool) → ℝ) (i : ι) (c d : ℝ) :
    ∑ θ, π θ * (if θ i = true then c else d) =
      c * marginal π i + d * (∑ θ, π θ - marginal π i) := by
  have hsplit : ∑ θ, π θ * (if θ i = true then c else d) =
      c * ∑ θ with θ i = true, π θ + d * ∑ θ with ¬θ i = true, π θ := by
    rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun θ _ => ?_
    split_ifs <;> ring
  have htot : ∑ θ with θ i = true, π θ + ∑ θ with ¬θ i = true, π θ = ∑ θ, π θ :=
    sum_filter_add_sum_filter_not _ _ _
  rw [hsplit, marginal]
  linear_combination d * htot

-- The weighted gain is affine in the gain: `E[a G + c] = a E[G] + E[c]`.
private theorem expectedGain_affine (π : (ι → Bool) → ℝ) {G G' : (ι → Bool) → (ι → Bool) → ℝ}
    (a : ℝ) (c : (ι → Bool) → ℝ) (h : ∀ θ y, G' θ y = a * G θ y + c θ) (y : ι → Bool) :
    expectedGain π G' y = a * expectedGain π G y + ∑ θ, π θ * c θ := by
  simp only [expectedGain, h, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun θ _ => ?_
  ring

-- For every real weights `π` and every set `𝒴`: a positive multiple of a gain plus a term that
-- depends only on `θ` has the same maximum expected gain estimators.
theorem isMaximumExpectedGainEstimator_congr_affine (π : (ι → Bool) → ℝ)
    {G G' : (ι → Bool) → (ι → Bool) → ℝ} {a : ℝ} (ha : 0 < a) (c : (ι → Bool) → ℝ)
    (h : ∀ θ y, G' θ y = a * G θ y + c θ) (𝒴 : Set (ι → Bool)) (y : ι → Bool) :
    IsMaximumExpectedGainEstimator π G' 𝒴 y ↔ IsMaximumExpectedGainEstimator π G 𝒴 y := by
  simp only [IsMaximumExpectedGainEstimator, isMaxOn_iff, expectedGain_affine π a c h,
    add_le_add_iff_right, mul_le_mul_iff_right₀ ha]

/-! ### The delta gain and the Hamming loss -/

-- For every real weights `π`: the maximum expected gain estimators for the delta gain `[θ = y]`
-- are the maximizers of `π` over `𝒴` (the Bayesian maximum likelihood estimators).
theorem isMaximumExpectedGainEstimator_delta_iff (π : (ι → Bool) → ℝ) (𝒴 : Set (ι → Bool))
    (y : ι → Bool) :
    IsMaximumExpectedGainEstimator π (fun θ y => if θ = y then 1 else 0) 𝒴 y ↔
      y ∈ 𝒴 ∧ IsMaxOn π 𝒴 y := by
  have h (z : ι → Bool) : expectedGain π (fun θ y => if θ = y then 1 else 0) z = π z := by
    simp [expectedGain]
  simp only [IsMaximumExpectedGainEstimator, isMaxOn_iff, h]

-- For every real weights `π`: the `1`-centroid estimators are the maximum expected gain
-- estimators for the number of correctly predicted coordinates.
theorem isGammaCentroidEstimator_one_iff (π : (ι → Bool) → ℝ) (𝒴 : Set (ι → Bool))
    (y : ι → Bool) :
    IsGammaCentroidEstimator π 1 𝒴 y ↔
      IsMaximumExpectedGainEstimator π (fun θ y => (#{i | θ i = y i} : ℝ)) 𝒴 y := by
  have h : (gammaGain 1 : (ι → Bool) → (ι → Bool) → ℝ) = fun θ y => (#{i | θ i = y i} : ℝ) := by
    funext θ y
    exact gammaGain_one θ y
  rw [IsGammaCentroidEstimator, h]

-- For every real weights `π`: the `1`-centroid estimators are the minimizers over `𝒴` of the
-- weighted Hamming loss `z ↦ ∑_θ π(θ) d_H(θ, z)`.
theorem isGammaCentroidEstimator_one_iff_isMinOn_hammingDist (π : (ι → Bool) → ℝ)
    (𝒴 : Set (ι → Bool)) (y : ι → Bool) :
    IsGammaCentroidEstimator π 1 𝒴 y ↔
      y ∈ 𝒴 ∧ IsMinOn (fun z => ∑ θ, π θ * (hammingDist θ z : ℝ)) 𝒴 y := by
  have hpt (θ z : ι → Bool) : (hammingDist θ z : ℝ) = Fintype.card ι - gammaGain 1 θ z := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => θ i = z i)
    rw [card_univ] at h
    rw [gammaGain_one, hammingDist, ← h]
    push_cast
    ring
  have h (z : ι → Bool) : ∑ θ, π θ * (hammingDist θ z : ℝ) =
      Fintype.card ι * ∑ θ, π θ - expectedGain π (gammaGain 1) z := by
    simp only [hpt, expectedGain, mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    refine sum_congr rfl fun θ _ => ?_
    ring
  simp only [IsGammaCentroidEstimator, IsMaximumExpectedGainEstimator, isMaxOn_iff, isMinOn_iff,
    h, sub_le_sub_iff_left]

/-! ### Linear combinations of TP, TN, FP and FN -/

-- For every real weights `π` and every set `𝒴`, if `α₂ + α₃ > 0`: the maximum expected gain
-- estimators for `α₁ TP + α₂ TN - α₃ FP - α₄ FN` are the `γ`-centroid estimators with
-- `γ = (α₁ + α₄) / (α₂ + α₃)`.
theorem isMaximumExpectedGainEstimator_linearGain_iff (π : (ι → Bool) → ℝ)
    (𝒴 : Set (ι → Bool)) {α₁ α₂ α₃ α₄ : ℝ} (hα : 0 < α₂ + α₃) (y : ι → Bool) :
    IsMaximumExpectedGainEstimator π
        (fun θ y => α₁ * truePositives θ y + α₂ * trueNegatives θ y -
          α₃ * falsePositives θ y - α₄ * falseNegatives θ y) 𝒴 y ↔
      IsGammaCentroidEstimator π ((α₁ + α₄) / (α₂ + α₃)) 𝒴 y := by
  -- `α₁ TP + α₂ TN - α₃ FP - α₄ FN = (α₂ + α₃) G_γ - α₄ #{θ i = 1} - α₃ #{θ i = 0}`.
  refine isMaximumExpectedGainEstimator_congr_affine π hα
    (fun θ => ∑ i, if θ i = true then -α₄ else -α₃) (fun θ y => ?_) 𝒴 y
  rw [linearGain_eq_sum, gammaGain_eq_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases θ i <;> cases y i <;> simp
  field_simp
  ring

/-! ### The expected gain in terms of the marginals -/

-- For weights of total weight `1`:
-- `∑_θ π(θ) G_γ(θ, y) = ∑_{i : y i = 1} ((γ + 1) p_i - 1) + ∑_i (1 - p_i)`.
theorem expectedGain_gammaGain (π : (ι → Bool) → ℝ) (hπ : ∑ θ, π θ = 1) (γ : ℝ)
    (y : ι → Bool) :
    expectedGain π (gammaGain γ) y =
      ∑ i with y i = true, ((γ + 1) * marginal π i - 1) + ∑ i, (1 - marginal π i) := by
  have h1 : expectedGain π (gammaGain γ) y = ∑ i, ∑ θ, π θ *
      (if y i = true then (if θ i = true then γ else 0) else (if θ i = true then 0 else 1)) := by
    simp only [expectedGain, gammaGain_eq_sum, mul_sum]
    exact sum_comm
  rw [h1, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases y i <;> simp only [Bool.false_eq_true, ↓reduceIte, sum_mul_ite, hπ] <;> ring

-- For weights of total weight `1` and `γ > -1`: the `γ`-centroid estimators are the maximizers
-- over `𝒴` of `∑_{i : y i = 1} (p_i - 1 / (γ + 1))`.
theorem isGammaCentroidEstimator_iff_isMaxOn (π : (ι → Bool) → ℝ) (hπ : ∑ θ, π θ = 1)
    (𝒴 : Set (ι → Bool)) {γ : ℝ} (hγ : 0 < γ + 1) (y : ι → Bool) :
    IsGammaCentroidEstimator π γ 𝒴 y ↔
      y ∈ 𝒴 ∧ IsMaxOn (fun z => ∑ i with z i = true, (marginal π i - 1 / (γ + 1))) 𝒴 y := by
  have key (z : ι → Bool) : expectedGain π (gammaGain γ) z =
      (γ + 1) * ∑ i with z i = true, (marginal π i - 1 / (γ + 1)) + ∑ i, (1 - marginal π i) := by
    rw [expectedGain_gammaGain π hπ, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    field_simp
  simp only [IsGammaCentroidEstimator, IsMaximumExpectedGainEstimator, isMaxOn_iff, key,
    add_le_add_iff_right, mul_le_mul_iff_right₀ hγ]

-- Switching a coordinate `i` of `y` from `1` to `0` removes the term of `i` from the sum.
private theorem sum_update_false (f : ι → ℝ) (y : ι → Bool) {i : ι} (hi : y i = true) :
    ∑ j with Function.update y i false j = true, f j = ∑ j with y j = true, f j - f i := by
  have hfilt : ({j | Function.update y i false j = true} : Finset ι) =
      ({j | y j = true} : Finset ι).erase i := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [hfilt, eq_sub_iff_add_eq, sum_erase_add _ _ (by simpa using hi)]

-- For weights of total weight `1` and `γ > -1`: if `𝒴` is closed under switching a coordinate
-- from `1` to `0`, no `γ`-centroid estimator has a `1` at a coordinate with `p_i < 1 / (γ + 1)`.
theorem eq_false_of_isGammaCentroidEstimator (π : (ι → Bool) → ℝ) (hπ : ∑ θ, π θ = 1)
    {𝒴 : Set (ι → Bool)} (h𝒴 : ∀ z ∈ 𝒴, ∀ i, Function.update z i false ∈ 𝒴) {γ : ℝ}
    (hγ : 0 < γ + 1) {y : ι → Bool} (hy : IsGammaCentroidEstimator π γ 𝒴 y) {i : ι}
    (hi : marginal π i < 1 / (γ + 1)) : y i = false := by
  rw [isGammaCentroidEstimator_iff_isMaxOn π hπ 𝒴 hγ, isMaxOn_iff] at hy
  by_contra h
  have hyi : y i = true := by simpa using h
  have hle := hy.2 _ (h𝒴 y hy.1 i)
  rw [sum_update_false _ y hyi] at hle
  linarith

/-! ### Thresholding the marginals -/

-- A probability distribution supported on `exclusionSpace F` gives two distinct coordinates of
-- one index set marginals of sum at most `1`.
private theorem marginal_add_marginal_le_one (π : (ι → Bool) → ℝ) (hπ0 : ∀ θ, 0 ≤ π θ)
    (hπ1 : ∑ θ, π θ = 1) {F : Set (Set ι)} (hsupp : ∀ θ, θ ∉ exclusionSpace F → π θ = 0)
    {S : Set ι} (hS : S ∈ F) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    marginal π i + marginal π j ≤ 1 := by
  rw [marginal, marginal, sum_filter, sum_filter, ← sum_add_distrib, ← hπ1]
  refine sum_le_sum fun θ _ => ?_
  by_cases hθ : θ ∈ exclusionSpace F
  · by_cases hθi : θ i = true
    · have hθj : θ j ≠ true := fun hθj => hij (hθ S hS i hi j hj hθi hθj)
      simp [hθi, hθj]
    · by_cases hθj : θ j = true <;> simp [hθi, hθj, hπ0 θ]
  · simp [hsupp θ hθ]

-- For a probability distribution supported on `exclusionSpace F` and `0 ≤ γ ≤ 1`: the consensus
-- estimator lies in `exclusionSpace F`.
theorem consensus_mem_exclusionSpace (π : (ι → Bool) → ℝ) (hπ0 : ∀ θ, 0 ≤ π θ)
    (hπ1 : ∑ θ, π θ = 1) {F : Set (Set ι)} (hsupp : ∀ θ, θ ∉ exclusionSpace F → π θ = 0)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : consensus π γ ∈ exclusionSpace F := by
  intro S hS i hi j hj hci hcj
  by_contra hij
  have hhalf : 1 / 2 ≤ 1 / (γ + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
  have h1 : 1 / (γ + 1) < marginal π i := by simpa [consensus] using hci
  have h2 : 1 / (γ + 1) < marginal π j := by simpa [consensus] using hcj
  have := marginal_add_marginal_le_one π hπ0 hπ1 hsupp hS hi hj hij
  linarith

-- For weights of total weight `1` and `γ > -1`: the consensus estimator is a `γ`-centroid
-- estimator whenever it lies in `𝒴`.
theorem isGammaCentroidEstimator_consensus (π : (ι → Bool) → ℝ) (hπ : ∑ θ, π θ = 1)
    {𝒴 : Set (ι → Bool)} {γ : ℝ} (hγ : 0 < γ + 1) (hc : consensus π γ ∈ 𝒴) :
    IsGammaCentroidEstimator π γ 𝒴 (consensus π γ) := by
  rw [isGammaCentroidEstimator_iff_isMaxOn π hπ 𝒴 hγ, isMaxOn_iff]
  exact ⟨hc, fun z _ => sum_le_sum_threshold _ _ z⟩

-- For weights of total weight `1` and `γ > -1`: if the consensus estimator lies in `𝒴` and no
-- `p_i` equals `1 / (γ + 1)`, it is the only `γ`-centroid estimator.
theorem eq_consensus_of_isGammaCentroidEstimator (π : (ι → Bool) → ℝ) (hπ : ∑ θ, π θ = 1)
    {𝒴 : Set (ι → Bool)} {γ : ℝ} (hγ : 0 < γ + 1) (hc : consensus π γ ∈ 𝒴)
    (hne : ∀ i, marginal π i ≠ 1 / (γ + 1)) {y : ι → Bool}
    (hy : IsGammaCentroidEstimator π γ 𝒴 y) : y = consensus π γ := by
  rw [isGammaCentroidEstimator_iff_isMaxOn π hπ 𝒴 hγ, isMaxOn_iff] at hy
  exact eq_threshold_of_le_sum (marginal π) (1 / (γ + 1)) y (hy.2 _ hc) hne

/-! ### The characterization -/

/-- **Generalized centroid estimators: linear gains, marginal form and thresholding.** Let `ι` be
a finite index type and `π` a probability distribution on the binary vectors `θ : ι → Bool`
(`π(θ) ≥ 0` and `∑_θ π(θ) = 1`). Write `p_i = ∑_{θ : θ i = 1} π(θ)` for the marginal probability
of coordinate `i`, `TP`, `TN`, `FP`, `FN` for the numbers of coordinates `i` with
`(θ i, y i) = (1, 1)`, `(0, 0)`, `(0, 1)`, `(1, 0)`, and `G_γ = γ · TP + TN`. Maximum expected
gain estimators and γ-centroid estimators are taken with respect to `π`
(`IsMaximumExpectedGainEstimator`, `IsGammaCentroidEstimator`). Then for every set `𝒴` of binary
vectors:

0. the maximum expected gain estimators for the delta gain `[θ = y]` are the maximizers of `π`
   over `𝒴`; `G_1(θ, y)` is the number of coordinates `i` with `θ i = y i`, so the `1`-centroid
   estimators are the maximum expected gain estimators for that number, and they are exactly the
   minimizers over `𝒴` of the expected Hamming loss `z ↦ ∑_θ π(θ) d_H(θ, z)`;
1. for `α₁, α₂, α₃, α₄ > 0`, the maximum expected gain estimators for the gain
   `α₁ TP + α₂ TN - α₃ FP - α₄ FN` are exactly the γ-centroid estimators with
   `γ = (α₁ + α₄) / (α₂ + α₃)`;
2. for every real `γ` and every binary vector `y`, the expected gain is
   `∑_θ π(θ) G_γ(θ, y) = ∑_{i : y i = 1} ((γ + 1) p_i - 1) + ∑_i (1 - p_i)`; for `γ > 0`, the
   γ-centroid estimators are exactly the maximizers over `𝒴` of
   `y ↦ ∑_{i : y i = 1} (p_i - 1 / (γ + 1))`; and for `γ > 0`, if `𝒴` is closed under switching
   any one coordinate from `1` to `0`, every γ-centroid estimator `y` has `y i = 0` at each
   coordinate `i` with `p_i < 1 / (γ + 1)`;
3. for every family `F` of subsets of `ι` such that `π` is supported on the set `𝒴_F` of binary
   vectors with at most one coordinate equal to `1` in each member of `F` (`π(θ) = 0` for
   `θ ∉ 𝒴_F`), and every `γ` with `0 < γ ≤ 1`, the consensus estimator `ŷ`, with `ŷ i = 1` exactly
   when `p_i > 1 / (γ + 1)`, lies in `𝒴_F` and is a γ-centroid estimator over `𝒴_F`; if moreover
   no `p_i` equals `1 / (γ + 1)`, it is the only γ-centroid estimator over `𝒴_F`.

The source's version: Hamada et al. take `p(θ | D)` to be a probability distribution on `𝒴`
(Assumption 1), `γ ≥ 0` (Definition 7) and, in Corollary 1, `0 ≤ γ ≤ 1`; here items 0–2 do not
need `π` to be supported on `𝒴`, and the formula of item 2 holds for every real `γ`.

Source: M. Hamada, H. Kiryu, W. Iwasaki and K. Asai, *Generalized centroid estimators in
bioinformatics*, PLoS ONE 6 (2011), e16450: item 0 from the remarks after Definitions 3 and 5
(Definition 1 for the Bayesian maximum likelihood estimator), item 1 from Theorem 2, item 2 from
Eqs. (6) and (7) and Theorem 3, item 3 from Corollary 1 (through Theorem 1); the uniqueness clause
of item 3 is derived here. -/
theorem gammaCentroid_characterization {π : (ι → Bool) → ℝ} (hπ0 : ∀ θ, 0 ≤ π θ)
    (hπ1 : ∑ θ, π θ = 1) (𝒴 : Set (ι → Bool)) :
    (∀ y, IsMaximumExpectedGainEstimator π (fun θ y => if θ = y then 1 else 0) 𝒴 y ↔
        y ∈ 𝒴 ∧ IsMaxOn π 𝒴 y) ∧
      (∀ θ y : ι → Bool, gammaGain 1 θ y = #{i | θ i = y i}) ∧
      (∀ y, IsGammaCentroidEstimator π 1 𝒴 y ↔
        IsMaximumExpectedGainEstimator π (fun θ y => (#{i | θ i = y i} : ℝ)) 𝒴 y) ∧
      (∀ y, IsGammaCentroidEstimator π 1 𝒴 y ↔
        y ∈ 𝒴 ∧ IsMinOn (fun z => ∑ θ, π θ * (hammingDist θ z : ℝ)) 𝒴 y) ∧
      (∀ α₁ α₂ α₃ α₄ : ℝ, 0 < α₁ → 0 < α₂ → 0 < α₃ → 0 < α₄ → ∀ y,
        IsMaximumExpectedGainEstimator π
            (fun θ y => α₁ * truePositives θ y + α₂ * trueNegatives θ y -
              α₃ * falsePositives θ y - α₄ * falseNegatives θ y) 𝒴 y ↔
          IsGammaCentroidEstimator π ((α₁ + α₄) / (α₂ + α₃)) 𝒴 y) ∧
      (∀ (γ : ℝ) y, expectedGain π (gammaGain γ) y =
        ∑ i with y i = true, ((γ + 1) * marginal π i - 1) + ∑ i, (1 - marginal π i)) ∧
      (∀ γ : ℝ, 0 < γ → ∀ y, IsGammaCentroidEstimator π γ 𝒴 y ↔
        y ∈ 𝒴 ∧ IsMaxOn (fun z => ∑ i with z i = true, (marginal π i - 1 / (γ + 1))) 𝒴 y) ∧
      (∀ γ : ℝ, 0 < γ → (∀ z ∈ 𝒴, ∀ i, Function.update z i false ∈ 𝒴) →
        ∀ y, IsGammaCentroidEstimator π γ 𝒴 y →
          ∀ i, marginal π i < 1 / (γ + 1) → y i = false) ∧
      (∀ F : Set (Set ι), (∀ θ, θ ∉ exclusionSpace F → π θ = 0) → ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        consensus π γ ∈ exclusionSpace F ∧
          IsGammaCentroidEstimator π γ (exclusionSpace F) (consensus π γ) ∧
          ((∀ i, marginal π i ≠ 1 / (γ + 1)) →
            ∀ y, IsGammaCentroidEstimator π γ (exclusionSpace F) y → y = consensus π γ)) := by
  refine ⟨isMaximumExpectedGainEstimator_delta_iff π 𝒴, gammaGain_one,
    isGammaCentroidEstimator_one_iff π 𝒴, isGammaCentroidEstimator_one_iff_isMinOn_hammingDist π 𝒴,
    fun α₁ α₂ α₃ α₄ _ h₂ h₃ _ y =>
      isMaximumExpectedGainEstimator_linearGain_iff π 𝒴 (by linarith) y,
    expectedGain_gammaGain π hπ1,
    fun γ hγ y => isGammaCentroidEstimator_iff_isMaxOn π hπ1 𝒴 (by linarith) y,
    fun γ hγ h𝒴 y hy i hi => eq_false_of_isGammaCentroidEstimator π hπ1 h𝒴 (by linarith) hy hi,
    fun F hsupp γ hγ0 hγ1 => ?_⟩
  have hc := consensus_mem_exclusionSpace π hπ0 hπ1 hsupp hγ0.le hγ1
  exact ⟨hc, isGammaCentroidEstimator_consensus π hπ1 (by linarith) hc,
    fun hne y hy => eq_consensus_of_isGammaCentroidEstimator π hπ1 (by linarith) hc hne hy⟩

end Cslib.Bioinformatics.GammaCentroid
