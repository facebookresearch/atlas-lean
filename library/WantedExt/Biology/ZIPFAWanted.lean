/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.ZIPFA
public import MathlibExt.Probability.PoissonWeakConvergence
public import MathlibExt.Probability.MedianOfMeans
public import CSLibExt.MachineLearning.LatentVariable.ExpectationMaximization
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# ZIPFA normalization and EM fitting

Deferred model and fitting guarantees extending `Domains.Biology.Omics.ZIPFA`.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.Omics.ZIPFAWanted

open MeasureTheory ProbabilityTheory Real Filter
open scoped ENNReal NNReal Topology
open Domains.Biology.Omics.ZIPFA
open MathlibExt.Probability.PoissonWeakConvergence (poissonProbMeasure)
open MathlibExt.Probability.MedianOfMeans (sampleMedian)
open MathlibExt.Probability.Statistics.PoissonLikelihood (poissonLik)

/-- Median row total, averaging the lower and upper middle values for even sample sizes. -/
noncomputable def libraryMedian {n m : ℕ} (A : Fin n × Fin m → ℕ) : ℝ :=
  (sampleMedian (fun i => ((∑ j, A (i, j) : ℕ) : ℝ)) -
    sampleMedian (fun i => -((∑ j, A (i, j) : ℕ) : ℝ))) / 2

/-- Likelihood restricted to an observed set of cells; omitted cells contribute no factor. -/
noncomputable def maskedLikelihood {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (P : Parameters n m K) : ℝ :=
  ∏ c ∈ S, (P.cellLaw c.1 c.2).real {A c}

/-- Joint cell mass with a Boolean structural-zero indicator (`true` means structural). -/
noncomputable def latentMass {n m K : ℕ} (P : Parameters n m K)
    (x : (Fin n × Fin m) × ℕ) (z : Bool) : ℝ :=
  if z then (if x.2 = 0 then (P.zeroProb x.1.1 x.1.2 : ℝ) else 0)
  else (1 - (P.zeroProb x.1.1 x.1.2 : ℝ)) * poissonLik (P.mean x.1.1 x.1.2) x.2

/-- The observed cells and counts, enumerated for the finite-data EM objective `emQ`. -/
noncomputable def emData {n m : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) :
    Fin (Fintype.card S) → (Fin n × Fin m) × ℕ :=
  fun t => let c := ((Fintype.equivFin S).symm t).val; (c, A c)

/-- A generalized EM M-step with library sizes and the other factor block fixed.
The E-step is the posterior used by `emQ`, including zero posterior structural mass at a
positive observation. An attained maximum of the block objective is a sufficient case. -/
noncomputable def emStep {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K) : Prop :=
  Q.offset = P.offset ∧
    (if fixScores then Q.scores = P.scores else Q.loadings = P.loadings) ∧
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData A S) P P ≤
    Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
      latentMass (emData A S) Q P

/-- A regression block fitted by a run of some positive, finite number of generalized EM steps
(the number of steps is part of the witness). -/
noncomputable def regressionEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (fixScores : Bool) (P Q : Parameters n m K) : Prop :=
  ∃ (T : ℕ) (path : ℕ → Parameters n m K), 0 < T ∧ path 0 = P ∧ path T = Q ∧
    ∀ t < T, emStep A S fixScores (path t) (path (t + 1))

/-- Alternate loading/shape and score/shape regression fits, beginning with scores fixed. -/
noncomputable def alternatingEM {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (S : Finset (Fin n × Fin m)) (path : ℕ → Parameters n m K) : Prop :=
  ∀ t, regressionEM A S (decide (t % 2 = 0)) (path t) (path (t + 1))

/-- **ZIPFA model and alternating EM fitting.** Let `A` be an `n × m` array of read counts
(sample `i`, taxon `j`) whose row totals `∑ⱼ A(i, j)` are all positive, and let `P` be ZIPFA
parameters with `K` factors: sample scores `U` (`n × K`), taxon loadings `V` (`m × K`), a shape
`τ` and library sizes `Nᵢ`, which are the row totals divided by `libraryMedian A`, the median
of the row totals (the average of the two middle totals for an even number of rows). Then that
median is positive, `K` is below both `n` and `m`, `τ` is positive and every `Nᵢ` is positive.
In each cell `(i, j)` the log-rate is `∑ₖ Uᵢₖ Vⱼₖ`, the rate `λᵢⱼ` is its exponential and the
mean is `μᵢⱼ = Nᵢ λᵢⱼ`, so the log-mean is `log Nᵢ` plus the log-rate; the log-odds of a
structural zero is `-τ` times the log-rate, so the structural-zero probability is
`pᵢⱼ = 1 / (1 + λᵢⱼ ^ τ)`; the cell law is the mixture of a point mass at zero with weight `pᵢⱼ`
and the Poisson law of mean `μᵢⱼ` with weight `1 - pᵢⱼ`, and a zero is observed with
probability `pᵢⱼ + (1 - pᵢⱼ) e ^ (-μᵢⱼ)`. The map `x ↦ 1 / (1 + (e ^ x) ^ τ)` is strictly
decreasing. The count law is the product of the cell laws; its mass at `A` is
`∏ᵢⱼ (pᵢⱼ [A(i, j) = 0] + (1 - pᵢⱼ) μᵢⱼ ^ A(i, j) e ^ (-μᵢⱼ) / A(i, j)!)`, where
`[A(i, j) = 0]` is `1` if `A(i, j) = 0` and `0` otherwise, and it equals the masked likelihood
over all cells.

For every cell set `S` and fixed block, parameters with the same library sizes and fixed block
that maximize the block EM objective `emQ` give a generalized EM step. Along every alternating fit
from `P` whose blocks are runs of generalized EM steps, beginning with scores fixed, the library
sizes stay fixed and the masked likelihood over `S` never decreases, lies in `(0, 1]` and
converges to a limit in `[0, 1]`.

Source: T. Xu, R. T. Demmer and G. Li, "Zero-inflated Poisson factor model with application to
microbiome read counts", Biometrics, <https://doi.org/10.1111/biom.13272> (PMC7594114): Section 2.1
and equation (1) for the model and likelihood, and Section 2.2 for the alternating maximization
of the likelihood. The generalized-EM, masked-likelihood form is derived here. -/
theorem_wanted zipfa_model_and_fitting {n m K : ℕ} (A : Fin n × Fin m → ℕ)
    (hA : ∀ i, 0 < ∑ j, A (i, j)) (P : Parameters n m K)
    (hOffset : ∀ i, (P.offset i : ℝ) = ((∑ j, A (i, j) : ℕ) : ℝ) / libraryMedian A) :
    0 < libraryMedian A ∧
    K < min n m ∧ 0 < P.shape ∧
    (∀ i, 0 < (P.offset i : ℝ) ∧ exp (log (P.offset i : ℝ)) = P.offset i) ∧
    (∀ i j,
      log (exp (P.logRate i j)) = ∑ k, P.scores i k * P.loadings j k ∧
      log (P.mean i j : ℝ) = log (P.offset i : ℝ) + P.logRate i j ∧
      log ((P.zeroProb i j : ℝ) / (1 - (P.zeroProb i j : ℝ))) =
        -(P.shape * P.logRate i j) ∧
      (P.zeroProb i j : ℝ) = 1 / (1 + exp (P.logRate i j) ^ P.shape) ∧
      (P.cellLaw i j).map (Nat.cast : ℕ → ℝ) =
        ENNReal.ofReal (P.zeroProb i j : ℝ) • Measure.dirac (0 : ℝ) +
        ENNReal.ofReal (1 - (P.zeroProb i j : ℝ)) •
          (poissonProbMeasure (P.mean i j) : Measure ℝ) ∧
      (P.cellLaw i j).real {0} = (P.zeroProb i j : ℝ) +
        (1 - (P.zeroProb i j : ℝ)) * exp (-(P.mean i j : ℝ))) ∧
    StrictAnti (fun x : ℝ => 1 / (1 + exp x ^ P.shape)) ∧
    P.countLaw = Measure.pi (fun c : Fin n × Fin m => P.cellLaw c.1 c.2) ∧
    P.countLaw.real {A} = ∏ c : Fin n × Fin m,
      ((if A c = 0 then (P.zeroProb c.1 c.2 : ℝ) else 0) +
        (1 - (P.zeroProb c.1 c.2 : ℝ)) *
          ((P.mean c.1 c.2 : ℝ) ^ A c * exp (-(P.mean c.1 c.2 : ℝ)) / (A c).factorial)) ∧
    maskedLikelihood A Finset.univ P = P.countLaw.real {A} ∧
    (∀ (S : Finset (Fin n × Fin m)) (fixScores : Bool) (Q : Parameters n m K),
      Q.offset = P.offset →
      (if fixScores then Q.scores = P.scores else Q.loadings = P.loadings) →
      (∀ R : Parameters n m K, R.offset = P.offset →
        (if fixScores then R.scores = P.scores else R.loadings = P.loadings) →
        Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
          latentMass (emData A S) R P ≤
        Cslib.MachineLearning.LatentVariable.ExpectationMaximization.emQ
          latentMass (emData A S) Q P) → emStep A S fixScores P Q) ∧
    (∀ (S : Finset (Fin n × Fin m)) (path : ℕ → Parameters n m K),
      path 0 = P → alternatingEM A S path →
        (∀ t, (path t).offset = P.offset) ∧
        Monotone (fun t => maskedLikelihood A S (path t)) ∧
        (∀ t, 0 < maskedLikelihood A S (path t) ∧ maskedLikelihood A S (path t) ≤ 1) ∧
        ∃ L ∈ Set.Icc (0 : ℝ) 1,
          Tendsto (fun t => maskedLikelihood A S (path t)) atTop (𝓝 L))

end WantedExt.Biology.Omics.ZIPFAWanted
