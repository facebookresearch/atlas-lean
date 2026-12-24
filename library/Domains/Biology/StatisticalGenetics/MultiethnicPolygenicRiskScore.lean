/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import CSLibExt.MachineLearning.Regression.LeastSquares

/-! # Multi-ethnic pruning-and-thresholding polygenic risk scores -/

namespace WantedExt.Biology.MultiethnicPolygenicRiskScoreWanted

open scoped BigOperators

@[expose] public section

/-- One population, two populations, or two populations together with the first PC. -/
inductive ScoreModel where
  | one (population : Fin 2)
  | two
  | ancestry

/-- The number of fitted score or ancestry components. -/
abbrev ScoreModel.components : ScoreModel → ℕ
  | .one _ => 1
  | .two => 2
  | .ancestry => 3

/-- Greedy LD-clumping. Sort the supplied list of SNPs by increasing GWAS $p$-value, keeping the
list order between equal $p$-values, and scan it in that order, starting from no kept SNP: SNP
$i$ is kept when $r^2_{ji} \le r^2_{\mathrm{LD}}$ for every SNP $j$ kept before it, and is
discarded otherwise. Here $r^2_{ji}$ is the squared LD between SNPs $j$ and $i$ in the training
population and $r^2_{\mathrm{LD}}$ is the clumping threshold. The result is the set of kept SNPs;
a SNP absent from the list is never kept. -/
noncomputable def ldClump {M : ℕ} (pValue : Fin M → ℝ)
    (ldSq : Fin M → Fin M → ℝ) (r2LD : ℝ)
    (tieOrder : List (Fin M)) : Finset (Fin M) := by
  classical
  exact (tieOrder.mergeSort (fun i j => pValue i ≤ pValue j)).foldl
    (fun retained i =>
      if ∀ j ∈ retained, ldSq j i ≤ r2LD then insert i retained else retained) ∅

/-- Lee et al. (2012) conversion of an observed-scale prediction $R^2_o$ to the liability scale
under case-control ascertainment, for a population prevalence $K$, a sample case proportion $P$
and a liability threshold $t$; the threshold is a separate argument, meant to satisfy
$\Phi(t) = 1 - K$ with $\Phi$ the standard normal distribution function. Put $z = \varphi(t)$,
the standard normal density at $t$, $C = K^2(1-K)^2 / (P(1-P)z^2)$ and
$a = z(P-K) / (K(1-K))$. The value is $R^2_l = C R^2_o / (1 + C a (a - t) R^2_o)$. Real division
is totalized ($x / 0 = 0$); this definition does not assert a Gaussian-model theorem. -/
noncomputable def liabilityRSquared (K P t observed : ℝ) : ℝ :=
  let z := ProbabilityTheory.gaussianPDFReal 0 1 t
  let C := K ^ 2 * (1 - K) ^ 2 / (P * (1 - P) * z ^ 2)
  let a := z * (P - K) / (K * (1 - K))
  C * observed / (1 + C * a * (a - t) * observed)

/-- Phenotype data of $n$ individuals: either real quantitative observations, or case-control
status (case or control for each individual) together with a population prevalence $K$, a
sample case proportion $P$ and a liability threshold $t$ such that $0 < K < 1$, $0 < P < 1$ and
$\Phi(t) = 1 - K$, with $\Phi$ the standard normal distribution function. When $n \ge 1$, $P$ is
the number of cases divided by $n$. -/
inductive Phenotype (n : ℕ) where
  | quantitative (values : Fin n → ℝ)
  | binary (status : Fin n → Bool) (K P t : ℝ)
      (hK : 0 < K ∧ K < 1) (hP : 0 < P ∧ P < 1)
      (hthreshold : ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) t = 1 - K)
      (hcaseProportion : n ≠ 0 → P = (∑ i, ((status i).toNat : ℝ)) / (n : ℝ))

/-- The numerical observations of a phenotype, used to regress it on the component scores: the
quantitative observations themselves, or $1$ for each case and $0$ for each control. -/
def Phenotype.values {n : ℕ} : Phenotype n → Fin n → ℝ
  | .quantitative y => y
  | .binary y _ _ _ _ _ _ _ => fun i => (y i).toNat

/-- Centered sample squared correlation of a phenotype $y_1, \dots, y_n$ with predictions
$z_1, \dots, z_n$. With sample means $\bar y$ and $\bar z$, $S_{yy} = \sum_i (y_i - \bar y)^2$,
$S_{zz} = \sum_i (z_i - \bar z)^2$ and $S_{yz} = \sum_i (y_i - \bar y)(z_i - \bar z)$, the value
is `none` when $n = 0$ or $S_{yy} = 0$; otherwise it is $0$ when $S_{zz} = 0$ (constant
predictions) and $S_{yz}^2 / (S_{yy} S_{zz})$ when $S_{zz} \ne 0$. -/
noncomputable def sampleRSquared {n : ℕ} (y z : Fin n → ℝ) : Option ℝ := by
  classical
  let yMean := (∑ i, y i) / (n : ℝ)
  let zMean := (∑ i, z i) / (n : ℝ)
  let yy := ∑ i, (y i - yMean) ^ 2
  let zz := ∑ i, (z i - zMean) ^ 2
  let yz := ∑ i, (y i - yMean) * (z i - zMean)
  exact if n = 0 ∨ yy = 0 then none
    else if zz = 0 then some 0 else some (yz ^ 2 / (yy * zz))

/-- The design columns of a score model, from the two single-population scores $S_1, S_2$ and the
first principal component $\mathrm{PC}_1$ (each a function of the individual): the single column
$S_i$ for the one-population model of population $i \in \{1, 2\}$; the columns $S_1, S_2$ for the
two-population model; and the columns $S_1, S_2, \mathrm{PC}_1$ for the model with ancestry. -/
def componentScores {Individual : Type*} (single : Fin 2 → Individual → ℝ)
    (pc1 : Individual → ℝ) (model : ScoreModel) :
    Fin model.components → Individual → ℝ :=
  match model with
  | .one population => ![single population]
  | .two => ![single 0, single 1]
  | .ancestry => ![single 0, single 1, pc1]

/-- Centered residual sum of squares of the regression of the phenotype values on the component
scores over a set $R$ of target-validation individuals. For weights $\alpha_j$ it is
$\sum_{i \in R} \bigl((y_i - \bar y_R) - \sum_j \alpha_j (x_{ij} - \bar x_{jR})\bigr)^2$, where
$y_i$ is the phenotype value of individual $i$, $x_{ij}$ its $j$-th component score, and
$\bar y_R$ and $\bar x_{jR}$ are the means over $R$. -/
noncomputable def regressionLoss {Individual : Type*} {n : ℕ}
    (single : Fin 2 → Individual → ℝ) (pc1 : Individual → ℝ)
    (targetValidation : Fin n → Individual) (trait : Phenotype n)
    (model : ScoreModel) (rows : Finset (Fin n))
    (α : Fin model.components → ℝ) : ℝ :=
  let yMean := (∑ i ∈ rows, trait.values i) / (rows.card : ℝ)
  let xMean := fun j =>
    (∑ i ∈ rows, componentScores single pc1 model j (targetValidation i)) / (rows.card : ℝ)
  ∑ i ∈ rows,
    ((trait.values i - yMean) - ∑ j, α j *
      (componentScores single pc1 model j (targetValidation i) - xMean j)) ^ 2

/-- The data produced by the multi-ethnic PRS construction for $M$ SNPs, $n$ validation
individuals and $k$ folds, with no constraint between its fields: for each of the two training
populations, the selected SNP set and the single-population score; for each score model, the
fitted weights, the combined score, the adjusted $R^2$ (possibly undefined), the weights refitted
for each fold, the held-out prediction for each validation individual and the cross-validated
$R^2$ (possibly undefined). -/
structure PRSMethod (Individual : Type*) (M n k : ℕ) where
  selected : Fin 2 → Finset (Fin M)
  single : Fin 2 → Individual → ℝ
  weights : (model : ScoreModel) → Fin model.components → ℝ
  score : ScoreModel → Individual → ℝ
  adjustedRSquared : ScoreModel → Option ℝ
  foldWeights : (model : ScoreModel) → Fin k → Fin model.components → ℝ
  heldOutPrediction : ScoreModel → Fin n → ℝ
  crossValidatedRSquared : ScoreModel → Option ℝ

end

private theorem exists_isMinOn_regressionLoss {Individual : Type*} {n : ℕ}
    (single : Fin 2 → Individual → ℝ) (pc1 : Individual → ℝ)
    (targetValidation : Fin n → Individual) (trait : Phenotype n)
    (model : ScoreModel) (rows : Finset (Fin n)) :
    ∃ α, IsMinOn (regressionLoss single pc1 targetValidation trait model rows) Set.univ α := by
  let yMean := (∑ i ∈ rows, trait.values i) / (rows.card : ℝ)
  let x (i : Fin n) (j : Fin model.components) :=
    componentScores single pc1 model j (targetValidation i)
  let xMean (j : Fin model.components) := (∑ i ∈ rows, x i j) / (rows.card : ℝ)
  let X : Matrix (Fin n) (Fin model.components) ℝ :=
    fun i j => if i ∈ rows then x i j - xMean j else 0
  let y (i : Fin n) := if i ∈ rows then trait.values i - yMean else 0
  have hLoss (α : Fin model.components → ℝ) :
      regressionLoss single pc1 targetValidation trait model rows α =
        Cslib.MachineLearning.LeastSquares.rss X y α := by
    rw [Cslib.MachineLearning.LeastSquares.rss_eq_sum, regressionLoss]
    refine (Finset.sum_congr rfl ?_).trans (Finset.sum_subset (Finset.subset_univ rows) ?_)
    · intro i hi
      simp [X, y, hi, Matrix.mulVec, dotProduct, mul_comm, yMean, xMean, x]
    · intro i _ hi
      simp [X, y, hi, Matrix.mulVec, dotProduct]
  obtain ⟨α, hα⟩ := Cslib.MachineLearning.LeastSquares.exists_rss_le X y
  refine ⟨α, fun β _ => ?_⟩
  simpa only [Set.mem_ofPred_eq, hLoss] using hα β

/-- **Multi-ethnic pruning-and-thresholding polygenic risk scoring.** Construct the
population-specific scores from marginal GWAS estimates after LD-clumping at `r2LD`
and p-value thresholding at `pT`. Combine two scores with regression-fitted real weights,
optionally adding a weighted first ancestry PC. Fit on `targetValidation`, and provide
both adjusted R-squared with `p = 1, 2, 3` components and cross-validation that refits
weights without the held-out fold. Binary-trait accuracy uses the Lee et al. (2012)
conversion `R²_l = C R²_o / (1 + C a(a - t) R²_o)`, where
`C = K²(1 - K)² / (P(1 - P)φ(t)²)`, `a = φ(t)(P - K)/(K(1 - K))`,
`0 < K < 1`, `0 < P < 1`, and `Φ(t) = 1 - K`. The binary constructor binds
these parameters and requires `P` to be the observed case proportion for `n ≠ 0`.
Conversion precedes the adjusted-R² correction; the source's "liability-scale adjusted R²" does
not fix this order.

`M` and `n` are the stated SNP count and validation sample size. `tieOrder` enumerates
the SNPs once; p-value sorting supplies the usual greedy clumping priority.
Cross-validation is reported when every fold has training and held-out observations.
Predictions use each fold's training phenotype mean and centered component scores.
Its reported accuracy is squared correlation pooled over all held-out predictions,
with `some 0` for constant predictions and a nonconstant phenotype.
This pooled, unadjusted accuracy is not the source's cross-validation metric, which evaluates
adjusted R² on each left-out fold and averages it over the folds.
No rank assumption or constraint on the mixing weights is imposed.
Empty or constant phenotype data and adjusted R-squared with `n ≤ p + 1`
are represented by `none`. Constant scores, including empty SNP selections, have
observed accuracy zero when the phenotype is nonconstant.

Source: C. Márquez-Luna, P.-R. Loh, A. L. Price et al., "Multiethnic polygenic risk
scores improve risk prediction in diverse populations", Genetic Epidemiology 41
(2017), 811–823, https://doi.org/10.1002/gepi.22083, Materials and Methods,
"Polygenic risk score using one training population", "Polygenic risk score using
two training populations", "Polygenic risk score using one or two training
populations and genetic ancestry", and "Assessment of methods".
Liability conversion: S. H. Lee, M. E. Goddard, N. R. Wray and P. M. Visscher,
"A better coefficient of determination for genetic profile analysis",
Genetic Epidemiology 36 (2012), 214–224, https://doi.org/10.1002/gepi.21614. -/
public noncomputable def multiethnic_prs {Individual : Type*} (M n k : ℕ)
    (effect pValue : Fin 2 → Fin M → ℝ)
    (ldSq : Fin 2 → Fin M → Fin M → ℝ) (r2LD pT : Fin 2 → ℝ)
    (tieOrder : Fin 2 → List (Fin M))
    (horder : ∀ population, (tieOrder population).Nodup ∧
      (tieOrder population).toFinset = Finset.univ)
    (genotype : Individual → Fin M → ℝ) (pc1 : Individual → ℝ)
    (targetValidation : Fin n → Individual) (trait : Phenotype n)
    (fold : Fin n → Fin k) :
    {result : PRSMethod Individual M n k //
      (∀ population, ∀ i,
        i ∈ result.selected population ↔
          i ∈ ldClump (pValue population) (ldSq population) (r2LD population)
            (tieOrder population) ∧ pValue population i ≤ pT population) ∧
      (∀ population x, result.single population x =
        ∑ i ∈ result.selected population, effect population i * genotype x i) ∧
      (∀ population x, result.score (.one population) x =
        result.single population x) ∧
      (∀ x, result.score .two x =
        result.weights .two 0 * result.single 0 x +
          result.weights .two 1 * result.single 1 x) ∧
      (∀ x, result.score .ancestry x =
        result.weights .ancestry 0 * result.single 0 x +
          result.weights .ancestry 1 * result.single 1 x +
          result.weights .ancestry 2 * pc1 x) ∧
      (∀ model, IsMinOn
        (regressionLoss result.single pc1 targetValidation trait model Finset.univ)
        Set.univ (result.weights model)) ∧
      (∀ model, result.adjustedRSquared model =
        if model.components + 1 < n then
          ((sampleRSquared trait.values
            (fun i => result.score model (targetValidation i))).map
              (fun observed => match trait with
                | .quantitative _ => observed
                | .binary _ K P t _ _ _ _ => liabilityRSquared K P t observed)).map
            (fun r => r - (1 - r) * (model.components : ℝ) /
              ((n : ℝ) - (model.components : ℝ) - 1))
        else none) ∧
      (∀ model f, IsMinOn
        (regressionLoss result.single pc1 targetValidation trait model
          (Finset.univ.filter (fun i => fold i ≠ f)))
        Set.univ (result.foldWeights model f)) ∧
      (∀ model i, result.heldOutPrediction model i =
        let rows := Finset.univ.filter (fun l => fold l ≠ fold i)
        let yMean := (∑ l ∈ rows, trait.values l) / (rows.card : ℝ)
        let xMean := fun j =>
          (∑ l ∈ rows, componentScores result.single pc1 model j (targetValidation l)) /
            (rows.card : ℝ)
        yMean + ∑ j, result.foldWeights model (fold i) j *
          (componentScores result.single pc1 model j (targetValidation i) - xMean j)) ∧
      (∀ model, result.crossValidatedRSquared model =
        if ∀ f, (∃ i, fold i = f) ∧ (∃ i, fold i ≠ f) then
          (sampleRSquared trait.values (result.heldOutPrediction model)).map
            (fun observed => match trait with
              | .quantitative _ => observed
              | .binary _ K P t _ _ _ _ => liabilityRSquared K P t observed)
        else none)} := by
  classical
  let selected (population : Fin 2) :=
    ldClump (pValue population) (ldSq population) (r2LD population) (tieOrder population) ∩
      ((tieOrder population).toFinset.filter fun i => pValue population i ≤ pT population)
  let single (population : Fin 2) (x : Individual) :=
    ∑ i ∈ selected population, effect population i * genotype x i
  let fit (model : ScoreModel) (rows : Finset (Fin n)) :
      {α // IsMinOn (regressionLoss single pc1 targetValidation trait model rows) Set.univ α} :=
    let h := exists_isMinOn_regressionLoss single pc1 targetValidation trait model rows
    ⟨h.choose, h.choose_spec⟩
  let weights (model : ScoreModel) := (fit model Finset.univ).val
  let score (model : ScoreModel) (x : Individual) :=
    match model with
    | .one population => single population x
    | .two => weights .two 0 * single 0 x + weights .two 1 * single 1 x
    | .ancestry => weights .ancestry 0 * single 0 x + weights .ancestry 1 * single 1 x +
        weights .ancestry 2 * pc1 x
  let trainingRows (f : Fin k) := Finset.univ.filter (fun i => fold i ≠ f)
  let foldWeights (model : ScoreModel) (f : Fin k) := (fit model (trainingRows f)).val
  let heldOutPrediction (model : ScoreModel) (i : Fin n) :=
    let rows := trainingRows (fold i)
    let yMean := (∑ l ∈ rows, trait.values l) / (rows.card : ℝ)
    let xMean (j : Fin model.components) :=
      (∑ l ∈ rows, componentScores single pc1 model j (targetValidation l)) / (rows.card : ℝ)
    yMean + ∑ j, foldWeights model (fold i) j *
      (componentScores single pc1 model j (targetValidation i) - xMean j)
  let onAccuracyScale (observed : ℝ) :=
    match trait with
    | .quantitative _ => observed
    | .binary _ K P t _ _ _ _ => liabilityRSquared K P t observed
  refine ⟨{
    selected := selected
    single := single
    weights := weights
    score := score
    adjustedRSquared := fun model =>
      if model.components + 1 < n then
        ((sampleRSquared trait.values (fun i => score model (targetValidation i))).map
          onAccuracyScale).map
          (fun r => r - (1 - r) * (model.components : ℝ) /
            ((n : ℝ) - (model.components : ℝ) - 1))
      else none
    foldWeights := foldWeights
    heldOutPrediction := heldOutPrediction
    crossValidatedRSquared := fun model =>
      if ∀ f, (∃ i, fold i = f) ∧ (∃ i, fold i ≠ f) then
        (sampleRSquared trait.values (heldOutPrediction model)).map onAccuracyScale
      else none
  }, ?_⟩
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
    fun model => (fit model Finset.univ).property, fun _ => rfl,
    fun model f => (fit model (trainingRows f)).property, fun _ _ => rfl, fun _ => rfl⟩
  intro population i
  simp [selected, (horder population).2]

end WantedExt.Biology.MultiethnicPolygenicRiskScoreWanted
