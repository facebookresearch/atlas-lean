/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.MultiContextExpression
public import Domains.Biology.StatisticalGenetics.MultiXcan
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.ElasticNet
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-context expression prediction

For a single gene, recombine two fitted genetic scores by ordinary least squares against
each observed expression column. The resulting affine predictor uses one SNP weight vector.
-/

@[expose] public noncomputable section

open Matrix Finset
open Cslib.MachineLearning.LeastSquares
open MathlibExt.Probability.FiniteProbability (designMatrix)
open MathlibExt.Probability.Statistics.ElasticNet
open MathlibExt.Probability.Statistics.LinearModel (olsEstimator)
open WantedExt.Biology.MultiContextExpressionWanted
open scoped NNReal

namespace Domains.Biology.StatisticalGenetics.MultiContextPredictor

variable {n m c : ℕ}

/-- A genetic score has an intercept and one slope per cis SNP. -/
abbrev Fit (m : ℕ) := ℝ × (Fin m → ℝ)

/-- The recombination design has columns one, the fitted shared genetic score, and the
fitted specific score for the context in question. -/
def design (G : Matrix (Fin n) (Fin m) ℝ) (b g : Fit m) : Matrix (Fin n) (Fin 3) ℝ :=
  Matrix.of fun i ↦ ![1, linearScore b (G i), linearScore g (G i)]

/-- The full score has the regression intercept plus both weighted component intercepts,
and the linear combination of the two SNP weight vectors using the same fitted slopes. -/
def combine (b g : Fit m) (w : Fin 3 → ℝ) : Fit m :=
  (w 0 + w 1 * b.1 + w 2 * g.1, w 1 • b.2 + w 2 • g.2)

/-- For all component fits, recombination coefficients and genotype rows, evaluating the
combined affine score equals recombining the two scores. The same SNP weights can be used
against any vector `z` of single-SNP summary statistics, without the intercept. -/
theorem full_formula (b g : Fit m) (w : Fin 3 → ℝ) (x z : Fin m → ℝ) :
    linearScore (combine b g w) x = w 0 + w 1 * linearScore b x + w 2 * linearScore g x ∧
    (combine b g w).2 ⬝ᵥ z = w 1 * (b.2 ⬝ᵥ z) + w 2 * (g.2 ⬝ᵥ z) := by
  constructor
  · simp only [linearScore, combine, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  · simp only [combine, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- The combined predictor agrees on every training row with multiplication by the
three-column design, including when the columns are linearly dependent. -/
theorem fitted_values (G : Matrix (Fin n) (Fin m) ℝ) (b g : Fit m) (w : Fin 3 → ℝ) :
    design G b g *ᵥ w = fun i ↦ linearScore (combine b g w) (G i) := by
  funext i
  rw [(full_formula b g w (G i) 0).1]
  simp [design, mulVec, dotProduct, Fin.sum_univ_succ]
  ring

/-- For any component scores, the recombination admits an ordinary least-squares fit.
If the Gram matrix is invertible, the linked estimator `olsEstimator` is the unique fit. -/
theorem recombination (G : Matrix (Fin n) (Fin m) ℝ) (b g : Fit m) (y : Fin n → ℝ) :
    let X := design G b g
    (rssMinimizers X y).Nonempty ∧
      (IsUnit (Xᵀ * X).det → rssMinimizers X y = {olsEstimator X y}) := by
  intro X
  exact ⟨exists_rss_le X y, (MultiXcan.marginalEstimate X y).2.1⟩

/-- A cross-validation scheme for one component. Each row is held out exactly once.
The first coordinate of a tuning pair is the penalty strength, and the second is the
fraction of the penalty assigned to the absolute values of the slopes. -/
structure Tuning (n : ℕ) where
  /-- Sets of held-out individuals. -/
  folds : Finset (Finset (Fin n))
  /-- The validation sets partition the rows. -/
  partition : ∀ i, ∃! H, H ∈ folds ∧ i ∈ H
  /-- Each fit has both training and validation observations. -/
  valid : ∀ H ∈ folds, H.Nonempty ∧ Hᶜ.Nonempty
  /-- Candidate pairs `(λ, α)`. -/
  grid : Finset (ℝ × ℝ)
  /-- There is at least one candidate. -/
  candidates : grid.Nonempty
  /-- Penalty strengths are nonnegative and fractions lie between zero and one. -/
  bounds : ∀ p ∈ grid, 0 ≤ p.1 ∧ p.2 ∈ Set.Icc (0 : ℝ) 1

variable (G : Matrix (Fin n) (Fin m) ℝ)

/-- Elastic-net loss on the rows outside a validation fold `H`. The intercept is not
penalized. Both the design and response use the same enumeration of the training rows. -/
def foldLoss (y : Fin n → ℝ) (H : Finset (Fin n)) (p : ℝ × ℝ) : Fit m → ℝ :=
  let e := Hᶜ.orderEmbOfFin rfl
  elasticNetObjective (G.submatrix e id) (y ∘ e) p.1 p.2

/-- An elastic-net fit selected by held-out squared error. For every candidate pair,
train on each validation set's complement and sum the squared errors on the held-out
rows. Choose any minimizing candidate and refit on all rows. Fits need not be unique. -/
def CrossValidated (y : Fin n → ℝ) (s : Tuning n) (b : Fit m) : Prop :=
  ∃ (f : s.grid → s.folds → Fit m) (p : s.grid),
    (∀ a H, IsMinOn (foldLoss G y H.val a.val) Set.univ (f a H)) ∧
    IsMinOn (fun a ↦ ∑ H : s.folds, ∑ i ∈ H.val, (y i - linearScore (f a H) (G i)) ^ 2)
      Set.univ p ∧
    IsMinOn (elasticNetObjective G y p.val.1 p.val.2) Set.univ b

/-- When every candidate has positive strength and a positive quadratic share, a
cross-validated fit exists for every nonempty sample, regardless of the rank of `G`. -/
theorem exists_crossValidated (hn : 0 < n) (y : Fin n → ℝ) (s : Tuning n)
    (hs : ∀ p ∈ s.grid, 0 < p.1 ∧ p.2 < 1) : ∃ b, CrossValidated G y s b := by
  classical
  have grid : Nonempty s.grid := s.candidates.to_subtype
  have fit (p : s.grid) (H : s.folds) :
      ∃ b, IsMinOn (foldLoss G y H.val p.val) Set.univ b := by
    have ht := card_pos.mpr (s.valid _ H.property).2
    exact (existsUnique_isMinOn_elasticNetObjective ht _ _ (hs _ p.property).1
      ⟨(s.bounds _ p.property).2.1, (hs _ p.property).2⟩).exists
  choose f hf using fit
  obtain ⟨p, _, hp⟩ := exists_min_image univ
    (fun a : s.grid ↦ ∑ H : s.folds, ∑ i ∈ H.val, (y i - linearScore (f a H) (G i)) ^ 2)
    univ_nonempty
  obtain ⟨b, hb, _⟩ := existsUnique_isMinOn_elasticNetObjective hn G y (hs _ p.property).1
    ⟨(s.bounds _ p.property).2.1, (hs _ p.property).2⟩
  exact ⟨b, f, p, hf, isMinOn_iff.mpr fun a _ ↦ hp a (mem_univ _), hb⟩

/-- **Full multi-context expression predictor from shared and specific genetic components.**
For one gene, `G` contains the cis genotypes and `E` is the complete expression array after
covariate adjustment and standardization in each context. Fit one shared elastic net `b` to
individual means and one `g j` to deviations in each context `j`, all by cross-validation.
In each context, regress its original expression column on an intercept and the two fitted
scores by ordinary least squares. The three recombination coefficients `w j` are ordered
intercept, shared, specific. The full affine score is `combine b (g j) (w j)`.

The two training targets are orthogonal on the complete array. This does not assert
orthogonality after prediction. In the model of `between_within_decomposition`, the
specific target carries the deviation $\gamma_j-\bar\gamma$ from the mean genetic effect,
not the absolute effect for that context. For a new row `x`, `full_formula` gives the SNP
weights $w_1\hat\beta+w_2\hat\gamma_j$ for a single-context summary-statistic test.

Source: [M. Thompson, M. G. Gordon, A. Lu, A. Tandon, E. Halperin, A. Gusev, C. J. Ye,
B. Balliu and N. Zaitlen, *Multi-context genetic modeling of transcriptional regulation
resolves novel disease loci*][thompson2022multicontext], Nature Communications 13 (2022),
5704, Methods, *A formal description of CONTENT*, Equations (6) to (10), and *Controlling
the false discovery rate across contexts*, <https://doi.org/10.1038/s41467-022-33212-0>
(PMC9519579) (not read; unverified). -/
def Trained (E : Fin n × Fin c → ℝ) (s : Tuning n) (t : Fin c → Tuning n)
    (b : Fit m) (g : Fin c → Fit m) (w : Fin c → Fin 3 → ℝ) : Prop :=
  CrossValidated G (shared E) s b ∧
  ∀ j, CrossValidated G (fun i ↦ specific E (i, j)) (t j) (g j) ∧
    w j ∈ rssMinimizers (design G b (g j)) (fun i ↦ E (i, j))

/-- For any complete input with at least one row, the training procedure has a solution if
all candidate penalties have positive strength and a positive quadratic share. There is no
rank assumption on the two predictors or the genotype matrix. -/
theorem exists_trained (hn : 0 < n) (E : Fin n × Fin c → ℝ) (s : Tuning n)
    (t : Fin c → Tuning n) (hs : ∀ p ∈ s.grid, 0 < p.1 ∧ p.2 < 1)
    (ht : ∀ j, ∀ p ∈ (t j).grid, 0 < p.1 ∧ p.2 < 1) :
    ∃ b g w, Trained G E s t b g w := by
  obtain ⟨b, hb⟩ := exists_crossValidated G hn (shared E) s hs
  choose g hg using fun j ↦ exists_crossValidated G hn (fun i ↦ specific E (i, j)) (t j) (ht j)
  choose w hw using fun j ↦ exists_rss_le (design G b (g j)) (fun i ↦ E (i, j))
  exact ⟨b, g, w, hb, fun j ↦ ⟨hg j, hw j⟩⟩

/-- For a standardized complete array with nonempty rows and contexts, the shared and
specific targets are orthogonal. In every context of any trained predictor, the combined
score minimizes the recombination residual sum of squares, its SNP weights are the fitted
linear combination, and an invertible Gram matrix gives the usual OLS coefficients. -/
theorem trained_predictor [NeZero n] [NeZero c] (E : Fin n × Fin c → ℝ)
    (hc : ∀ j, (∑ i, E (i, j)) / (n : ℝ) = 0)
    (hv : ∀ j, (∑ i, E (i, j) ^ 2) / (n : ℝ) = 1)
    {s : Tuning n} {t : Fin c → Tuning n} {b : Fit m} {g : Fin c → Fit m}
    {w : Fin c → Fin 3 → ℝ} (h : Trained G E s t b g w) :
    (fun p : Fin n × Fin c ↦ shared E p.1) ⬝ᵥ specific E = 0 ∧
    ∀ j,
      let X := design G b (g j)
      let y := fun i ↦ E (i, j)
      let a := combine b (g j) (w j)
      a.2 = w j 1 • b.2 + w j 2 • (g j).2 ∧
      (∀ u, ∑ i, (y i - linearScore a (G i)) ^ 2 ≤ rss X y u) ∧
      (IsUnit (Xᵀ * X).det → w j = olsEstimator X y) := by
  have hd := between_within_decomposition.{0, 0, 0, 0} E (by simpa using hc) (by simpa using hv)
  refine ⟨hd.2.2.2.2.1, fun j ↦ ?_⟩
  intro X y a
  have hw : w j ∈ rssMinimizers X y := (h.2 j).2
  refine ⟨rfl, fun u ↦ ?_, fun hinv ↦ ?_⟩
  · have hle := hw u
    rw [rss_eq_sum X y (w j), show X *ᵥ w j = _ from fitted_values G b (g j) (w j)] at hle
    exact hle
  · rw [(recombination G b (g j) y).2 hinv] at hw
    exact hw

section Heritability

variable {ι : Type*} [Fintype ι]

-- The variance is a free positive parameter in each of the two nested regressions.
private lemma twice_log (X : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) (b : ι → ℝ)
    (v : ℝ≥0) (hv : 0 < (v : ℝ)) :
    2 * Real.log (gaussLikelihood X y v b) =
      -(n : ℝ) * (Real.log (2 * Real.pi) + Real.log v) - rss X y b / v := by
  have hp : 0 < 2 * Real.pi * v := by positivity
  rw [gaussLikelihood_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow, Real.log_inv, Real.log_sqrt hp.le, Real.log_mul (by positivity) hv.ne',
    Real.log_exp]
  ring

/-- Twice the Gaussian log-likelihood values at arbitrary regression coefficients and
positive common error variance, for fixed design `X` and response `y`. -/
def logValues (X : Matrix (Fin n) ι ℝ) (y : Fin n → ℝ) : Set ℝ :=
  {l | ∃ (b : ι → ℝ) (v : ℝ≥0), 0 < (v : ℝ) ∧ l = 2 * Real.log (gaussLikelihood X y v b)}

-- At a least-squares fit with positive residual sum of squares, the maximizing variance
-- is the residual sum of squares divided by the number of rows.
private lemma profiled {X : Matrix (Fin n) ι ℝ} {y : Fin n → ℝ} {b : ι → ℝ}
    (hn : 0 < n) (hb : b ∈ rssMinimizers X y) (hr : 0 < rss X y b) :
    IsGreatest (logValues X y)
      (-(n : ℝ) * (Real.log (2 * Real.pi) + Real.log (rss X y b / n) + 1)) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp := div_pos hr h
  constructor
  · refine ⟨b, NNReal.mk _ hp.le, hp, ?_⟩
    rw [twice_log X y b (NNReal.mk _ hp.le) hp, NNReal.coe_mk]
    field_simp
    ring
  · rintro _ ⟨a, v, hv, rfl⟩
    rw [twice_log _ _ _ _ hv]
    have bound := Real.log_le_sub_one_of_pos (div_pos hp hv)
    rw [Real.log_div hp.ne' hv.ne'] at bound
    have scaled := mul_le_mul_of_nonneg_left bound h.le
    rw [mul_sub (n : ℝ) (_ / (v : ℝ)) 1, ← mul_div_assoc, mul_div_cancel₀ _ h.ne'] at scaled
    linarith only [scaled, div_le_div_of_nonneg_right (hb a) hv.le]

/-- Against an intercept-only null, for a nonempty sample and positive minimized residual
sums of squares in both models, twice the maximized Gaussian log-likelihood difference
is `n` times the log of the null-to-alternative RSS ratio. The error variance is fitted
separately under each model. This is a statistic identity, not a distributional claim. -/
theorem likelihood_ratio {X : Matrix (Fin n) ι ℝ} {y : Fin n → ℝ}
    {a : Unit → ℝ} {b : ι → ℝ} (hn : 0 < n)
    (ha : a ∈ rssMinimizers MultiXcan.interceptDesign y) (hb : b ∈ rssMinimizers X y)
    (h₀ : 0 < rss MultiXcan.interceptDesign y a) (h₁ : 0 < rss X y b) :
    ∃ l₀ l₁, IsGreatest (logValues MultiXcan.interceptDesign y) l₀ ∧
      IsGreatest (logValues X y) l₁ ∧
      l₁ - l₀ = n * Real.log (rss MultiXcan.interceptDesign y a / rss X y b) := by
  refine ⟨_, _, profiled hn ha h₀, profiled hn hb h₁, ?_⟩
  have h : (n : ℝ) ≠ 0 := by positivity
  rw [Real.log_div h₀.ne' h₁.ne', Real.log_div h₁.ne' h, Real.log_div h₀.ne' h]
  ring

/-- Likelihood-ratio decision for `d` predictor columns in addition to the intercept.
`critical d` is a supplied nominal chi-square cutoff with `d` degrees of freedom. The test
requires positive residual sums of squares for both fitted regressions. -/
def passes (critical : ℕ → ℝ) (d : ℕ) (X : Matrix (Fin n) (Fin (d + 1)) ℝ)
    (y : Fin n → ℝ) : Prop :=
  ∃ a ∈ rssMinimizers MultiXcan.interceptDesign y, ∃ b ∈ rssMinimizers X y,
    0 < rss MultiXcan.interceptDesign y a ∧ 0 < rss X y b ∧
    critical d < n * Real.log (rss MultiXcan.interceptDesign y a / rss X y b)

/-- **Heritability calls for the shared, specific and full predictors.** For fitted shared
and specific scores `b` and `g`, test each component against an intercept using its own
response and one predictor. Test the full expression column against an intercept using
both scores. The degrees of freedom, one and two respectively, are nominal. No claim of
calibration after fitting, or of control across genes and contexts, is made here.

Source: [M. Thompson et al., *Multi-context genetic modeling of transcriptional regulation
resolves novel disease loci*][thompson2022multicontext], Nature Communications 13 (2022),
5704, Methods, *A formal description of CONTENT*, Equations (6) to (10), and *Controlling
the false discovery rate across contexts*, <https://doi.org/10.1038/s41467-022-33212-0>
(PMC9519579) (not read; unverified). -/
def heritability (E : Fin n × Fin c → ℝ) (b : Fit m) (g : Fin c → Fit m)
    (critical : ℕ → ℝ) : Prop × (Fin c → Prop) × (Fin c → Prop) :=
  (passes critical 1 (designMatrix fun i ↦ linearScore b (G i)) (shared E),
   fun j ↦ passes critical 1 (designMatrix fun i ↦ linearScore (g j) (G i))
     (fun i ↦ specific E (i, j)),
   fun j ↦ passes critical 2 (design G b (g j)) (fun i ↦ E (i, j)))

end Heritability

end Domains.Biology.StatisticalGenetics.MultiContextPredictor
