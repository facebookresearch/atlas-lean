/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.ZeroInflatedNegativeBinomial
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import MathlibExt.Probability.Causality.CausalIdentification

/-!
# ZINB-WaVE count law and intercepts

For real inverse dispersion `θ > 0`, negative-binomial mean `μ ≥ 0`, and dropout probability
`p ∈ [0,1]`, an independent Bernoulli gate replaces a count by zero. At `0 < p < 1`, both dropout
and a retained negative-binomial zero contribute to the observed zero probability. Conditional on
the finite real design and parameters, entries of the count array are independent. The regressions
share a latent factor matrix but have separate coefficients, loadings and known offsets.
With nonnegative weights and at least two genes, the penalty omits marked intercept rows of
constant-one design columns and uses the sample variance of gene log inverse dispersions
(denominator `J − 1`). For fewer than two genes the variance contribution is zero by convention.
When both intercepts are marked, opposite shifts preserve the objective, not factor identifiability.

Source: Risso et al., *A general and flexible method for signal extraction from single-cell
RNA-seq data* (2018), https://doi.org/10.1038/s41467-017-02554-5, Methods, equations (1)–(5)
and the following penalty display.
-/

@[expose] public noncomputable section

namespace Domains.Biology.Omics.ZINBWaVE

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Causality (popVar)
open scoped ENNReal NNReal unitInterval Matrix

/-- Known cell and gene covariate matrices and two fixed, finite real offset matrices. A marked
unpenalized intercept column consists of ones; an unmarked constant column is not exempt. -/
structure Design (n J M L : ℕ) where
  X : Matrix (Fin n) (Fin M) ℝ
  V : Matrix (Fin J) (Fin L) ℝ
  meanOffset : Matrix (Fin n) (Fin J) ℝ
  gateOffset : Matrix (Fin n) (Fin J) ℝ
  xIntercept : Option (Fin M)
  vIntercept : Option (Fin L)
  x_ones : ∀ a, xIntercept = some a → ∀ i, X i a = 1
  v_ones : ∀ b, vIntercept = some b → ∀ j, V j b = 1

/-- Fitted regression coefficients and latent loadings for one real `n × J` predictor, with `M` cell
covariates, `L` gene covariates and `K` shared factors. -/
structure Channel (n J M L K : ℕ) where
  beta : Matrix (Fin M) (Fin J) ℝ
  gamma : Matrix (Fin L) (Fin n) ℝ
  alpha : Matrix (Fin K) (Fin J) ℝ

/-- Two real channels, one shared `n × K` factor matrix and one real log inverse dispersion per
gene. The offsets and covariates are supplied separately as fixed design inputs. -/
structure Parameters (n J M L K : ℕ) where
  W : Matrix (Fin n) (Fin K) ℝ
  nb : Channel n J M L K
  zi : Channel n J M L K
  zeta : Fin J → ℝ

/-- The `n × J` real linear predictor for one channel, with the gene-covariate term transposed. -/
def Channel.predictor {n J M L K : ℕ} (C : Channel n J M L K) (D : Design n J M L)
    (W : Matrix (Fin n) (Fin K) ℝ) (O : Matrix (Fin n) (Fin J) ℝ) : Matrix (Fin n) (Fin J) ℝ :=
  D.X * C.beta + (D.V * C.gamma)ᵀ + W * C.alpha + O

namespace Parameters

/-- NB component mean for a cell and gene, the exponential of their NB predictor; it does not
include dropout. All design entries, coefficients, factors and offsets are finite reals. -/
def mean {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : ℝ :=
  Real.exp (P.nb.predictor D P.W D.meanOffset i j)

/-- Structural dropout probability for a cell and gene, the inverse logit of their finite real
ZI predictor, not the probability of an observed zero. -/
def gate {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : I :=
  unitInterval.sigmoid (P.zi.predictor D P.W D.gateOffset i j)

/-- Real inverse dispersion at a gene is the exponential of its finite log inverse dispersion. -/
def size {n J M L K : ℕ} (P : Parameters n J M L K) (j : Fin J) : ℝ := Real.exp (P.zeta j)

/-- Finite real predictors give positive NB mean and size and a dropout probability strictly
between zero and one at each cell and gene. -/
theorem parameter_bounds {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    0 < P.mean D i j ∧ 0 < (P.gate D i j : ℝ) ∧ (P.gate D i j : ℝ) < 1 ∧ 0 < P.size j :=
  ⟨Real.exp_pos _, Real.sigmoid_pos _, Real.sigmoid_lt_one _, Real.exp_pos _⟩

/-- The observed cell law for fixed finite real design and factors, exponential NB mean and size,
and a Bernoulli dropout probability given by the other channel's inverse logit. -/
def cellLaw {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) : Measure ℕ :=
  zinbMeasure (P.gate D i j) (P.size j) (P.mean D i j)

instance {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    IsProbabilityMeasure (P.cellLaw D i j) :=
  isProbabilityMeasure_zinbMeasure _ (Real.exp_pos _) (Real.exp_nonneg _)

/-- For fixed finite real predictors the expected observed count is strictly below the NB mean:
its dropout probability is positive and its NB mean is positive. -/
theorem observed_mean_lt {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) :
    (∫ k, (k : ℝ) ∂P.cellLaw D i j) < P.mean D i j := by
  have hb := P.parameter_bounds D i j
  rw [cellLaw, integral_zinbMeasure _ hb.2.2.2 hb.1.le]
  nlinarith [mul_pos hb.2.1 hb.1]

/-- Cell mass formula for finite real predictors and a natural count. Its first summand is
present only at zero; the normalized NB component includes zero as well. -/
def atom {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) (k : ℕ) : ℝ :=
  (if k = 0 then (P.gate D i j : ℝ) else 0) +
    (1 - (P.gate D i j : ℝ)) * negBinomialReal (P.size j) (P.mean D i j) k

/-- At fixed finite real predictors every natural count has positive observed mass, since the NB
mean and size are positive and the logistic gate leaves positive probability of retention. -/
theorem atom_pos {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (i : Fin n) (j : Fin J) (k : ℕ) :
    0 < P.atom D i j k := by
  obtain ⟨hm, hp, hp', ht⟩ := P.parameter_bounds D i j
  exact add_pos_of_nonneg_of_pos (by split <;> positivity)
    (mul_pos (sub_pos.mpr hp') (negBinomialReal_pos ht hm k))

/-- Conditional on fixed finite real design and parameters, the observed count array is a product
of independent normalized gated NB laws, indexed by cell–gene pairs. -/
def countLaw {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) : Measure ((Fin n × Fin J) → ℕ) :=
  Measure.pi fun ij : Fin n × Fin J => P.cellLaw D ij.1 ij.2

instance {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) : IsProbabilityMeasure (P.countLaw D) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

/-- At fixed finite real design and factors the probability of an observed natural count array
is the product of its gated NB masses, with empty product one. -/
theorem countLaw_atom {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) :
    (P.countLaw D).real {y} = ∏ ij : Fin n × Fin J, P.atom D ij.1 ij.2 (y ij) := by
  rw [countLaw, measureReal_def, ← Set.univ_pi_singleton y, Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun ij _ =>
    zinbMeasure_real_singleton _ (Real.exp_pos _) (Real.exp_nonneg _) _

/-- Every finite natural count array has strictly positive probability at finite real design and
parameters, including the unique empty array when either dimension is zero. -/
theorem countLaw_atom_pos {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) :
    0 < (P.countLaw D).real {y} := by
  rw [countLaw_atom]
  exact Finset.prod_pos fun ij _ => P.atom_pos D ij.1 ij.2 _

/-- The log likelihood of a finite natural count array, the real logarithm of its strictly
positive singleton probability under the independent model at fixed finite real inputs. -/
def logLikelihood {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L) (y : Fin n × Fin J → ℕ) : ℝ :=
  Real.log ((P.countLaw D).real {y})

/-- For an array of natural counts and fixed finite real predictors, the logarithm of its joint
singleton probability is the double sum of the logarithms of the positive mixture masses. -/
theorem logLikelihood_eq_sum {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (y : Fin n × Fin J → ℕ) :
    P.logLikelihood D y = ∑ i, ∑ j, Real.log (P.atom D i j (y (i, j))) := by
  rw [logLikelihood, countLaw_atom, Real.log_prod (fun ij _ => (P.atom_pos D ij.1 ij.2 _).ne')]
  exact Fintype.sum_prod_type _

/-- If two sets of finite real inputs on the same design have equal mean and dropout predictors
and equal gene log dispersions, their conditional product count laws agree. This concerns the
law, not the quadratic cost of a factorization. -/
theorem countLaw_congr {n J M L K : ℕ} (P Q : Parameters n J M L K) (D : Design n J M L)
    (hm : P.nb.predictor D P.W D.meanOffset = Q.nb.predictor D Q.W D.meanOffset)
    (hp : P.zi.predictor D P.W D.gateOffset = Q.zi.predictor D Q.W D.gateOffset)
    (ht : P.zeta = Q.zeta) :
    P.countLaw D = Q.countLaw D := by simp only [countLaw, cellLaw, gate, mean, size, hm, hp, ht]

/-- With fixed finite real design, offsets, covariate coefficients and log dispersions,
replacing the shared factor and both loadings while keeping both matrix products unchanged
preserves the independent count-array law. For at least two genes and nonnegative weights,
the quadratic penalty can change or stay the same under such a refactorization. -/
theorem countLaw_refactor {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (W' : Matrix (Fin n) (Fin K) ℝ) (A B : Matrix (Fin K) (Fin J) ℝ)
    (hA : W' * A = P.W * P.nb.alpha) (hB : W' * B = P.W * P.zi.alpha) :
    ({ P with W := W', nb := { P.nb with alpha := A }, zi := { P.zi with alpha := B } } :
        Parameters n J M L K).countLaw D = P.countLaw D := by
  apply countLaw_congr <;> simp [Channel.predictor, hA, hB]

end Parameters

/-- Nonnegative weights for the two coefficient blocks, shared factors, loadings and sample
variance of gene log dispersions in the ZINB-WaVE penalty. -/
structure Weights where
  beta : ℝ≥0
  gamma : ℝ≥0
  W : ℝ≥0
  alpha : ℝ≥0
  zeta : ℝ≥0

/-- Sum of squared entries of a finite real matrix outside an optional marked row; with no row
marked this is its squared Frobenius norm. -/
def rowsSq {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (skipRow : Option (Fin a)) : ℝ :=
  ∑ t, if skipRow = some t then 0 else ∑ j, A t j ^ 2

/-- For finite real parameters and at least two genes, the source penalty uses half the
nonnegative weight times each squared Frobenius sum: both channels' coefficients except marked
intercept rows of constant-one columns, the shared factor matrix once, and both loadings.
The dispersion term is half its weight times the sample variance of gene log inverse dispersions
(denominator `J − 1`). For zero or one gene the canonical variance term is zero by convention. -/
def Parameters.penalty {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) : ℝ :=
  (w.beta : ℝ) / 2 * (rowsSq P.nb.beta D.xIntercept + rowsSq P.zi.beta D.xIntercept) +
  (w.gamma : ℝ) / 2 * (rowsSq P.nb.gamma D.vIntercept + rowsSq P.zi.gamma D.vIntercept) +
  (w.W : ℝ) / 2 * rowsSq P.W none +
  (w.alpha : ℝ) / 2 * (rowsSq P.nb.alpha none + rowsSq P.zi.alpha none) +
  (w.zeta : ℝ) / 2 * popVar P.zeta

/-- With nonnegative weights and a fixed finite real design, adding a common constant to all
log inverse dispersions preserves the full penalty. The sample variance uses `J − 1` for
`J ≥ 2` and is zero for fewer genes. The likelihood need not share this symmetry. -/
theorem Parameters.penalty_add_logSize {n J M L K : ℕ} (P : Parameters n J M L K)
    (D : Design n J M L) (w : Weights) (c : ℝ) :
    ({ P with zeta := fun j => P.zeta j + c } : Parameters n J M L K).penalty D w =
      P.penalty D w := by simp only [penalty, MathlibExt.Probability.Causality.popVar_add_const]

/-- For fixed finite real inputs, an array of natural counts, nonnegative penalty weights and at
least two genes, subtract the quadratic and sample-variance penalty from the log of the joint
singleton probability. For fewer than two genes the variance contribution is defined as zero.
No maximizer or optimization procedure is part of this objective. -/
def Parameters.penalizedLogLikelihood {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) (y : Fin n × Fin J → ℕ) : ℝ :=
  P.logLikelihood D y - P.penalty D w

/-- Move a real constant from one row of cell-specific coefficients to one row of gene-specific
coefficients in a channel. This preserves its predictor when both design columns are ones. -/
def Channel.shift {n J M L K : ℕ}
    (C : Channel n J M L K) (a : Fin M) (b : Fin L) (c : ℝ) : Channel n J M L K :=
  { C with beta := C.beta + Matrix.updateRow 0 a (fun _ => c),
           gamma := C.gamma + Matrix.updateRow 0 b (fun _ => -c) }

private lemma mul_updateRow_zero {s a b : ℕ} (A : Matrix (Fin s) (Fin a) ℝ) (r : Fin a) (c : ℝ)
    (i : Fin s) (j : Fin b) : (A * Matrix.updateRow 0 r (fun _ => c)) i j = A i r * c := by
  classical
  simp [Matrix.mul_apply, Matrix.updateRow_apply, mul_ite]

/-- Moving `c` between rows of a channel with marked constant-one cell and gene design columns
preserves its entire finite real predictor, holding the other coefficients and factors fixed. -/
theorem Channel.predictor_shift {n J M L K : ℕ} (C : Channel n J M L K) (D : Design n J M L)
    (W : Matrix (Fin n) (Fin K) ℝ) (O : Matrix (Fin n) (Fin J) ℝ)
    {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c : ℝ) : (C.shift a b c).predictor D W O = C.predictor D W O := by
  ext i j
  simp only [Channel.predictor, Channel.shift, Matrix.mul_add, Matrix.add_apply,
    Matrix.transpose_apply, mul_updateRow_zero, D.x_ones a ha, D.v_ones b hb]
  ring

/-- Shift the two channels' indicated intercept rows by independently chosen real constants;
no shared factor, loading, offset or dispersion changes. -/
def Parameters.shift {n J M L K : ℕ} (P : Parameters n J M L K) (a : Fin M) (b : Fin L) (c d : ℝ) :
    Parameters n J M L K :=
  { P with nb := P.nb.shift a b c, zi := P.zi.shift a b d }

/-- Two marked constant-one intercept columns permit independent shifts in both channels
without changing the conditional product law of the natural count array at finite real inputs. -/
theorem Parameters.countLaw_shift {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a) (hb : D.vIntercept = some b) (c d : ℝ) :
    (P.shift a b c d).countLaw D = P.countLaw D :=
  countLaw_congr _ _ D (P.nb.predictor_shift D P.W D.meanOffset ha hb c)
    (P.zi.predictor_shift D P.W D.gateOffset ha hb d) rfl

/-- For fixed finite real inputs with both marked intercept columns, opposite shifts between the
intercept rows in each channel leave the observed natural count array's log likelihood unchanged. -/
theorem Parameters.logLikelihood_shift {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a) (hb : D.vIntercept = some b)
    (c d : ℝ) (y : Fin n × Fin J → ℕ) :
    (P.shift a b c d).logLikelihood D y = P.logLikelihood D y := by
  rw [logLikelihood, P.countLaw_shift D ha hb, logLikelihood]

private lemma rowsSq_add_updateRow_zero {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (r : Fin a) (c : ℝ) :
    rowsSq (A + Matrix.updateRow 0 r (fun _ => c)) (some r) = rowsSq A (some r) := by
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = r <;> simp [h, Matrix.updateRow_apply, Matrix.add_apply]

/-- With both constant-one intercept columns marked, independent shifts in the two channels
preserve the penalty for nonnegative weights, including its zero variance term for `J ≤ 1`. -/
theorem Parameters.penalty_shift {n J M L K : ℕ} (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c d : ℝ) : (P.shift a b c d).penalty D w = P.penalty D w :=
  by simp [penalty, shift, Channel.shift, ha, hb, rowsSq_add_updateRow_zero]

/-- For finite real inputs with both constant-one intercepts marked and nonnegative weights,
independent shifts preserve the penalized log likelihood of every natural count array. The
variance contribution uses the sample divisor for `J ≥ 2` and is zero for `J ≤ 1`. -/
theorem Parameters.penalizedLogLikelihood_shift {n J M L K : ℕ}
    (P : Parameters n J M L K) (D : Design n J M L)
    (w : Weights) {a : Fin M} {b : Fin L} (ha : D.xIntercept = some a)
    (hb : D.vIntercept = some b) (c d : ℝ) (y : Fin n × Fin J → ℕ) :
    (P.shift a b c d).penalizedLogLikelihood D w y = P.penalizedLogLikelihood D w y := by
  rw [penalizedLogLikelihood, P.logLikelihood_shift D ha hb, P.penalty_shift D w ha hb,
    penalizedLogLikelihood]

/-- On nonempty cell and gene indices, two additive intercept decompositions of the same real
surface differ by just one constant shift. This compares only the intercepts with all other
predictor terms held fixed, not arbitrary coefficient or latent-factor decompositions. -/
theorem intercept_surface_iff {n J : ℕ}
    (hn : 0 < n) (hJ : 0 < J) (b b' : Fin J → ℝ) (g g' : Fin n → ℝ) :
    (∀ i j, b' j + g' i = b j + g i) ↔
      ∃ c : ℝ, (∀ j, b' j = b j + c) ∧ ∀ i, g' i = g i - c := by
  constructor
  · intro h
    let j₀ : Fin J := ⟨0, hJ⟩
    let i₀ : Fin n := ⟨0, hn⟩
    exact ⟨b' j₀ - b j₀, fun j => by linarith [h i₀ j, h i₀ j₀], fun i => by linarith [h i j₀]⟩
  · rintro ⟨c, hb, hg⟩ i j
    rw [hb, hg]
    ring

end Domains.Biology.Omics.ZINBWaVE
