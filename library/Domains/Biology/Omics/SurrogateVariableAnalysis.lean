/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import MathlibExt.LinearAlgebra.Matrix.RealSVD
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Statistics.LinearModel.Sampling
public import MathlibExt.Probability.Statistics.Resampling.RefittedCorrelation

/-!
# Surrogate variable analysis algorithm

Leek and Storey (2007) estimate the surrogate variables of the surrogate variable model
(`Domains.Biology.Omics.SurrogateVariableModel.expression`) from an `m × n` expression matrix
`x` (gene `i : Fin m`, array `j : Fin n`) in two stages.

**Detection of unmodeled factors.** Fit the primary-variable model to each gene by least squares
and form the residual matrix `R` (`residuals`). Take a singular value decomposition `R = U Σ Vᵀ`
with singular values `d 0 ≥ d 1 ≥ ⋯` and the variance fraction `T k = d k ^ 2 / ∑ ℓ, d ℓ ^ 2` of
the `k`-th eigengene (`varianceFraction`). Permute each row of `R` independently, refit to get a
null residual matrix and its statistics `T⁰ k`, `B` times; the p-value of eigengene `k` is the
fraction of the `B` null statistics at least `T k` (`permutationPValue`), made monotone by a
running maximum (`monotonePValue`). The significant eigengenes are the tested ones (`k < n - p`)
whose monotone p-value is at most `α` (`significantEigengenes`).

**Construction of surrogate variables.** For each significant eigengene `e k`, the `k`-th column
of `V` (`eigengene`): compute p-values for the association of `e k` with each gene's expression,
estimate the null proportion `π₀`, keep the `⌊(1 - π₀) m⌋` genes with the smallest p-values
(`reducedMatrix`, of the genes' original expression), and take as surrogate variable `ĥ k` the
eigengene of the reduced matrix with nonzero singular value of largest absolute correlation with
`e k`, the smallest index among ties (`mostCorrelatedEigengene`, `surrogateVariables`).
Finally refit each gene on the primary-variable model and the surrogate variables
(`adjustedDesign`, `adjustedFit`).

## Main definitions

* `residuals` : the residual matrix of the primary-variable fit.
* `varianceFraction`, `permutationPValue`, `monotonePValue`, `significantEigengenes` : detection.
* `reducedMatrix`, `mostCorrelatedEigengene`, `surrogateVariables` : construction.
* `adjustedDesign`, `adjustedFit` : the final fit with the surrogate variables.

## Implementation notes

The page leaves several choices open; these definitions fix them as follows.

* **Primary-variable model.** The page fits `x i j = μ i + f i (y j) + e i j` without fixing the
  family of the `f i`. Here the model is a design matrix `D : Matrix (Fin n) (Fin p) ℝ` whose
  columns span the array profiles `j ↦ μ i + f i (y j)` the model allows (for example the
  indicator columns of the distinct values of `y`, whose span contains the constant profiles; take
  `D` of full column rank). Each gene's residual row is
  `residualMatrix D *ᵥ x i`, with `residualMatrix D = 1 - D (Dᵀ D)⁻¹ Dᵀ`. It is the least-squares
  residual when `Dᵀ D` is invertible, and the fit then has `p` degrees of freedom; eigengenes
  `k < n - p` are tested.
* **Singular value decompositions.** A singular value decomposition is not unique. `svdV` and
  `svdValues` fix one, by choice, for every real matrix, with nonnegative, nonincreasing singular
  values (`svdV_svdValues_spec`).
* **Permutations.** The `B` draws of the permutation step are the argument
  `perm : Fin B → Fin m → Equiv.Perm (Fin n)`: draw `b` permutes row `i` by `perm b i`.
* **Association p-values and null proportion.** The page fixes neither the test of association
  nor the estimator of `π₀`. They are the arguments `pval`, where `pval e (x i)` is the p-value
  for the association of the eigengene `e` with the expression `x i` of gene `i`, and `nullProp`,
  which maps the vector of these p-values to `π̂₀`. The number of kept genes is
  `min m ⌊(1 - π̂₀) m⌋₊`, which is `⌊(1 - π̂₀) m⌋₊` whenever `0 ≤ π̂₀`.
* **Ties.** Genes are ordered by Mathlib's `Tuple.sort` of their p-values, which breaks ties
  between equal p-values by gene index.
* **Correlation.** The correlation of `u` and `v` is Pearson's
  `sxy u v / Real.sqrt (sxy u u * sxy v v)` from MathlibExt's `signedPearson?`, which is `none`
  when either vector is constant; the correlation is then taken to be `0`.
* **No eigengene with nonzero singular value.** When the reduced matrix is zero (for instance
  when no gene is kept), the page selects nothing; `mostCorrelatedEigengene` is then the zero
  vector.
* **Significance.** Each significant eigengene, indexed by itself, gives one surrogate variable.
  The monotone p-values are nondecreasing in `k` (`monotone_monotonePValue`), so the significant
  eigengenes are the first `K̂` tested ones, as on the page.
* **Lean's division.** With `B = 0` every p-value is `0` (MathlibExt's empirical distribution
  function `empCDF` of an empty sample is `0`), and with `R = 0` every variance fraction is `0`,
  by `x / 0 = 0`.

The final test of the primary variable in the adjusted model is not fixed by the page and is
not defined here.

## References

* J. T. Leek and J. D. Storey, "Capturing heterogeneity in gene expression studies by surrogate
  variable analysis", PLoS Genet. 3 (2007), e161, Materials and Methods, the algorithms to detect
  unmodeled factors and to construct surrogate variables.
-/

@[expose] public section

namespace Domains.Biology.Omics.SurrogateVariableAnalysis

open Matrix
open MathlibExt.Probability.Statistics.LinearModel (residualMatrix olsEstimator)
open MathlibExt.Probability.Statistics.RefittedCorrelation (signedPearson?)
open ProbabilityTheory (empCDF)

variable {m n p B : ℕ}

/-! ### Singular value decompositions -/

/-- The orthogonal factor `V` of a singular value decomposition `A = U Σ Vᵀ` of the real
`a × b` matrix `A` with nonnegative, nonincreasing singular values, fixed by choice from
`Matrix.exists_orthogonalGroup_rectangularDiagonal_antitone`. Its columns are right singular
vectors of `A`; `svdValues A` are the matching singular values (`svdV_svdValues_spec`). -/
noncomputable def svdV {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : Matrix (Fin b) (Fin b) ℝ :=
  ((exists_orthogonalGroup_rectangularDiagonal_antitone a b A).choose_spec.choose :
    Matrix (Fin b) (Fin b) ℝ)

/-- The singular values `σ 0 ≥ σ 1 ≥ ⋯ ≥ 0` of the singular value decomposition of the real
`a × b` matrix `A` whose factor `V` is `svdV A` (`svdV_svdValues_spec`). -/
noncomputable def svdValues {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) : Fin b → ℝ :=
  (exists_orthogonalGroup_rectangularDiagonal_antitone a b A).choose_spec.choose_spec.choose

/-- `svdV A` and `svdValues A` come from a singular value decomposition of `A`: for some
orthogonal `U`, `A = U Σ (svdV A)ᵀ` with `svdV A` orthogonal and `Σ` the `a × b` matrix with
`Σ i j = svdValues A j` if `i = j` and `0` otherwise, where the singular values are nonnegative,
nonincreasing, and `0` from index `a` on. -/
theorem svdV_svdValues_spec {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) :
    ∃ U ∈ orthogonalGroup (Fin a) ℝ, svdV A ∈ orthogonalGroup (Fin b) ℝ ∧
      (∀ j, 0 ≤ svdValues A j) ∧ Antitone (svdValues A) ∧
      (∀ j : Fin b, a ≤ j.val → svdValues A j = 0) ∧
      A = U * of (fun i j => if i.val = j.val then svdValues A j else 0) * (svdV A)ᵀ := by
  have h := exists_orthogonalGroup_rectangularDiagonal_antitone a b A
  obtain ⟨h0, h1, h2, h3⟩ := h.choose_spec.choose_spec.choose_spec
  exact ⟨_, h.choose.2, h.choose_spec.choose.2, h0, h1, h2, h3⟩

/-- The `k`-th eigengene of the real `a × b` matrix `A`: the `k`-th column of `svdV A`, a right
singular vector of `A` for the singular value `svdValues A k`. -/
noncomputable def eigengene {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (k : Fin b) : Fin b → ℝ :=
  fun j => svdV A j k

/-- The fraction `T k = d k ^ 2 / ∑ ℓ, d ℓ ^ 2` of the variance of the real `a × b` matrix `A`
that its `k`-th eigengene explains, with `d = svdValues A` (`0` when `A = 0`). -/
noncomputable def varianceFraction {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ) (k : Fin b) : ℝ :=
  svdValues A k ^ 2 / ∑ l, svdValues A l ^ 2

/-! ### Detection of unmodeled factors -/

/-- **Residual matrix of the primary-variable fit.** For the design matrix
`D : Matrix (Fin n) (Fin p) ℝ` of the primary-variable model and the expression matrix `x`, the
row of gene `i` is `residualMatrix D *ᵥ x i`, with `residualMatrix D = 1 - D (Dᵀ D)⁻¹ Dᵀ`: the
least-squares residual of `x i` on the columns of `D` when `Dᵀ D` is invertible. -/
noncomputable def residuals (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  of fun i => residualMatrix D *ᵥ x i

/-- The matrix `A` with each row `i` permuted by `σ i`: entry `(i, j)` is `A i (σ i j)`. -/
def permuteRows (A : Matrix (Fin m) (Fin n) ℝ) (σ : Fin m → Equiv.Perm (Fin n)) :
    Matrix (Fin m) (Fin n) ℝ :=
  of fun i j => A i (σ i j)

/-- **Permutation p-value of an eigengene.** With `R = residuals D x` and, for each of the `B`
draws `b`, the null residual matrix `residuals D (permuteRows R (perm b))`, the p-value of the
`k`-th eigengene is `p k = #{b | T k ≤ T⁰ᵇ k} / B`, where `T` and `T⁰ᵇ` are the variance
fractions of `R` and of the `b`-th null residual matrix. It is written as the empirical
distribution function `empCDF (fun b => -T⁰ᵇ k) (-T k)`, which for `0 < B` is MathlibExt's
`rawUpperTail` of `T k` against the `T⁰ᵇ k`, and which is `0` when `B = 0`. -/
noncomputable def permutationPValue (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ)
    (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  empCDF (fun b => -varianceFraction (residuals D (permuteRows (residuals D x) (perm b))) k)
    (-varianceFraction (residuals D x) k)

/-- The monotone permutation p-value `max (p 0, …, p k)` of the `k`-th eigengene, the result of
the update `p k ← max (p (k - 1)) (p k)` in order of `k`, for `p = permutationPValue D x perm`. -/
noncomputable def monotonePValue (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ)
    (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (k : Fin n) : ℝ :=
  (Finset.univ.filter (· ≤ k)).sup' ⟨k, by simp⟩ (permutationPValue D x perm)

/-- The monotone permutation p-values are nondecreasing in the index of the eigengene. -/
theorem monotone_monotonePValue (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ)
    (perm : Fin B → Fin m → Equiv.Perm (Fin n)) : Monotone (monotonePValue D x perm) := by
  intro k k' h
  unfold monotonePValue
  refine Finset.sup'_le _ _ fun j hj => ?_
  apply Finset.le_sup'
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hj).2.trans h⟩

/-- **Significant eigengenes.** The eigengenes `k` of the residual matrix that are tested,
`k < n - p` for the `p` columns of the design matrix `D`, and whose monotone permutation
p-value is at most the level `α`. Their number is the estimated number `K̂` of surrogate
variables. -/
noncomputable def significantEigengenes (D : Matrix (Fin n) (Fin p) ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (α : ℝ) :
    Finset (Fin n) :=
  Finset.univ.filter fun k => k.val < n - p ∧ monotonePValue D x perm k ≤ α

/-! ### Construction of surrogate variables -/

/-- The number `min m ⌊(1 - π₀) m⌋₊` of genes kept, out of `m`, for the null-proportion
estimate `π₀`. -/
noncomputable def numKept (m : ℕ) (π₀ : ℝ) : ℕ :=
  min m ⌊(1 - π₀) * m⌋₊

/-- **Reduced expression matrix.** The rows of the expression matrix `x` of the
`numKept m π₀` genes with the smallest p-values `q`, in nondecreasing order of `q`: row `r` is
`x (Tuple.sort q r)`, where Mathlib's `Tuple.sort` breaks ties between equal p-values by gene
index. -/
noncomputable def reducedMatrix (x : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) (π₀ : ℝ) :
    Matrix (Fin (numKept m π₀)) (Fin n) ℝ :=
  of fun r => x (Tuple.sort q (Fin.castLE (min_le_left _ _) r))

/-- **Most correlated eigengene.** Among the eigengenes `eigengene A j` of the real `a × b`
matrix `A` with nonzero singular value `svdValues A j`, the one with the smallest index `j`
maximizing the absolute Pearson correlation `|(signedPearson? u e).getD 0|` of the eigengene `u`
with `e` (`sxy u e / Real.sqrt (sxy u u * sxy e e)`, taken to be `0` when `u` or `e` is
constant); the zero vector when every singular value is `0`. -/
noncomputable def mostCorrelatedEigengene {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (e : Fin b → ℝ) : Fin b → ℝ :=
  let c : Fin b → ℝ := fun j => |(signedPearson? (eigengene A j) e).getD 0|
  let S := Finset.univ.filter fun j => svdValues A j ≠ 0
  if h : S.Nonempty then
    eigengene A ((S.filter fun j => c j = S.sup' h c).min' (by
      obtain ⟨j, hj, hjc⟩ := Finset.exists_mem_eq_sup' h c
      exact ⟨j, Finset.mem_filter.2 ⟨hj, hjc.symm⟩⟩))
  else 0

/-- **Surrogate variable analysis** (Leek and Storey 2007). The estimated surrogate variables
`ĥ k : Fin n → ℝ`, one for each significant eigengene `k` of the residual matrix
`R = residuals D x` (`significantEigengenes D x perm α`). For the eigengene `e = eigengene R k`,
let `q i = pval e (x i)` be the p-value for the association of `e` with the expression of gene
`i`, and `π̂₀ = nullProp q` the estimated null proportion; then `ĥ k` is the eigengene of the
reduced matrix `reducedMatrix x q π̂₀` of the `numKept m π̂₀` genes with the smallest p-values
most correlated with `e` in absolute value (`mostCorrelatedEigengene`). -/
noncomputable def surrogateVariables (D : Matrix (Fin n) (Fin p) ℝ)
    (x : Matrix (Fin m) (Fin n) ℝ) (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (α : ℝ)
    (pval : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (nullProp : (Fin m → ℝ) → ℝ) :
    significantEigengenes D x perm α → Fin n → ℝ :=
  fun k =>
    let e := eigengene (residuals D x) k
    let q : Fin m → ℝ := fun i => pval e (x i)
    mostCorrelatedEigengene (reducedMatrix x q (nullProp q)) e

/-- The design matrix of the adjusted model: the columns of the primary-variable design `D`
followed by the surrogate variables `surrogateVariables D x perm α pval nullProp`. -/
noncomputable def adjustedDesign (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ)
    (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (α : ℝ) (pval : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (nullProp : (Fin m → ℝ) → ℝ) :
    Matrix (Fin n) (Fin p ⊕ significantEigengenes D x perm α) ℝ :=
  fromCols D (of fun j k => surrogateVariables D x perm α pval nullProp k j)

/-- **Adjusted fit.** The coefficients `(Aᵀ A)⁻¹ Aᵀ (x i)` of gene `i` in the adjusted model
`x i j = μ i + f i (y j) + ∑ k, λ k i * ĥ k j + e i j`, for the design
`A = adjustedDesign D x perm α pval nullProp`: its least-squares coefficients when `Aᵀ A` is
invertible. The coefficient of `Sum.inr k` is `λ k i`. -/
noncomputable def adjustedFit (D : Matrix (Fin n) (Fin p) ℝ) (x : Matrix (Fin m) (Fin n) ℝ)
    (perm : Fin B → Fin m → Equiv.Perm (Fin n)) (α : ℝ) (pval : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (nullProp : (Fin m → ℝ) → ℝ) (i : Fin m) : Fin p ⊕ significantEigengenes D x perm α → ℝ :=
  olsEstimator (adjustedDesign D x perm α pval nullProp) (x i)

end Domains.Biology.Omics.SurrogateVariableAnalysis
