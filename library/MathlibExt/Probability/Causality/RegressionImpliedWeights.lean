/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Order.Star.Real

/-!
# Implied weights of the single-regression treatment-effect estimator

Units `i : ι`, a finite type with `n` elements, carry a treatment indicator, an observed outcome
`Y i` and a covariate vector `X i : κ → ℝ`, for a finite type `κ` (so `X i ∈ ℝ^k`, where `k` is
the number of elements of `κ`). The indicator is encoded by the set `S` of treated units:
`Z_i = 1` for `i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`. Write `n_t = #S`, `n_c = #Sᶜ = n - n_t`, `X̄_t`
and `X̄_c` for the group means of the covariates, and
`S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ`
for the scaled within-group covariance matrices. Chattopadhyay and Zubizarreta (2023,
Proposition 1) show that the coefficient of `Z_i` in the ordinary least squares regression of
`Y i` on `(1, X i, Z_i)` is a difference `∑_{i ∈ S} w_i * Y i - ∑_{i ∈ Sᶜ} w_i * Y i` of weighted
group means, with explicit weights `w_i` that sum to one in each group and depend on the
treatment indicators and the covariates only.

## Encoding

* `covariateMean T X = (#T)⁻¹ • ∑_{i ∈ T} X i` is the mean covariate vector of the units in `T`
  (`0` for `T = ∅`), and `covariateScatter T X` is their scaled covariance matrix
  `∑_{i ∈ T} (X i - covariateMean T X) * (X i - covariateMean T X)ᵀ`. `pooledMean X` is the
  full-sample mean `n⁻¹ • ∑ᵢ X i`; it is `n⁻¹ • (n_t • X̄_t + n_c • X̄_c)` (`pooledMean_eq`).
* `uriRSS S X Y θ = ∑ᵢ (Y i - (μ + βᵀ * X i + τ * Z_i)) ^ 2` is the residual sum of squares of
  the regression at `θ = (μ, β, τ) ∈ ℝ × ℝ^κ × ℝ`; the least squares fits are its minimizers.
* `uriProfile S X = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c` is the covariate
  profile `x*`.
* Outside the intended domain (nonempty groups, invertible matrices) Lean's conventions apply:
  `1 / 0 = 0`, and a singular matrix has inverse `0`.

## Main definitions and results

* `uriWeight`: the single-regression (uniregression imputation, URI) implied weights.
* `mriWeight`: the two-regression (multi-regression imputation, MRI) implied weights at a
  covariate profile `x`.
* `uniregression_implied_weights`: if both groups are nonempty and `S_t` and `S_c` are invertible,
  then for every outcome vector the least squares fit is unique and its coefficient of `Z` is
  `∑_{i ∈ S} w_i * Y i - ∑_{i ∈ Sᶜ} w_i * Y i`; the weights sum to one in each group; they are
  uniform exactly when `X̄_t = X̄_c`; they are the MRI weights at `x*`; and they may be negative.

Most parts need only nonempty groups and an invertible `S_t + S_c`, which holds as soon as `S_t`
is invertible (`isUnit_covariateScatter_add`): the unique fit
(`existsUnique_forall_uriRSS_le`), its coefficient (`coef_eq_of_forall_uriRSS_le`), the sums
(`sum_uriWeight_of_mem`, `sum_uriWeight_of_compl`), uniformity (`uriWeight_uniform_iff`), and
the balance of both groups' weighted covariate sums at `x*`
(`sum_uriWeight_smul_of_mem_eq_uriProfile`, `sum_uriWeight_smul_of_compl_eq_uriProfile`). The
identity with the MRI weights (`uriWeight_eq_mriWeight_uriProfile`) uses the invertibility of
`S_t` and of `S_c`, and `exists_uriWeight_neg` gives four units with one covariate for which a
weight is negative.

The proof: the within-group slope `(S_t + S_c)⁻¹ * ∑ᵢ Y i * (X i - X̄_{g(i)})`, `g(i)` the group of
`i`, with group intercepts solves the normal equations, so it minimizes the residual sum of
squares; it is the only minimizer because the design `(1, X i, Z_i)` has full column rank. The
signed weights are affine in `(1, X i, Z_i)`, sum to one in each group and balance the covariates
at `x*`, so the normal equations give the coefficient of `Z`.

## References

* A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for causal
  inference*, Biometrika 110 (2023), 615–629: Section 3 (Propositions 1 and 2 and the remarks
  after them) and Section 4.1 (Proposition 3).
-/

@[expose] public section

namespace MathlibExt.Probability.Causality.RegressionImpliedWeights

open Matrix Finset

variable {ι κ : Type*}

/-- **Covariate mean of a set of units.** For a set $T$ of units with covariate vectors $X_i$,
the mean covariate vector $(\#T)^{-1} \sum_{i \in T} X_i$. For the set $S$ of treated units and
its complement $S^c$ these are the group means $\bar X_t$ and $\bar X_c$. The mean of an empty set
of units is $0$.

Source: as defined on the repository page `uri-weight.md` in the folder
`regression-adjustment-and-implied-weights/` of
`graph/roadmap/Biology/statistical-genetics/semiparametric-and-rank-based-methods/`, which
credits A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629 (Section 3, Proposition 1), and gives no full
reference for it (not read; unverified). -/
noncomputable def covariateMean (T : Finset ι) (X : ι → κ → ℝ) : κ → ℝ :=
  (#T : ℝ)⁻¹ • ∑ i ∈ T, X i

/-- **Scaled covariance matrix of a set of units.** For a set $T$ of units with covariate vectors
$X_i$ and mean covariate vector $\bar X_T$ (`covariateMean`), the matrix
$\sum_{i \in T} (X_i - \bar X_T)(X_i - \bar X_T)^\top$. For the set $S$ of treated units and its
complement $S^c$ these are the scaled within-group covariance matrices $S_t$ and $S_c$.

Source: as defined on the repository page `uri-weight.md` in the folder
`regression-adjustment-and-implied-weights/` of
`graph/roadmap/Biology/statistical-genetics/semiparametric-and-rank-based-methods/`, which
credits A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629 (Section 3, Proposition 1), and gives no full
reference for it (not read; unverified). -/
noncomputable def covariateScatter (T : Finset ι) (X : ι → κ → ℝ) : Matrix κ κ ℝ :=
  ∑ i ∈ T, vecMulVec (X i - covariateMean T X) (X i - covariateMean T X)

section Definitions

variable [Fintype ι]

/-- **Full-sample covariate mean.** For $n$ units with covariate vectors $X_i$, the full-sample
mean $\bar X = n^{-1} \sum_i X_i$. With no units it is $0$.

Source: as defined on the repository page `uri-weight.md` in the folder
`regression-adjustment-and-implied-weights/` of
`graph/roadmap/Biology/statistical-genetics/semiparametric-and-rank-based-methods/`, which
credits A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629 (Section 3, Proposition 1), and gives no full
reference for it (not read; unverified). -/
noncomputable def pooledMean (X : ι → κ → ℝ) : κ → ℝ :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, X i

variable [DecidableEq ι] [Fintype κ]

-- The residual sum of squares `∑ᵢ (Y i - (μ + βᵀ * X i + τ * Z_i)) ^ 2` of the regression of `Y`
-- on `(1, X i, Z_i)` at `θ = (μ, β, τ)`, where `Z_i = 1` for `i ∈ S` and `Z_i = 0` otherwise.
noncomputable def uriRSS (S : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ) (θ : ℝ × (κ → ℝ) × ℝ) : ℝ :=
  ∑ i, (Y i - (θ.1 + θ.2.1 ⬝ᵥ X i + θ.2.2 * (if i ∈ S then 1 else 0))) ^ 2

variable [DecidableEq κ]

/-- **Single-regression implied weights.** Let the units form a finite type `ι` with `n`
elements, let `S` be the set of treated units, so that the treatment indicator is `Z_i = 1` for
`i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`, and let `X i ∈ ℝ^κ` be the covariate vectors. Write
`n_t = #S` and `n_c = #Sᶜ`; `X̄_t` and `X̄_c` for the means of the `X i` over `S` and over `Sᶜ`;
`X̄ = n⁻¹ * ∑ᵢ X i` for the full-sample mean; and `S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ`
and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ` for the scaled within-group covariance
matrices. The single-regression (uniregression imputation, URI) implied weight of unit `i` is
* `w_i = 1 / n_t + (n / n_c) * (X i - X̄_t)ᵀ * (S_t + S_c)⁻¹ * (X̄ - X̄_t)` for `i ∈ S`;
* `w_i = 1 / n_c + (n / n_t) * (X i - X̄_c)ᵀ * (S_t + S_c)⁻¹ * (X̄ - X̄_c)` for `i ∈ Sᶜ`.

Outside the intended domain (nonempty groups, `S_t + S_c` invertible) Lean's conventions apply:
`1 / 0 = 0`, the mean of an empty group is `0`, and a singular matrix has inverse `0`.

Source: A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629, Section 3, Proposition 1. -/
noncomputable def uriWeight (S : Finset ι) (X : ι → κ → ℝ) (i : ι) : ℝ :=
  if i ∈ S then
    1 / (#S : ℝ) + Fintype.card ι / (#Sᶜ : ℝ) * ((X i - covariateMean S X) ⬝ᵥ
      (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ (pooledMean X - covariateMean S X))
  else
    1 / (#Sᶜ : ℝ) + Fintype.card ι / (#S : ℝ) * ((X i - covariateMean Sᶜ X) ⬝ᵥ
      (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ (pooledMean X - covariateMean Sᶜ X))

/-- **Two-regression implied weights.** Let the units form a finite type `ι`, let `S` be the set
of treated units (treatment indicator `Z_i = 1` for `i ∈ S` and `Z_i = 0` for `i ∈ Sᶜ`), let
`X i ∈ ℝ^κ` be the covariate vectors, and let `x ∈ ℝ^κ` be a covariate profile. Write `n_t = #S`
and `n_c = #Sᶜ`; `X̄_t` and `X̄_c` for the means of the `X i` over `S` and over `Sᶜ`; and
`S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ`
for the scaled within-group covariance matrices. The two-regression (multi-regression
imputation, MRI) implied weight of unit `i` at `x` is
* `w_i(x) = 1 / n_t + (X i - X̄_t)ᵀ * S_t⁻¹ * (x - X̄_t)` for `i ∈ S`;
* `w_i(x) = 1 / n_c + (X i - X̄_c)ᵀ * S_c⁻¹ * (x - X̄_c)` for `i ∈ Sᶜ`.

Outside the intended domain (nonempty groups, `S_t` and `S_c` invertible) Lean's conventions
apply: `1 / 0 = 0`, the mean of an empty group is `0`, and a singular matrix has inverse `0`.

Source: A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629, Section 3, Proposition 2. -/
noncomputable def mriWeight (S : Finset ι) (X : ι → κ → ℝ) (x : κ → ℝ) (i : ι) : ℝ :=
  if i ∈ S then
    1 / (#S : ℝ) + (X i - covariateMean S X) ⬝ᵥ (covariateScatter S X)⁻¹ *ᵥ (x - covariateMean S X)
  else
    1 / (#Sᶜ : ℝ) +
      (X i - covariateMean Sᶜ X) ⬝ᵥ (covariateScatter Sᶜ X)⁻¹ *ᵥ (x - covariateMean Sᶜ X)

-- The covariate profile `x* = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c`.
noncomputable def uriProfile (S : Finset ι) (X : ι → κ → ℝ) : κ → ℝ :=
  (covariateScatter Sᶜ X * (covariateScatter S X + covariateScatter Sᶜ X)⁻¹) *ᵥ
      covariateMean S X +
    (covariateScatter S X * (covariateScatter S X + covariateScatter Sᶜ X)⁻¹) *ᵥ
      covariateMean Sᶜ X

end Definitions

section Means

variable (X : ι → κ → ℝ)

-- `#T • X̄_T = ∑_{i ∈ T} X i`, also for `T = ∅`.
theorem card_smul_covariateMean (T : Finset ι) :
    (#T : ℝ) • covariateMean T X = ∑ i ∈ T, X i := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp [covariateMean]
  · rw [covariateMean, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hT.card_pos.ne'),
      one_smul]

-- The deviations from a group mean sum to zero.
theorem sum_sub_covariateMean (T : Finset ι) : ∑ i ∈ T, (X i - covariateMean T X) = 0 := by
  rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, card_smul_covariateMean, sub_self]

-- The deviations from a group mean sum to zero along every direction `v`.
theorem sum_sub_covariateMean_dotProduct [Fintype κ] (T : Finset ι) (v : κ → ℝ) :
    ∑ i ∈ T, (X i - covariateMean T X) ⬝ᵥ v = 0 := by
  rw [← sum_dotProduct, sum_sub_covariateMean, zero_dotProduct]

-- `S_T * v = ∑_{i ∈ T} ((X i - X̄_T) ⬝ v) • (X i - X̄_T)`.
theorem covariateScatter_mulVec [Fintype κ] (T : Finset ι) (v : κ → ℝ) :
    covariateScatter T X *ᵥ v =
      ∑ i ∈ T, ((X i - covariateMean T X) ⬝ᵥ v) • (X i - covariateMean T X) := by
  simp only [covariateScatter, sum_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- `S_T * v = 0` when `v` is orthogonal to every deviation `X i - X̄_T`, `i ∈ T`. -/
private theorem covariateScatter_mulVec_eq_zero [Fintype κ] {T : Finset ι} {v : κ → ℝ}
    (h : ∀ i ∈ T, (X i - covariateMean T X) ⬝ᵥ v = 0) : covariateScatter T X *ᵥ v = 0 := by
  rw [covariateScatter_mulVec]
  exact sum_eq_zero fun i hi => by rw [h i hi, zero_smul]

-- `S_T * v = ∑_{i ∈ T} ((X i - X̄_T) ⬝ v) • X i`.
theorem covariateScatter_mulVec_eq_sum_smul [Fintype κ] (T : Finset ι) (v : κ → ℝ) :
    covariateScatter T X *ᵥ v = ∑ i ∈ T, ((X i - covariateMean T X) ⬝ᵥ v) • X i := by
  have h : ∑ i ∈ T, ((X i - covariateMean T X) ⬝ᵥ v) • X i =
      ∑ i ∈ T, ((X i - covariateMean T X) ⬝ᵥ v) • (X i - covariateMean T X) +
        (∑ i ∈ T, (X i - covariateMean T X) ⬝ᵥ v) • covariateMean T X := by
    rw [sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← smul_add, sub_add_cancel]
  rw [h, sum_sub_covariateMean_dotProduct, zero_smul, add_zero, covariateScatter_mulVec]

-- A scaled covariance matrix is positive semidefinite.
theorem posSemidef_covariateScatter (T : Finset ι) :
    (covariateScatter T X).PosSemidef :=
  posSemidef_sum T fun i _ => by
    simpa using posSemidef_vecMulVec_self_star (X i - covariateMean T X)

-- If `S_T` is invertible, so is `S_T + S_U`: a positive definite plus a positive semidefinite
-- matrix is positive definite.
theorem isUnit_covariateScatter_add [Fintype κ] [DecidableEq κ] {T : Finset ι} (U : Finset ι)
    (h : IsUnit (covariateScatter T X)) :
    IsUnit (covariateScatter T X + covariateScatter U X) :=
  (((posSemidef_covariateScatter X T).posDef_iff_isUnit.2 h).add_posSemidef
    (posSemidef_covariateScatter X U)).isUnit

-- If the weights `w` are affine in the centered covariates on `T`, with intercept `1 / #T`,
-- their weighted covariate sum is `X̄_T + S_T g`.
theorem sum_smul_eq_of_eq_add [Fintype κ] (T : Finset ι) (w : ι → ℝ) (g : κ → ℝ)
    (hw : ∀ i ∈ T, w i = 1 / (#T : ℝ) + (X i - covariateMean T X) ⬝ᵥ g) :
    ∑ i ∈ T, w i • X i = covariateMean T X + covariateScatter T X *ᵥ g := by
  calc ∑ i ∈ T, w i • X i
      = ∑ i ∈ T, ((1 / (#T : ℝ)) • X i + ((X i - covariateMean T X) ⬝ᵥ g) • X i) :=
        sum_congr rfl fun i hi => by rw [hw i hi, add_smul]
    _ = covariateMean T X + covariateScatter T X *ᵥ g := by
        rw [sum_add_distrib, ← smul_sum, covariateScatter_mulVec_eq_sum_smul, one_div]
        rfl

-- Under the same hypothesis, and `T` nonempty, the weights sum to one over `T`.
theorem sum_eq_one_of_eq_add [Fintype κ] {T : Finset ι} (hT : T.Nonempty) (w : ι → ℝ)
    (g : κ → ℝ) (hw : ∀ i ∈ T, w i = 1 / (#T : ℝ) + (X i - covariateMean T X) ⬝ᵥ g) :
    ∑ i ∈ T, w i = 1 := by
  rw [sum_congr rfl hw, sum_add_distrib, sum_sub_covariateMean_dotProduct, add_zero, sum_const,
    nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.2 hT.card_pos.ne')]

end Means

section Weights

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (X : ι → κ → ℝ) {S : Finset ι}

omit [Fintype κ] [DecidableEq κ] in
-- The full-sample mean is `n⁻¹ • (n_t • X̄_t + n_c • X̄_c)`, as the source defines it.
theorem pooledMean_eq (S : Finset ι) :
    pooledMean X = (Fintype.card ι : ℝ)⁻¹ •
      ((#S : ℝ) • covariateMean S X + (#Sᶜ : ℝ) • covariateMean Sᶜ X) := by
  rw [pooledMean, card_smul_covariateMean, card_smul_covariateMean, sum_add_sum_compl]

omit [Fintype κ] [DecidableEq κ] in
-- `(n / n_c) • (X̄ - X̄_t) = X̄_c - X̄_t`, when the control group is nonempty.
theorem card_div_smul_pooledMean_sub (hSc : Sᶜ.Nonempty) :
    ((Fintype.card ι : ℝ) / #Sᶜ) • (pooledMean X - covariateMean S X) =
      covariateMean Sᶜ X - covariateMean S X := by
  have hc : (#Sᶜ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hSc.card_pos.ne'
  have hcard : (Fintype.card ι : ℝ) = #S + #Sᶜ := by
    exact_mod_cast (card_add_card_compl S).symm
  have hn : (#S : ℝ) + #Sᶜ ≠ 0 := by positivity
  rw [pooledMean_eq X S, hcard]
  ext j
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

-- The treated weights are `1 / n_t + (X i - X̄_t) ⬝ γ`, with `γ = (S_t + S_c)⁻¹ * (X̄_c - X̄_t)`.
theorem uriWeight_of_mem (hSc : Sᶜ.Nonempty) {i : ι} (hi : i ∈ S) :
    uriWeight S X i = 1 / (#S : ℝ) + (X i - covariateMean S X) ⬝ᵥ
      (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X) := by
  rw [uriWeight, ite_eq_left hi, ← card_div_smul_pooledMean_sub X hSc, mulVec_smul,
    dotProduct_smul, smul_eq_mul]

-- The control weights are `1 / n_c - (X i - X̄_c) ⬝ γ`.
theorem uriWeight_of_notMem (hS : S.Nonempty) {i : ι} (hi : i ∉ S) :
    uriWeight S X i = 1 / (#Sᶜ : ℝ) - (X i - covariateMean Sᶜ X) ⬝ᵥ
      (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X) := by
  have h := card_div_smul_pooledMean_sub X (S := Sᶜ) (by rwa [compl_compl])
  rw [compl_compl] at h
  rw [uriWeight, ite_eq_right hi, ← neg_sub (covariateMean S X), mulVec_neg, dotProduct_neg,
    sub_neg_eq_add, ← h, mulVec_smul, dotProduct_smul, smul_eq_mul]

-- The control weights are `1 / n_c + (X i - X̄_c) ⬝ (-γ)`.
theorem uriWeight_of_mem_compl (hS : S.Nonempty) {i : ι} (hi : i ∈ Sᶜ) :
    uriWeight S X i = 1 / (#Sᶜ : ℝ) + (X i - covariateMean Sᶜ X) ⬝ᵥ
      -((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X)) := by
  rw [uriWeight_of_notMem X hS (mem_compl.1 hi), dotProduct_neg, sub_eq_add_neg]

-- The treated weights sum to one.
theorem sum_uriWeight_of_mem (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∑ i ∈ S, uriWeight S X i = 1 :=
  sum_eq_one_of_eq_add X hS _ _ fun _ hi => uriWeight_of_mem X hSc hi

-- The control weights sum to one.
theorem sum_uriWeight_of_compl (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    ∑ i ∈ Sᶜ, uriWeight S X i = 1 :=
  sum_eq_one_of_eq_add X hSc _ _ fun _ hi => uriWeight_of_mem_compl X hS hi

-- The weighted treated covariate sum is `X̄_t + S_t * γ`.
theorem sum_uriWeight_smul_of_mem (hSc : Sᶜ.Nonempty) :
    ∑ i ∈ S, uriWeight S X i • X i = covariateMean S X + covariateScatter S X *ᵥ
      ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X)) :=
  sum_smul_eq_of_eq_add X S _ _ fun _ hi => uriWeight_of_mem X hSc hi

-- The weighted control covariate sum is `X̄_c - S_c * γ`.
theorem sum_uriWeight_smul_of_compl (hS : S.Nonempty) :
    ∑ i ∈ Sᶜ, uriWeight S X i • X i = covariateMean Sᶜ X - covariateScatter Sᶜ X *ᵥ
      ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X)) := by
  rw [sum_smul_eq_of_eq_add X Sᶜ _ _ fun _ hi => uriWeight_of_mem_compl X hS hi, mulVec_neg,
    ← sub_eq_add_neg]

/-- If `A = S_t + S_c` is invertible, then `S_t * A⁻¹ * u = u - S_c * A⁻¹ * u` for every `u`. -/
private theorem covariateScatter_mulVec_inv_mulVec
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) (u : κ → ℝ) :
    covariateScatter S X *ᵥ ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ u) =
      u - covariateScatter Sᶜ X *ᵥ ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ u) := by
  rw [eq_sub_iff_add_eq, ← add_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA), one_mulVec]

-- `x* = X̄_t + S_t * γ`.
theorem uriProfile_eq_add (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) :
    uriProfile S X = covariateMean S X + covariateScatter S X *ᵥ
      ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X)) := by
  rw [uriProfile, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub,
    covariateScatter_mulVec_inv_mulVec X hA (covariateMean S X)]
  abel

-- `x* = X̄_c - S_c * γ`.
theorem uriProfile_eq_sub (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) :
    uriProfile S X = covariateMean Sᶜ X - covariateScatter Sᶜ X *ᵥ
      ((covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
        (covariateMean Sᶜ X - covariateMean S X)) := by
  rw [uriProfile, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub, mulVec_sub,
    covariateScatter_mulVec_inv_mulVec X hA (covariateMean Sᶜ X)]
  abel

-- Balance: the weighted treated covariate sum is `x*`.
theorem sum_uriWeight_smul_of_mem_eq_uriProfile (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) :
    ∑ i ∈ S, uriWeight S X i • X i = uriProfile S X := by
  rw [sum_uriWeight_smul_of_mem X hSc, uriProfile_eq_add X hA]

-- Balance: the weighted control covariate sum is `x*`.
theorem sum_uriWeight_smul_of_compl_eq_uriProfile (hS : S.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) :
    ∑ i ∈ Sᶜ, uriWeight S X i • X i = uriProfile S X := by
  rw [sum_uriWeight_smul_of_compl X hS, uriProfile_eq_sub X hA]

-- The URI weights are the MRI weights at `x*`.
theorem uriWeight_eq_mriWeight_uriProfile (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (ht : IsUnit (covariateScatter S X)) (hc : IsUnit (covariateScatter Sᶜ X)) (i : ι) :
    uriWeight S X i = mriWeight S X (uriProfile S X) i := by
  have hA := isUnit_covariateScatter_add X Sᶜ ht
  by_cases hi : i ∈ S
  · rw [uriWeight_of_mem X hSc hi, mriWeight, ite_eq_left hi, uriProfile_eq_add X hA,
      add_sub_cancel_left, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 ht),
      one_mulVec]
  · rw [uriWeight_of_notMem X hS hi, mriWeight, ite_eq_right hi, uriProfile_eq_sub X hA,
      sub_sub_cancel_left, mulVec_neg, mulVec_mulVec,
      nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hc), one_mulVec, dotProduct_neg,
      sub_eq_add_neg]

-- The weights are uniform (`1 / n_t` on `S`, `1 / n_c` on `Sᶜ`) exactly when `X̄_t = X̄_c`.
theorem uriWeight_uniform_iff (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) :
    ((∀ i ∈ S, uriWeight S X i = 1 / (#S : ℝ)) ∧ ∀ i ∈ Sᶜ, uriWeight S X i = 1 / (#Sᶜ : ℝ)) ↔
      covariateMean S X = covariateMean Sᶜ X := by
  have hA' := (isUnit_iff_isUnit_det _).1 hA
  obtain ⟨γ, hγ⟩ : ∃ γ, (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
      (covariateMean Sᶜ X - covariateMean S X) = γ := ⟨_, rfl⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hS0 : covariateScatter S X *ᵥ γ = 0 :=
      covariateScatter_mulVec_eq_zero X fun i hi => by
        have h := h1 i hi
        rwa [uriWeight_of_mem X hSc hi, hγ, add_eq_left] at h
    have hc0 : covariateScatter Sᶜ X *ᵥ γ = 0 :=
      covariateScatter_mulVec_eq_zero X fun i hi => by
        have h := h2 i hi
        rwa [uriWeight_of_notMem X hS (mem_compl.1 hi), hγ, sub_eq_self] at h
    have h0 : covariateMean Sᶜ X - covariateMean S X = 0 := by
      calc covariateMean Sᶜ X - covariateMean S X
          = (covariateScatter S X + covariateScatter Sᶜ X) *ᵥ γ := by
            rw [← hγ, mulVec_mulVec, mul_nonsing_inv _ hA', one_mulVec]
        _ = 0 := by rw [add_mulVec, hS0, hc0, add_zero]
    exact (sub_eq_zero.1 h0).symm
  · intro h
    have hγ0 : γ = 0 := by rw [← hγ, h, sub_self, mulVec_zero]
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [uriWeight_of_mem X hSc hi, hγ, hγ0, dotProduct_zero, add_zero]
    · rw [uriWeight_of_notMem X hS (mem_compl.1 hi), hγ, hγ0, dotProduct_zero, sub_zero]

end Weights

section LeastSquares

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (X : ι → κ → ℝ) {S : Finset ι}

-- The fitted value `μ + βᵀ * X i + τ * Z_i` at `θ = (μ, β, τ)`.
private noncomputable def fitted (S : Finset ι) (X : ι → κ → ℝ) (θ : ℝ × (κ → ℝ) × ℝ) (i : ι) :
    ℝ :=
  θ.1 + θ.2.1 ⬝ᵥ X i + θ.2.2 * (if i ∈ S then 1 else 0)

omit [DecidableEq κ] in
-- The residual sum of squares in terms of the fitted values.
private theorem uriRSS_eq (Y : ι → ℝ) (θ : ℝ × (κ → ℝ) × ℝ) :
    uriRSS S X Y θ = ∑ i, (Y i - fitted S X θ i) ^ 2 := rfl

-- The slope `(S_t + S_c)⁻¹ * ∑ᵢ Y i • (X i - X̄_{g(i)})` of the explicit least squares fit, where
-- `g(i)` is the group of `i`.
private noncomputable def fitSlope (S : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ) : κ → ℝ :=
  (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
    (∑ i ∈ S, Y i • (X i - covariateMean S X) + ∑ i ∈ Sᶜ, Y i • (X i - covariateMean Sᶜ X))

-- The explicit least squares fit: the within-group slope and the group intercepts.
private noncomputable def fitCoef (S : Finset ι) (X : ι → κ → ℝ) (Y : ι → ℝ) :
    ℝ × (κ → ℝ) × ℝ :=
  ((Sᶜ).expect Y - fitSlope S X Y ⬝ᵥ covariateMean Sᶜ X, fitSlope S X Y,
    S.expect Y - (Sᶜ).expect Y - fitSlope S X Y ⬝ᵥ (covariateMean S X - covariateMean Sᶜ X))

-- The residual of the explicit fit at a treated unit.
private theorem res_fitCoef_of_mem (Y : ι → ℝ) {i : ι} (hi : i ∈ S) :
    Y i - fitted S X (fitCoef S X Y) i =
      Y i - S.expect Y - fitSlope S X Y ⬝ᵥ (X i - covariateMean S X) := by
  simp only [fitted, fitCoef, ite_eq_left hi, dotProduct_sub]
  ring

-- The residual of the explicit fit at a control unit.
private theorem res_fitCoef_of_notMem (Y : ι → ℝ) {i : ι} (hi : i ∉ S) :
    Y i - fitted S X (fitCoef S X Y) i =
      Y i - (Sᶜ).expect Y - fitSlope S X Y ⬝ᵥ (X i - covariateMean Sᶜ X) := by
  simp only [fitted, fitCoef, ite_eq_right hi, dotProduct_sub]
  ring

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
-- Residuals from a group's outcome and covariate means sum to zero over the group.
theorem sum_sub_expect_sub_dotProduct_sub_covariateMean (T : Finset ι) (Y : ι → ℝ) (b : κ → ℝ) :
    ∑ i ∈ T, (Y i - T.expect Y - b ⬝ᵥ (X i - covariateMean T X)) = 0 := by
  rw [sum_sub_distrib, sum_sub_distrib, ← dotProduct_sum, sum_sub_covariateMean, dotProduct_zero,
    sub_zero, sum_const, card_smul_expect, sub_self]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
-- Their covariate-weighted sum over the group.
theorem sum_sub_expect_sub_dotProduct_sub_covariateMean_smul (T : Finset ι) (Y : ι → ℝ)
    (b : κ → ℝ) :
    ∑ i ∈ T, (Y i - T.expect Y - b ⬝ᵥ (X i - covariateMean T X)) • X i =
      ∑ i ∈ T, Y i • (X i - covariateMean T X) - covariateScatter T X *ᵥ b := by
  have h1 : ∀ i, (Y i - T.expect Y - b ⬝ᵥ (X i - covariateMean T X)) • X i =
      (Y i - T.expect Y - b ⬝ᵥ (X i - covariateMean T X)) • (X i - covariateMean T X) +
        (Y i - T.expect Y - b ⬝ᵥ (X i - covariateMean T X)) • covariateMean T X :=
    fun i => by rw [← smul_add, sub_add_cancel]
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib, ← sum_smul,
    sum_sub_expect_sub_dotProduct_sub_covariateMean X T, zero_smul, add_zero,
    covariateScatter_mulVec]
  simp only [sub_smul, sum_sub_distrib]
  rw [← smul_sum, sum_sub_covariateMean, smul_zero, sub_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [dotProduct_comm]

-- The explicit fit solves the normal equations.
private theorem normal_fitCoef (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X))
    (Y : ι → ℝ) :
    (∑ i, (Y i - fitted S X (fitCoef S X Y) i) = 0) ∧
      (∑ i, (Y i - fitted S X (fitCoef S X Y) i) • X i = 0) ∧
      ∑ i ∈ S, (Y i - fitted S X (fitCoef S X Y) i) = 0 := by
  have hA' := (isUnit_iff_isUnit_det _).1 hA
  have h3 : ∑ i ∈ S, (Y i - fitted S X (fitCoef S X Y) i) = 0 := by
    rw [sum_congr rfl fun i hi => res_fitCoef_of_mem X Y hi]
    exact sum_sub_expect_sub_dotProduct_sub_covariateMean X S Y _
  have h3c : ∑ i ∈ Sᶜ, (Y i - fitted S X (fitCoef S X Y) i) = 0 := by
    rw [sum_congr rfl fun i hi => res_fitCoef_of_notMem X Y (mem_compl.1 hi)]
    exact sum_sub_expect_sub_dotProduct_sub_covariateMean X Sᶜ Y _
  refine ⟨by rw [← sum_add_sum_compl S, h3, h3c, add_zero], ?_, h3⟩
  have hS2 : ∑ i ∈ S, (Y i - fitted S X (fitCoef S X Y) i) • X i =
      ∑ i ∈ S, (Y i - S.expect Y - fitSlope S X Y ⬝ᵥ (X i - covariateMean S X)) • X i :=
    sum_congr rfl fun i hi => by rw [res_fitCoef_of_mem X Y hi]
  have hC2 : ∑ i ∈ Sᶜ, (Y i - fitted S X (fitCoef S X Y) i) • X i =
      ∑ i ∈ Sᶜ, (Y i - (Sᶜ).expect Y - fitSlope S X Y ⬝ᵥ (X i - covariateMean Sᶜ X)) • X i :=
    sum_congr rfl fun i hi => by rw [res_fitCoef_of_notMem X Y (mem_compl.1 hi)]
  rw [← sum_add_sum_compl S, hS2, hC2, sum_sub_expect_sub_dotProduct_sub_covariateMean_smul X S,
    sum_sub_expect_sub_dotProduct_sub_covariateMean_smul X Sᶜ, sub_add_sub_comm, ← add_mulVec,
    fitSlope, mulVec_mulVec, mul_nonsing_inv _ hA', one_mulVec, sub_self]

-- Pythagoras: from a solution of the normal equations, the residual sum of squares grows by the
-- squared change of the fitted values.
omit [DecidableEq κ] in
private theorem uriRSS_eq_add_of_normal (Y : ι → ℝ) (θ₀ θ : ℝ × (κ → ℝ) × ℝ)
    (h1 : ∑ i, (Y i - fitted S X θ₀ i) = 0) (h2 : ∑ i, (Y i - fitted S X θ₀ i) • X i = 0)
    (h3 : ∑ i ∈ S, (Y i - fitted S X θ₀ i) = 0) :
    uriRSS S X Y θ = uriRSS S X Y θ₀ + ∑ i, (fitted S X θ i - fitted S X θ₀ i) ^ 2 := by
  have hcross : ∑ i, (Y i - fitted S X θ₀ i) * (fitted S X θ i - fitted S X θ₀ i) = 0 := by
    have h : ∀ i, (Y i - fitted S X θ₀ i) * (fitted S X θ i - fitted S X θ₀ i) =
        (θ.1 - θ₀.1) * (Y i - fitted S X θ₀ i) +
          (θ.2.1 - θ₀.2.1) ⬝ᵥ ((Y i - fitted S X θ₀ i) • X i) +
            (θ.2.2 - θ₀.2.2) * (if i ∈ S then Y i - fitted S X θ₀ i else 0) := by
      intro i
      simp only [fitted, dotProduct_smul, smul_eq_mul, sub_dotProduct]
      split_ifs <;> ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, sum_add_distrib, ← mul_sum,
      ← dotProduct_sum, ← mul_sum, sum_ite_mem, univ_inter, h1, h2, h3, mul_zero, dotProduct_zero,
      mul_zero, add_zero, add_zero]
  have hpt : ∀ i, (Y i - fitted S X θ i) ^ 2 = (Y i - fitted S X θ₀ i) ^ 2 +
      (fitted S X θ i - fitted S X θ₀ i) ^ 2 -
        2 * ((Y i - fitted S X θ₀ i) * (fitted S X θ i - fitted S X θ₀ i)) :=
    fun i => by ring
  rw [uriRSS_eq, uriRSS_eq, sum_congr rfl fun i _ => hpt i, sum_sub_distrib, sum_add_distrib,
    ← mul_sum, hcross, mul_zero, sub_zero]

-- With both groups nonempty and `S_t + S_c` invertible, the fitted values determine the
-- coefficients: the design `(1, X, Z)` has full column rank.
private theorem eq_of_fitted_eq (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) {θ θ' : ℝ × (κ → ℝ) × ℝ}
    (h : ∀ i, fitted S X θ i = fitted S X θ' i) : θ = θ' := by
  have key : ∀ (T : Finset ι) (k : ℝ), T.Nonempty →
      (∀ i ∈ T, (θ.2.1 - θ'.2.1) ⬝ᵥ X i = k) → covariateScatter T X *ᵥ (θ.2.1 - θ'.2.1) = 0 := by
    intro T k hT hk
    have hm : (θ.2.1 - θ'.2.1) ⬝ᵥ covariateMean T X = k := by
      rw [covariateMean, dotProduct_smul, dotProduct_sum, sum_congr rfl hk, sum_const,
        nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.2 hT.card_pos.ne'), one_mul]
    exact covariateScatter_mulVec_eq_zero X fun i hi => by
      rw [dotProduct_comm, dotProduct_sub, hk i hi, hm, sub_self]
  have hpt (i : ι) : (θ.2.1 - θ'.2.1) ⬝ᵥ X i =
      θ'.1 - θ.1 + (θ'.2.2 - θ.2.2) * (if i ∈ S then 1 else 0) := by
    have := h i
    simp only [fitted, sub_dotProduct] at this ⊢
    linarith
  have hbS := key S (θ'.1 - θ.1 + (θ'.2.2 - θ.2.2)) hS fun i hi => by
    rw [hpt i, ite_eq_left hi, mul_one]
  have hbC := key Sᶜ (θ'.1 - θ.1) hSc fun i hi => by
    rw [hpt i, ite_eq_right (mem_compl.1 hi), mul_zero, add_zero]
  have hb : θ.2.1 - θ'.2.1 = 0 := by
    apply mulVec_injective_iff_isUnit.2 hA
    rw [add_mulVec, hbS, hbC, add_zero, mulVec_zero]
  obtain ⟨j, hj⟩ := hSc
  obtain ⟨i, hi⟩ := hS
  have hj' := hpt j
  rw [hb, zero_dotProduct, ite_eq_right (mem_compl.1 hj), mul_zero, add_zero] at hj'
  have hi' := hpt i
  rw [hb, zero_dotProduct, ite_eq_left hi, mul_one, ← hj', zero_add] at hi'
  exact Prod.ext (by linarith) (Prod.ext (sub_eq_zero.1 hb) (by linarith))

-- From the normal equations, the treatment coefficient is the weighted difference.
private theorem coef_eq_of_normal (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) (Y : ι → ℝ)
    (θ : ℝ × (κ → ℝ) × ℝ) (h1 : ∑ i, (Y i - fitted S X θ i) = 0)
    (h2 : ∑ i, (Y i - fitted S X θ i) • X i = 0) (h3 : ∑ i ∈ S, (Y i - fitted S X θ i) = 0) :
    θ.2.2 = ∑ i ∈ S, uriWeight S X i * Y i - ∑ i ∈ Sᶜ, uriWeight S X i * Y i := by
  obtain ⟨γ, hγ⟩ : ∃ γ, (covariateScatter S X + covariateScatter Sᶜ X)⁻¹ *ᵥ
      (covariateMean Sᶜ X - covariateMean S X) = γ := ⟨_, rfl⟩
  have h3c : ∑ i ∈ Sᶜ, (Y i - fitted S X θ i) = 0 := by
    rw [← sum_add_sum_compl S, h3, zero_add] at h1
    exact h1
  -- weighted residual sums
  have haff : ∀ (T : Finset ι) (c : ℝ) (m g : κ → ℝ), ∑ i ∈ T, (Y i - fitted S X θ i) = 0 →
      ∑ i ∈ T, (c + (X i - m) ⬝ᵥ g) * (Y i - fitted S X θ i) =
        ∑ i ∈ T, (X i ⬝ᵥ g) * (Y i - fitted S X θ i) := by
    intro T c m g hT
    have h : ∀ i, (c + (X i - m) ⬝ᵥ g) * (Y i - fitted S X θ i) =
        (X i ⬝ᵥ g) * (Y i - fitted S X θ i) + (c - m ⬝ᵥ g) * (Y i - fitted S X θ i) := by
      intro i
      rw [sub_dotProduct]
      ring
    rw [sum_congr rfl fun i _ => h i, sum_add_distrib, ← mul_sum, hT, mul_zero, add_zero]
  have hwS : ∑ i ∈ S, uriWeight S X i * (Y i - fitted S X θ i) =
      ∑ i ∈ S, (X i ⬝ᵥ γ) * (Y i - fitted S X θ i) := by
    rw [← haff S (1 / (#S : ℝ)) (covariateMean S X) γ h3]
    exact sum_congr rfl fun i hi => by rw [uriWeight_of_mem X hSc hi, hγ]
  have hwC : ∑ i ∈ Sᶜ, uriWeight S X i * (Y i - fitted S X θ i) =
      ∑ i ∈ Sᶜ, (X i ⬝ᵥ -γ) * (Y i - fitted S X θ i) := by
    rw [← haff Sᶜ (1 / (#Sᶜ : ℝ)) (covariateMean Sᶜ X) (-γ) h3c]
    exact sum_congr rfl fun i hi => by rw [uriWeight_of_mem_compl X hS hi, hγ]
  have hres : ∑ i ∈ S, uriWeight S X i * (Y i - fitted S X θ i) -
      ∑ i ∈ Sᶜ, uriWeight S X i * (Y i - fitted S X θ i) = 0 := by
    have hdot : ∑ i, (X i ⬝ᵥ γ) * (Y i - fitted S X θ i) =
        (∑ i, (Y i - fitted S X θ i) • X i) ⬝ᵥ γ := by
      rw [sum_dotProduct]
      exact sum_congr rfl fun i _ => by rw [smul_dotProduct, smul_eq_mul, mul_comm]
    rw [hwS, hwC]
    simp only [dotProduct_neg, neg_mul, sum_neg_distrib, sub_neg_eq_add]
    rw [sum_add_sum_compl, hdot, h2, zero_dotProduct]
  -- weighted fitted sums
  have hsplit : ∀ T : Finset ι, ∑ i ∈ T, uriWeight S X i * Y i =
      ∑ i ∈ T, uriWeight S X i * fitted S X θ i +
        ∑ i ∈ T, uriWeight S X i * (Y i - fitted S X θ i) := by
    intro T
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hfS : ∑ i ∈ S, uriWeight S X i * fitted S X θ i =
      (θ.1 + θ.2.2) * ∑ i ∈ S, uriWeight S X i + θ.2.1 ⬝ᵥ ∑ i ∈ S, uriWeight S X i • X i := by
    rw [mul_sum, dotProduct_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [fitted, ite_eq_left hi, dotProduct_smul, smul_eq_mul]
    ring
  have hfC : ∑ i ∈ Sᶜ, uriWeight S X i * fitted S X θ i =
      θ.1 * ∑ i ∈ Sᶜ, uriWeight S X i + θ.2.1 ⬝ᵥ ∑ i ∈ Sᶜ, uriWeight S X i • X i := by
    rw [mul_sum, dotProduct_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [fitted, ite_eq_right (mem_compl.1 hi), dotProduct_smul, smul_eq_mul]
    ring
  rw [hsplit S, hsplit Sᶜ, hfS, hfC, sum_uriWeight_of_mem X hS hSc, sum_uriWeight_of_compl X hS hSc,
    sum_uriWeight_smul_of_mem_eq_uriProfile X hSc hA,
    sum_uriWeight_smul_of_compl_eq_uriProfile X hS hA]
  linarith

-- With both groups nonempty and `S_t + S_c` invertible, the least squares fit is unique.
theorem existsUnique_forall_uriRSS_le (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) (Y : ι → ℝ) :
    ∃! θ : ℝ × (κ → ℝ) × ℝ, ∀ θ', uriRSS S X Y θ ≤ uriRSS S X Y θ' := by
  obtain ⟨h1, h2, h3⟩ := normal_fitCoef X hA Y
  refine ⟨fitCoef S X Y, fun θ' => ?_, fun θ hθ => ?_⟩
  · rw [uriRSS_eq_add_of_normal X Y _ θ' h1 h2 h3]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)
  · have hle := hθ (fitCoef S X Y)
    rw [uriRSS_eq_add_of_normal X Y _ θ h1 h2 h3] at hle
    have hnn : ∀ i ∈ (univ : Finset ι),
        0 ≤ (fitted S X θ i - fitted S X (fitCoef S X Y) i) ^ 2 := fun i _ => sq_nonneg _
    have hsum : ∑ i, (fitted S X θ i - fitted S X (fitCoef S X Y) i) ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg hnn)
    refine eq_of_fitted_eq X hS hSc hA fun i => ?_
    have := (sum_eq_zero_iff_of_nonneg hnn).1 hsum i (mem_univ i)
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

-- Under the same hypotheses, the coefficient of `Z` in the least squares fit is the weighted
-- difference of the group outcomes.
theorem coef_eq_of_forall_uriRSS_le (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    (hA : IsUnit (covariateScatter S X + covariateScatter Sᶜ X)) (Y : ι → ℝ)
    {θ : ℝ × (κ → ℝ) × ℝ} (hθ : ∀ θ', uriRSS S X Y θ ≤ uriRSS S X Y θ') :
    θ.2.2 = ∑ i ∈ S, uriWeight S X i * Y i - ∑ i ∈ Sᶜ, uriWeight S X i * Y i := by
  obtain ⟨h1, h2, h3⟩ := normal_fitCoef X hA Y
  have hfit : θ = fitCoef S X Y := (existsUnique_forall_uriRSS_le X hS hSc hA Y).unique hθ
    fun θ' => by
      rw [uriRSS_eq_add_of_normal X Y _ θ' h1 h2 h3]
      exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)
  subst hfit
  exact coef_eq_of_normal X hS hSc hA Y _ h1 h2 h3

end LeastSquares

section Example

-- Four units and one covariate: treated covariates `0, 1`, control covariates `2, 3`. Then
-- `X̄_t = 1/2`, `X̄_c = 5/2`, `S_t = S_c = 1/2`, and the treated unit `0` has weight `-1/2`.
theorem exists_uriWeight_neg :
    ∃ (S : Finset (Fin 4)) (X : Fin 4 → Fin 1 → ℝ), S.Nonempty ∧ Sᶜ.Nonempty ∧
      IsUnit (covariateScatter S X) ∧ IsUnit (covariateScatter Sᶜ X) ∧
      ∃ i, uriWeight S X i < 0 := by
  let X : Fin 4 → Fin 1 → ℝ := fun i _ => ((i : ℕ) : ℝ)
  have hc : ({0, 1} : Finset (Fin 4))ᶜ = {2, 3} := by decide
  have hmS : covariateMean {0, 1} X = fun _ => 1 / 2 := by
    ext j
    simp [covariateMean, X]
  have hmC : covariateMean {2, 3} X = fun _ => 5 / 2 := by
    ext j
    simp [covariateMean, X]
    norm_num
  have hCS : covariateScatter {0, 1} X = of fun _ _ => 1 / 2 := by
    ext a b
    simp [covariateScatter, hmS, X, vecMulVec]
    norm_num
  have hCC : covariateScatter {2, 3} X = of fun _ _ => 1 / 2 := by
    ext a b
    simp [covariateScatter, hmC, X, vecMulVec]
    norm_num
  have hunit : IsUnit (of fun _ _ => (1 / 2 : ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [isUnit_iff_isUnit_det, det_unique]
    norm_num
  have hA : covariateScatter {0, 1} X + covariateScatter {2, 3} X = 1 := by
    rw [hCS, hCC]
    ext a b
    fin_cases a
    fin_cases b
    norm_num
  have hSc : ({0, 1} : Finset (Fin 4))ᶜ.Nonempty := ⟨2, by simp [hc]⟩
  refine ⟨{0, 1}, X, ⟨0, by simp⟩, hSc, by rw [hCS]; exact hunit, by rw [hc, hCC]; exact hunit,
    0, ?_⟩
  rw [uriWeight_of_mem X hSc (by simp), hc, hA, inv_one, one_mulVec, hmS, hmC]
  simp [X, dotProduct]
  norm_num

end Example

section Main

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Implied weights of the single-regression treatment-effect estimator.** Let the units form
a finite type `ι`, let `S` be the set of treated units (treatment indicator `Z_i = 1` for `i ∈ S`
and `Z_i = 0` for `i ∈ Sᶜ`), with `S` and `Sᶜ` nonempty, and let the covariate vectors
`X i ∈ ℝ^κ` have invertible scaled within-group covariance matrices
`S_t = ∑_{i ∈ S} (X i - X̄_t) * (X i - X̄_t)ᵀ` and `S_c = ∑_{i ∈ Sᶜ} (X i - X̄_c) * (X i - X̄_c)ᵀ`,
where `X̄_t` and `X̄_c` are the group means of the covariates. Let `w_i` be the single-regression
implied weights (`uriWeight`), and write `n_t = #S` and `n_c = #Sᶜ`. Then:
1. for every outcome vector `Y : ι → ℝ`, the residual sum of squares
   `∑ᵢ (Y i - (μ + βᵀ * X i + τ * Z_i)) ^ 2` of the regression of `Y` on `(1, X i, Z_i)` has
   exactly one minimizer `(μ, β, τ) ∈ ℝ × ℝ^κ × ℝ`, the ordinary least squares fit;
2. for every `Y`, the coefficient `τ̂` of `Z_i` in the least squares fit is
   `τ̂ = ∑_{i ∈ S} w_i * Y i - ∑_{i ∈ Sᶜ} w_i * Y i`; the weights are a function of `S` and `X`
   alone, so the same weights serve every outcome vector;
3. `∑_{i ∈ S} w_i = 1` and `∑_{i ∈ Sᶜ} w_i = 1`, so `τ̂` is a difference of Hájek
   (self-normalized) weighted means;
4. the weights are uniform, `w_i = 1 / n_t` for every `i ∈ S` and `w_i = 1 / n_c` for every
   `i ∈ Sᶜ`, if and only if `X̄_t = X̄_c`;
5. `w_i = w_i^MRI(x*)` for every unit `i`, where `w^MRI` are the two-regression implied weights
   (`mriWeight`) and `x* = S_c * (S_t + S_c)⁻¹ * X̄_t + S_t * (S_t + S_c)⁻¹ * X̄_c`;
6. the weights may be negative: some four units with one covariate satisfy the hypotheses above
   and have a negative weight.

Source: A. Chattopadhyay and J. R. Zubizarreta, *On the implied weights of linear regression for
causal inference*, Biometrika 110 (2023), 615–629: Section 3, Proposition 1 (clauses 2 and 3),
the remark after it (the weights do not depend on the outcomes), and the remarks after
Proposition 2 (clause 5, and uniform weights when `X̄_t = X̄_c`, the "if" direction of clause 4);
Section 4.1, Proposition 3(d) (clause 6). -/
theorem uniregression_implied_weights (S : Finset ι) (X : ι → κ → ℝ) (hS : S.Nonempty)
    (hSc : Sᶜ.Nonempty) (ht : IsUnit (covariateScatter S X))
    (hc : IsUnit (covariateScatter Sᶜ X)) :
    (∀ Y : ι → ℝ, ∃! θ : ℝ × (κ → ℝ) × ℝ, ∀ θ', uriRSS S X Y θ ≤ uriRSS S X Y θ') ∧
    (∀ (Y : ι → ℝ) (θ : ℝ × (κ → ℝ) × ℝ), (∀ θ', uriRSS S X Y θ ≤ uriRSS S X Y θ') →
      θ.2.2 = ∑ i ∈ S, uriWeight S X i * Y i - ∑ i ∈ Sᶜ, uriWeight S X i * Y i) ∧
    ∑ i ∈ S, uriWeight S X i = 1 ∧ ∑ i ∈ Sᶜ, uriWeight S X i = 1 ∧
    (((∀ i ∈ S, uriWeight S X i = 1 / (#S : ℝ)) ∧
        ∀ i ∈ Sᶜ, uriWeight S X i = 1 / (#Sᶜ : ℝ)) ↔
      covariateMean S X = covariateMean Sᶜ X) ∧
    (∀ i, uriWeight S X i = mriWeight S X (uriProfile S X) i) ∧
    ∃ (S' : Finset (Fin 4)) (X' : Fin 4 → Fin 1 → ℝ), S'.Nonempty ∧ S'ᶜ.Nonempty ∧
      IsUnit (covariateScatter S' X') ∧ IsUnit (covariateScatter S'ᶜ X') ∧
      ∃ i, uriWeight S' X' i < 0 := by
  have hA := isUnit_covariateScatter_add X Sᶜ ht
  exact ⟨existsUnique_forall_uriRSS_le X hS hSc hA,
    fun Y _ hθ => coef_eq_of_forall_uriRSS_le X hS hSc hA Y hθ, sum_uriWeight_of_mem X hS hSc,
    sum_uriWeight_of_compl X hS hSc, uriWeight_uniform_iff X hS hSc hA,
    uriWeight_eq_mriWeight_uriProfile X hS hSc ht hc, exists_uriWeight_neg⟩

end Main

end MathlibExt.Probability.Causality.RegressionImpliedWeights
