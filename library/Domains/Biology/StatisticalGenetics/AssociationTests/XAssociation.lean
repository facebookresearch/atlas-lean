/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.AssociationTests.GLMReparametrization

/-!
# Sex-stratified designs for X-chromosome association tests

Rows are ordered by sex. In both joint designs the first two columns are nuisance
columns and the remaining two blocks are the genetic effects being tested.

## References

* [Ruilin Bai and Bo Chen, *X-chromosome multilocus association studies for common and rare
  variants* (Section 3, Theorem 1 and Appendix A, numbering of arXiv:2511.18948)
  (not read; unverified)][baiChen2026xChromosome].
-/

public section

open Matrix MeasureTheory
open MathlibExt.Probability.Statistics.FisherInformation (lawOf)
open MathlibExt.Probability.Statistics.VectorInference (score)
open WantedExt.Biology.GLMReparametrizationWanted

namespace MathlibExt.Biology.StatisticalGenetics.XAssociation

variable {n m p s : ℕ}

/-- The design in one sex, with an intercept preceding the $p$ genetic covariates. -/
def stratumDesign (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin 1 ⊕ Fin p) ℝ :=
  of fun i => Sum.elim (fun _ => 1) (X i)

/-- Joint design for female and male genetic covariates $X_f,X_m$ with $p$ columns each.
The female rows are $(1,0,X_f,0)$. In interaction coordinates the male rows are
$(1,1,X_m,X_m)$; in stratified coordinates they are $(0,1,0,X_m)$. -/
def jointDesign (interaction : Bool) (Xf : Matrix (Fin n) (Fin p) ℝ)
    (Xm : Matrix (Fin m) (Fin p) ℝ) : Matrix (Fin (n + m)) (Fin 2 ⊕ Fin (p + p)) ℝ :=
  of (Fin.append
    (fun i => Sum.elim ![1, 0] (Fin.append (Xf i) (0 : Fin p → ℝ)))
    (fun i => Sum.elim ![if interaction then 1 else 0, 1]
      (Fin.append (if interaction then Xm i else 0) (Xm i))))

/-- Pack two intercept-and-slope vectors into joint coordinates. In stratified coordinates
store both intercepts, then both slope blocks. In interaction coordinates store the female
intercept and the male minus female intercept, then the female slopes and the male minus
female slopes. -/
noncomputable def jointCoefficients (interaction : Bool)
    (bf bm : EuclideanSpace ℝ (Fin 1 ⊕ Fin p)) : EuclideanSpace ℝ (Fin 2 ⊕ Fin (p + p)) :=
  let b := if interaction then bm - bf else bm
  WithLp.toLp 2 (Sum.elim ![bf (Sum.inl 0), b (Sum.inl 0)]
    (Fin.append (fun j => bf (Sum.inr j)) (fun j => b (Sum.inr j))))

/-- Coefficients after multiplying the genetic columns by factors $c_j$: keep the intercept
and divide each slope by its factor. Division by zero gives zero; recodings use nonzero
factors. -/
noncomputable def recodeCoefficients (c : Fin p → ℝ) (b : EuclideanSpace ℝ (Fin 1 ⊕ Fin p)) :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin p) :=
  WithLp.toLp 2 (Sum.elim (fun i => b (Sum.inl i)) (fun j => b (Sum.inr j) / c j))

/-- A predictor-indexed response model with link $g$ on a predictor domain $D$. For every
$η$ in $D$, the nonnegative measurable density relative to the σ-finite reference measure
$ν$ gives a probability law with integrable responses and $g(E[Y_i]) = η_i$ for each row. -/
def IsLinkedModel (g : ℝ → ℝ) (ν : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ)) : Prop :=
  SigmaFinite ν ∧ ∀ η ∈ D, (∀ y, 0 ≤ f η y) ∧ Measurable (f η) ∧
    IsProbabilityMeasure (lawOf ν f η) ∧ ∀ i, Integrable (fun y => y i) (lawOf ν f η) ∧
      g (∫ y, y i ∂lawOf ν f η) = η i

/-- A full and a restricted maximum likelihood fit for response $y$ with positive likelihood
at both. The predictor must be in $D$, and the restricted model sets the last $p$ coefficients
to zero, leaving the first $s$ free. Fits need not be unique. -/
def IsFitPair (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (D : Set (Fin n → ℝ))
    (X : Matrix (Fin n) (Fin s ⊕ Fin p) ℝ) (y : Fin n → ℝ)
    (b b₀ : EuclideanSpace ℝ (Fin s ⊕ Fin p)) : Prop :=
  let L := fun β => designDensity f X β y
  let A := designDomain D X
  b ∈ A ∧ 0 < L b ∧ IsMaxOn L A b ∧
    b₀ ∈ A ∩ primaryNull s p ∧ 0 < L b₀ ∧ IsMaxOn L (A ∩ primaryNull s p) b₀

/-- The Wald, score and likelihood-ratio statistics for testing the last $p$ coefficients
against zero, in that order. At the full fit use the slope block of inverse Fisher information
as covariance; at the null fit use the full score and inverse Fisher information. The last
component is twice the full minus restricted log likelihood. Singular matrix inverses and the
logarithm at zero are zero. -/
noncomputable def testTriple (ν : Measure (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) (X : Matrix (Fin n) (Fin s ⊕ Fin p) ℝ)
    (y : Fin n → ℝ) (b b₀ : EuclideanSpace ℝ (Fin s ⊕ Fin p)) : ℝ × ℝ × ℝ :=
  (waldStat ν f X b, scoreStat ν f X y b₀, likelihoodRatioStat f X y b b₀)

/-- Regularity at a stratum fit $b$ for the separate calculation of test statistics.
The response density is differentiable in the coefficients at $b$ for the observation and
almost surely under the fitted law. The score has mean zero and finite second moment under
that law, and its second moment matrix is nonsingular. -/
def IsRegularFit (ν : Measure (Fin n → ℝ)) (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin 1 ⊕ Fin p) ℝ) (y : Fin n → ℝ)
    (b : EuclideanSpace ℝ (Fin 1 ⊕ Fin p)) : Prop :=
  let d := designDensity f X
  let μ := lawOf ν d b
  let smooth := fun z => DifferentiableAt ℝ (fun β => d β z) b
  smooth y ∧ (∀ᵐ z ∂μ, smooth z) ∧ MemLp (score d b) 2 μ ∧
    (∫ z, score d b z ∂μ) = 0 ∧ IsUnit (informationMatrix ν f X b).det

/-- The upper tail set of a quadratic genetic score at response $y$ for fixed null fit $b₀$.
For the last $p$ entries $u(z)$ of the log-likelihood gradient at $b₀$, take all responses $z$
with $u(z)^T K u(z) ≥ u(y)^T K u(y)$. A matrix $K=ww^T$ gives a squared burden score and
diagonal weights a SKAT-type sum of squares. The gradient is zero if undefined. -/
noncomputable def scoreTailSet (f : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (b₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin p))
    (K : Matrix (Fin p) (Fin p) ℝ) (y : Fin n → ℝ) : Set (Fin n → ℝ) :=
  let u := fun z j => score (designDensity f (stratumDesign X)) b₀ z (Sum.inr j)
  let Q := fun z => u z ⬝ᵥ (K *ᵥ u z)
  {z | Q y ≤ Q z}

end MathlibExt.Biology.StatisticalGenetics.XAssociation
