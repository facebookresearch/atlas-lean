/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.UnitInterval

/-!
# Eigenstructure of the K-population genotype covariance matrix

The sample-centred genotype covariance of diploid samples from `K` populations,
scaled by `2P(1-P)`, and its eigenvalues: within-population contrasts with
eigenvalues `1 - τ_k`, and the between-population structure matrix.
-/

@[expose] public section

namespace WantedExt.Biology.GenotypeCovarianceEigenstructureWanted

open Matrix

/-- Genetic drift coefficient `τ_k = B_{kk}` of population `k`. -/
def driftCoeff {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) (a : Fin K) : ℝ := B a a

/-- Sample-centred allele count `C*_j = C_j - C̄` of sample `j`, where
`C̄` is the mean count over the `Fintype.card J` samples. -/
noncomputable def centeredCount {J Ω : Type*} [Fintype J] (C : Ω → (J → ℕ))
    (j : J) : Ω → ℝ :=
  fun ω => (C ω j : ℝ) - (Fintype.card J : ℝ)⁻¹ * ∑ i, (C ω i : ℝ)

/-- Sample-centred genotype covariance matrix `V*`, with entries
`V*_{ij} = Cov(C*_i, C*_j)`. -/
noncomputable def centeredCov {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (C : Ω → (J → ℕ)) (μ : MeasureTheory.Measure Ω) : Matrix J J ℝ :=
  Matrix.of fun i j =>
    ProbabilityTheory.covariance (centeredCount C i) (centeredCount C j) μ

/-- Scaled genotype covariance matrix `R* = V* / (2P(1-P))`. -/
noncomputable def scaledCov {J Ω : Type*} [Fintype J] [MeasurableSpace Ω]
    (C : Ω → (J → ℕ)) (μ : MeasureTheory.Measure Ω) (P : ℝ) : Matrix J J ℝ :=
  (2 * P * (1 - P))⁻¹ • centeredCov C μ

/-- Population-size vector `u = (√M(1), …, √M(K))`. -/
noncomputable def sqrtPopSize {K : ℕ} (M : Fin K → ℕ) : Fin K → ℝ :=
  fun a => √((M a : ℝ))

/-- Diagonal matrix `D = diag(u)` of population-size square roots. -/
noncomputable def sizeDiag {K : ℕ} (M : Fin K → ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.diagonal (sqrtPopSize M)

/-- Population centring matrix `T = I_K - uuᵀ/M`, where `M` is the total
sample count. -/
noncomputable def popCenter {K : ℕ} (M : Fin K → ℕ) (Mtot : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  1 - Matrix.of fun a b => sqrtPopSize M a * sqrtPopSize M b / (Mtot : ℝ)

/-- Population basis vector `f^[k] = M(k)^{-1/2} 1_{j : k(j) = k}`. -/
noncomputable def popBasis {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) (a : Fin K) : J → ℝ :=
  fun j => if pop j = a then (√((M a : ℝ)))⁻¹ else 0

/-- Between-population structure matrix
`S = T[diag(1 - τ_1, …, 1 - τ_K) + 2DBD]T`. -/
noncomputable def structMat {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ)
    (M : Fin K → ℕ) (Mtot : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  popCenter M Mtot *
    (Matrix.diagonal (fun a => 1 - driftCoeff B a) +
      2 • (sizeDiag M * B * sizeDiag M)) * popCenter M Mtot

/-- Space `F` spanned by the population basis vectors. -/
noncomputable def popSpace {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) : Submodule ℝ (J → ℝ) :=
  Submodule.span ℝ (Set.range (popBasis pop M))

/-- Coordinate lift from population weights to sample vectors,
`w ↦ ∑_k w_k f^[k]`. -/
noncomputable def liftPop {K : ℕ} {J : Type*} (pop : J → Fin K)
    (M : Fin K → ℕ) (w : Fin K → ℝ) : J → ℝ :=
  fun j => ∑ a, w a • popBasis pop M a j

/-- Sample centring matrix `H = I - 11ᵀ/M`. -/
noncomputable def sampleCenter {J : Type*} [Fintype J] [DecidableEq J]
    (Mtot : ℕ) : Matrix J J ℝ :=
  1 - Matrix.of (fun _ _ : J => (1 : ℝ) / (Mtot : ℝ))

/-- Uncentred covariance form `A` with
`A_{ij} = (1 - τ_{k(i)}) δ_{ij} + 2B_{k(i),k(j)}`. -/
def uncenteredForm {K : ℕ} {J : Type*} [DecidableEq J]
    (pop : J → Fin K) (B : Matrix (Fin K) (Fin K) ℝ) : Matrix J J ℝ :=
  Matrix.diagonal (fun j => 1 - driftCoeff B (pop j)) +
    2 • Matrix.of (fun i j => B (pop i) (pop j))

/-- Closed form `HAH` of the scaled covariance matrix, built from the drift
matrix, the population assignment and the total sample count only. -/
noncomputable def closedForm {K : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (pop : J → Fin K) (B : Matrix (Fin K) (Fin K) ℝ) (Mtot : ℕ) :
    Matrix J J ℝ :=
  sampleCenter Mtot * uncenteredForm pop B * sampleCenter Mtot

/-- Least eigenvalue of `B`: the infimum of its eigenvalue set. -/
noncomputable def leastEigenvalue {K : ℕ} (B : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  sInf {μ : ℝ | ∃ w : Fin K → ℝ, w ≠ 0 ∧ B *ᵥ w = μ • w}

/-- Least population size `min_k M(k)`, as a real number. -/
noncomputable def minPopSize {K : ℕ} (M : Fin K → ℕ) : ℝ :=
  sInf (Set.range fun a => (M a : ℝ))

/-- **Eigenstructure of the K-population genotype covariance matrix**
(Patterson, Price and Reich 2006, Theorem 3). Diploid samples `J` are
partitioned into `K ≥ 1` populations by `pop`, with population sizes
`M(k) ≥ 1`. The ancestral allele frequency is `P ∈ (0, 1)` and the random
population frequencies `p` satisfy `E[p_k] = P` and
`Cov(p_a, p_b) = P(1-P)B_{ab}` for a fixed symmetric positive semidefinite
`B`. Given `p`, the allele counts `C_j` are independent with
`C_j ~ Binomial(2, p_{k(j)})`, stated through the product kernel `κ` and the
joint law `(μ.map p).compProd κ`. With `C*` the sample-centred counts,
`V*` their covariance matrix and `R* = V*/(2P(1-P))`, and with `S`, `F`,
`u`, `f^[k]` as defined above: the total is `M = ∑_k M(k)`; each
`τ_k = B_{kk}` lies in `[0, 1]`; the `f^[k]` are orthonormal and span exactly
the population-constant vectors `F`; `R*` equals the closed form `HAH`, hence
does not depend on `P`; `R* 1 = 0`; every nonzero population-`k` contrast is
an eigenvector with eigenvalue `1 - τ_k`, giving `M(k) - 1` such eigenvalues;
`F` is invariant with restriction `S` in the basis `f^[k]`, so `R*` has
`K - 1` eigenvectors spanning `F ∩ 1^⊥` with the eigenvalues of `S` on `u^⊥`;
when `B` is positive definite each of those eigenvalues is at least
`2 λ_min(B) min_k M(k)`; and for fixed positive-definite `B`, along any
sequence of positive population-size families with every `Mₙ(k) → ∞`, the
eigenvalues of `S` on `u^⊥` tend to `+∞` (the bound is derived from the
source's Eq. (33) for `S`).

The ancestral frequency `P` is a fixed parameter, so conditioning on `P` is
absorbed into the model. Measurability of `p` and the joint law are supplied
as the source's standard conditions. The divergence is stated as a separate
limit clause over sequences of population-size families.

Source: N. Patterson, A. L. Price and D. Reich, "Population structure and
eigenanalysis", PLOS Genetics 2 (2006), e190,
https://doi.org/10.1371/journal.pgen.0020190 (Theorem 3 and its proof). -/
public theorem_wanted covariance_eigenstructure
    (K : ℕ) (hK : 1 ≤ K)
    (J : Type*) [Fintype J] [DecidableEq J]
    (pop : J → Fin K) (M : Fin K → ℕ)
    (hM : ∀ a, (Finset.univ.filter (fun j => pop j = a)).card = M a)
    (hMpos : ∀ a, 1 ≤ M a)
    (P : ℝ) (hP : P ∈ Set.Ioo 0 1)
    (B : Matrix (Fin K) (Fin K) ℝ) (hB : B.PosSemidef)
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    (p : Ω → (Fin K → ℝ)) (hp_meas : Measurable p)
    (hp_range : ∀ ω a, p ω a ∈ Set.Icc 0 1)
    (hp_mean : ∀ a, ∫ ω, p ω a ∂μ = P)
    (hp_cov : ∀ a b, ProbabilityTheory.covariance (fun ω => p ω a)
      (fun ω => p ω b) μ = P * (1 - P) * B a b)
    (C : Ω → (J → ℕ))
    (κ : ProbabilityTheory.Kernel (Fin K → ℝ) (J → ℕ))
    (hκ : ∀ x : Fin K → ℝ, ∀ hx : ∀ a, x a ∈ Set.Icc 0 1,
      κ x = MeasureTheory.Measure.pi
        (fun j => ProbabilityTheory.binomial 2 ⟨x (pop j), hx (pop j)⟩))
    (hjoint : ProbabilityTheory.HasLaw (fun ω => (p ω, C ω))
      ((μ.map p).compProd κ) μ) :
    (Fintype.card J = ∑ a, M a) ∧
    (∀ a, driftCoeff B a ∈ Set.Icc 0 1) ∧
    (∀ a b, popBasis pop M a ⬝ᵥ popBasis pop M b =
      (if a = b then 1 else 0)) ∧
    (∀ v, v ∈ popSpace pop M ↔
      ∀ j₁ j₂, pop j₁ = pop j₂ → v j₁ = v j₂) ∧
    (scaledCov C μ P = closedForm pop B (Fintype.card J)) ∧
    (scaledCov C μ P *ᵥ 1 = 0) ∧
    (∀ a v, v ≠ 0 → (∀ j, pop j ≠ a → v j = 0) → (∑ j, v j) = 0 →
      scaledCov C μ P *ᵥ v = (1 - driftCoeff B a) • v) ∧
    (∀ a, ∃ w : Fin (M a - 1) → (J → ℝ), LinearIndependent ℝ w ∧
      ∀ i, scaledCov C μ P *ᵥ (w i) = (1 - driftCoeff B a) • w i) ∧
    (∀ v, v ∈ popSpace pop M → scaledCov C μ P *ᵥ v ∈ popSpace pop M) ∧
    (∀ w : Fin K → ℝ, scaledCov C μ P *ᵥ (liftPop pop M w) =
      liftPop pop M (structMat B M (Fintype.card J) *ᵥ w)) ∧
    (∀ lam : ℝ, ∀ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 →
      structMat B M (Fintype.card J) *ᵥ w = lam • w →
      scaledCov C μ P *ᵥ (liftPop pop M w) = lam • (liftPop pop M w)) ∧
    (∃ v : Fin (K - 1) → (J → ℝ), ∃ lam : Fin (K - 1) → ℝ,
      LinearIndependent ℝ v ∧
      Submodule.span ℝ (Set.range v) =
        popSpace pop M ⊓ LinearMap.ker (∑ j, LinearMap.proj j) ∧
      (∀ i, scaledCov C μ P *ᵥ (v i) = lam i • v i) ∧
      ∀ i, ∃ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 ∧
        structMat B M (Fintype.card J) *ᵥ w = lam i • w ∧
        v i = liftPop pop M w) ∧
    (B.PosDef → ∀ lam : ℝ, ∀ w : Fin K → ℝ, sqrtPopSize M ⬝ᵥ w = 0 → w ≠ 0 →
      structMat B M (Fintype.card J) *ᵥ w = lam • w →
      2 * leastEigenvalue B * minPopSize M ≤ lam) ∧
    (B.PosDef →
      ∀ Ms : ℕ → (Fin K → ℕ),
        (∀ n a, 1 ≤ Ms n a) →
        (∀ a, Filter.Tendsto (fun n => (Ms n a : ℝ)) Filter.atTop
          Filter.atTop) →
        ∀ lam : ℕ → ℝ, ∀ w : ℕ → (Fin K → ℝ),
          (∀ n, sqrtPopSize (Ms n) ⬝ᵥ w n = 0) →
          (∀ n, w n ≠ 0) →
          (∀ n, structMat B (Ms n) (∑ a, Ms n a) *ᵥ w n = lam n • w n) →
          Filter.Tendsto lam Filter.atTop Filter.atTop)

end WantedExt.Biology.GenotypeCovarianceEigenstructureWanted
