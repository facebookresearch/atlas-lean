/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.GaussianDensity
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Multivariate mixed-model association

The model, row likelihood and its directional derivatives, and the counted fitting algorithm.
The individual rotation acts on the second index of a trait-major vector.
-/

@[expose] public section

namespace WantedExt.Biology.MultivariateMixedModelAssociationWanted

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder

/-- Column-major vectorization: the trait coordinate precedes the individual coordinate. -/
def vec {n d : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ) : EuclideanSpace ℝ (Fin d × Fin n) :=
  toLp 2 (fun p => Y p.2 p.1)

def modelMean {n d c : ℕ} (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  W * A + Matrix.of (fun i k => x i * β k)

def rowCov {d : ℕ} (lam : ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := lam • Vg + Ve

noncomputable def logLikelihood {n d c : ℕ} (Y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ) (K : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (Vg Ve : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  Real.log (MetaMathlibExt.multivariateGaussianPDFReal (vec (modelMean W x A β))
    (Matrix.kronecker Vg K + Matrix.kronecker Ve (1 : Matrix (Fin n) (Fin n) ℝ)) (vec Y))

noncomputable def blockLogLikelihood {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ) (Vg Ve : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∑ i, ((d : ℝ) * Real.log (2 * Real.pi) +
    Real.log (rowCov (lam i) Vg Ve).det + r i ⬝ᵥ (rowCov (lam i) Vg Ve)⁻¹ *ᵥ r i)

noncomputable def covarianceScore {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ) (Vg Ve Hg He : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i,
    let B := (rowCov (lam i) Vg Ve)⁻¹
    let H := rowCov (lam i) Hg He
    let z := B *ᵥ r i
    z ⬝ᵥ H *ᵥ z - (B * H).trace

noncomputable def covarianceCurvature {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i,
    let B := (rowCov (lam i) Vg Ve)⁻¹
    let H := rowCov (lam i) Hg He
    let J := rowCov (lam i) Jg Je
    let z := B *ᵥ r i
    (- (z ⬝ᵥ J *ᵥ (B *ᵥ (H *ᵥ z)))) + (1 / 2 : ℝ) * (B * J * (B * H)).trace

/-- An exact arithmetic computation with its operation count. Scalar arithmetic, comparisons
and logarithms cost one; dense matrix products use the classical count. Determinant, inverse
and spectral primitives have cubic charge. This idealized real-arithmetic model does not count
bit precision, and its spectral primitive does not assert a finite algebraic algorithm for
exact eigenvalues. -/
structure Counted (α : Type) where
  value : α
  operations : ℕ

instance : Monad Counted where
  pure a := ⟨a, 0⟩
  bind a f := let b := f a.value; ⟨b.value, a.operations + b.operations⟩

def charge {α : Type} (operations : ℕ) (value : α) : Counted α := ⟨value, operations⟩

noncomputable def denseSpectrum {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) :
    Counted (Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ)) := by
  classical
  exact charge (n ^ 3) (if h : K.IsHermitian then
    ((h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ), h.eigenvalues) else (0, 0))

noncomputable def rotateSNP {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    Counted (Fin n → ℝ) := charge (2 * n ^ 2) (Uᵀ *ᵥ x)

/-- A block evaluation uses only trait-sized inverses and shares its inverse between the
likelihood, directional score and mixed second derivative. -/
noncomputable def evaluateBlock {d : ℕ} (lam : ℝ) (r : Fin d → ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) := do
  let D ← charge (2 * d ^ 2) (rowCov lam Vg Ve)
  let H ← charge (2 * d ^ 2) (rowCov lam Hg He)
  let J ← charge (2 * d ^ 2) (rowCov lam Jg Je)
  let B ← charge (d ^ 3) D⁻¹
  let z ← charge (2 * d ^ 2) (B *ᵥ r)
  let determinant ← charge (d ^ 3) D.det
  let logDet ← charge 1 (Real.log determinant)
  let normalization ← charge 3 ((d : ℝ) * Real.log (2 * Real.pi))
  let quadratic ← charge (2 * d) (r ⬝ᵥ z)
  let likelihood ← charge 3 (-(1 / 2 : ℝ) * (normalization + logDet + quadratic))
  let BH ← charge (2 * d ^ 3) (B * H)
  let traceBH ← charge d BH.trace
  let Hz ← charge (2 * d ^ 2) (H *ᵥ z)
  let scoreQuadratic ← charge (2 * d) (z ⬝ᵥ Hz)
  let score ← charge 2 ((1 / 2 : ℝ) * (scoreQuadratic - traceBH))
  let BHz ← charge (2 * d ^ 2) (B *ᵥ Hz)
  let JBHz ← charge (2 * d ^ 2) (J *ᵥ BHz)
  let secondQuadratic ← charge (2 * d) (z ⬝ᵥ JBHz)
  let BJ ← charge (2 * d ^ 3) (B * J)
  let BJBH ← charge (2 * d ^ 3) (BJ * BH)
  let secondTrace ← charge d BJBH.trace
  let curvature ← charge 3 (-secondQuadratic + (1 / 2 : ℝ) * secondTrace)
  pure (likelihood, score, curvature)

noncomputable def evaluateRows {n d : ℕ} (lam : Fin n → ℝ)
    (r : Matrix (Fin n) (Fin d) ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) :=
  (List.finRange n).foldl (fun acc i => do
    let a ← acc
    let b ← evaluateBlock (lam i) (r i) Vg Ve Hg He Jg Je
    charge 3 (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)) (pure (0, 0, 0))

noncomputable def prepareRows {n d c : ℕ} (y : Matrix (Fin n) (Fin d) ℝ)
    (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ) :
    Counted (Matrix (Fin n) (Fin d) ℝ) := do
  let fit ← charge (2 * n * c * d) (W * A)
  let effect ← charge (n * d) (Matrix.of (fun i k => x i * β k))
  let mean ← charge (n * d) (fit + effect)
  charge (n * d) (y - mean)

noncomputable def evaluateSNP {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ)
    (Vg Ve Hg He Jg Je : Matrix (Fin d) (Fin d) ℝ) : Counted (ℝ × ℝ × ℝ) := do
  let r ← prepareRows y W x A β
  evaluateRows lam r Vg Ve Hg He Jg Je

structure Parameters (c d : ℕ) where
  fixed : Matrix (Fin c) (Fin d) ℝ
  snp : Fin d → ℝ
  genetic : Matrix (Fin d) (Fin d) ℝ
  residual : Matrix (Fin d) (Fin d) ℝ

def Parameters.Valid {c d : ℕ} (p : Parameters c d) (null : Bool) : Prop :=
  p.genetic.PosSemidef ∧ p.residual.PosDef ∧ (null = true → p.snp = 0)

noncomputable def evaluateParameters {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (p : Parameters c d) : Counted ℝ := do
  let result ← evaluateSNP lam y W x p.fixed p.snp p.genetic p.residual 0 0 0 0
  pure result.1

/-- Evaluate valid candidates and keep the best full parameter tuple and its likelihood.
Candidate generation is a separately counted computation, including its parameter updates. -/
noncomputable def fitStep {n d c : ℕ} (null : Bool) (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (best : {p : Parameters c d // p.Valid null} × ℝ)
    (candidates : List {p : Parameters c d // p.Valid null}) :
    Counted ({p : Parameters c d // p.Valid null} × ℝ) := by
  classical
  exact candidates.foldl (fun acc p => do
    let previous ← acc
    let likelihood ← evaluateParameters lam y W x p.val
    charge 1 (if previous.2 ≤ likelihood then (p, likelihood) else previous)) (pure best)

noncomputable def fit {n d c : ℕ} (null : Bool) (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (initial : {p : Parameters c d // p.Valid null})
    (proposals : ℕ → {p : Parameters c d // p.Valid null} →
      Counted (List {p : Parameters c d // p.Valid null})) :
    ℕ → Counted ({p : Parameters c d // p.Valid null} × ℝ)
  | 0 => do
      let likelihood ← evaluateParameters lam y W x initial.val
      pure (initial, likelihood)
  | t + 1 => do
      let previous ← fit null lam y W x initial proposals t
      let candidates ← proposals t previous.1
      fitStep null lam y W x previous candidates

/-- Fit each hypothesis separately at this SNP and return both estimates and their likelihood
ratio. The null fixes the SNP effect; both fits update fixed effects and both covariances. -/
noncomputable def fitBoth {n d c : ℕ} (lam : Fin n → ℝ)
    (y : Matrix (Fin n) (Fin d) ℝ) (W : Matrix (Fin n) (Fin c) ℝ) (x : Fin n → ℝ)
    (initial₀ : {p : Parameters c d // p.Valid true})
    (initial₁ : {p : Parameters c d // p.Valid false})
    (proposals₀ : ℕ → {p : Parameters c d // p.Valid true} →
      Counted (List {p : Parameters c d // p.Valid true}))
    (proposals₁ : ℕ → {p : Parameters c d // p.Valid false} →
      Counted (List {p : Parameters c d // p.Valid false})) (t₀ t₁ : ℕ) :
    Counted ({p : Parameters c d // p.Valid true} ×
      {p : Parameters c d // p.Valid false} × ℝ) := do
  let nullFit ← fit true lam y W x initial₀ proposals₀ t₀
  let alternativeFit ← fit false lam y W x initial₁ proposals₁ t₁
  let statistic ← charge 3 (2 * (alternativeFit.2 - nullFit.2))
  pure (nullFit.1, alternativeFit.1, statistic)

/-- The profile log-likelihood of a hypothesis: the supremum of `ℓ A β Vg Ve` over all
fixed-effect matrices `A`, SNP effects `β`, positive semidefinite genetic covariances `Vg` and
positive definite residual covariances `Ve`; the null (`null = true`) additionally fixes `β = 0`.
When these values are bounded above this is a finite maximized log-likelihood (otherwise Lean's
`sSup` gives `0`); no existence or convergence of an optimizer is asserted. -/
noncomputable def profileLogLikelihood {c d : ℕ} (null : Bool)
    (ℓ : Matrix (Fin c) (Fin d) ℝ → (Fin d → ℝ) →
      Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ → ℝ) : ℝ :=
  sSup {v | ∃ A β Vg Ve, Vg.PosSemidef ∧ Ve.PosDef ∧ (null = true → β = 0) ∧
    v = ℓ A β Vg Ve}

open scoped Kronecker

variable {n d c : ℕ} {K U : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
  {Vg Ve : Matrix (Fin d) (Fin d) ℝ}

lemma rotate_mean (T : Matrix (Fin n) (Fin n) ℝ) (W : Matrix (Fin n) (Fin c) ℝ)
    (x : Fin n → ℝ) (A : Matrix (Fin c) (Fin d) ℝ) (β : Fin d → ℝ) :
    T * modelMean W x A β = modelMean (T * W) (T *ᵥ x) A β := by
  rw [modelMean, modelMean, Matrix.mul_add, Matrix.mul_assoc]
  congr 1
  ext i k
  simp [Matrix.mul_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma rotate_diagonal (hU : Uᵀ * U = 1) (hK : K = U * diagonal lam * Uᵀ) :
    Uᵀ * K * U = diagonal lam := by
  rw [hK, Matrix.mul_assoc, Matrix.mul_assoc _ Uᵀ, hU, Matrix.mul_one,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

lemma spectrum_nonneg (hK : K.PosSemidef) (hU : Uᵀ * U = 1)
    (hdec : K = U * diagonal lam * Uᵀ) : ∀ i, 0 ≤ lam i := by
  apply posSemidef_diagonal_iff.mp
  rw [← rotate_diagonal hU hdec, ← conjTranspose_eq_transpose_of_trivial]
  exact hK.conjTranspose_mul_mul_same U

lemma denseSpectrum_spec (hK : K.PosSemidef) :
    let U := (denseSpectrum K).value.1
    let lam := (denseSpectrum K).value.2
    Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ K = U * diagonal lam * Uᵀ := by
  simp only [denseSpectrum, charge, dite_eq_left hK.isHermitian,
    ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
    Unitary.coe_star_mul_self, true_and]
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hK.isHermitian.spectral_theorem

lemma rowCov_pos (hl : ∀ i, 0 ≤ lam i) (hg : Vg.PosSemidef) (he : Ve.PosDef) (i : Fin n) :
    (rowCov (lam i) Vg Ve).PosDef :=
  PosDef.posSemidef_add (hg.smul (hl i)) he

lemma rotate_covariance (hU : Uᵀ * U = 1) (hK : K = U * diagonal lam * Uᵀ)
    (Vg Ve : Matrix (Fin d) (Fin d) ℝ) :
    (1 ⊗ₖ Uᵀ) * (Vg ⊗ₖ K + Ve ⊗ₖ 1) * (1 ⊗ₖ Uᵀ)ᵀ =
      blockDiagonal (fun i => rowCov (lam i) Vg Ve) := by
  have ht : ((1 : Matrix (Fin d) (Fin d) ℝ) ⊗ₖ Uᵀ)ᵀ = 1 ⊗ₖ U := by
    rw [← kroneckerMap_transpose, transpose_one, transpose_transpose]
  rw [ht, Matrix.mul_add, Matrix.add_mul]
  simp only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, rotate_diagonal hU hK, hU]
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hij : i = j <;>
    simp [kroneckerMap_apply, blockDiagonal_apply, rowCov, hij, mul_comm]

end WantedExt.Biology.MultivariateMixedModelAssociationWanted
