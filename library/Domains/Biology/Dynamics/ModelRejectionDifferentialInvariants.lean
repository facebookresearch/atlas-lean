/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation

/-!
# Parameter-free rejection of ODE models through differential invariants

A polynomial or rational ODE model with inputs `u`, measured outputs `y` and unknown parameters `p`
is reduced by differential elimination to input–output relations (*differential invariants*)
`∑ᵢ cᵢ(p) ψᵢ(u, y) = ξ(u, y)`, linear in the coefficients `cᵢ(p)`. Evaluated at `m` times they give
a linear system `A κ = b` for `κ = (cᵢ(p))ᵢ`, with `Aⱼᵢ = ψᵢ(u(tⱼ), y(tⱼ))` and
`bⱼ = ξ(u(tⱼ), y(tⱼ))`, solvable if the model generated the data, whatever the parameter values. The
test rejects the model, without estimating any parameter, when the noisy data make the system
visibly unsolvable.

## Main results

* `dataMatrix`, `dataVector`, `solvable_of_invariant`: the linear system of a differential
  invariant, solvable when the invariant holds along the observed trajectory.
* `augmented_test` (**augmented-matrix test**): under the null hypothesis `b ∈ range A`, for the
  noisy data `A'`, `b'`, `σ_{n+1}([A', b']) ≤ ‖[A' - A, b' - b]‖ ≤ ‖A' - A‖ + ‖b' - b‖` (derived
  here from Weyl's inequality for singular values, `abs_singularValues_sub_le`, and the rank bound
  `rank [A, b] = rank A ≤ n`).
* `singularValue_augment_eq_zero_of_le`: the test is uninformative when `m ≤ n`.
* `taylor_multiplicative_noise`: for the multiplicative noise `x' = (1 + ε Z) ∘ x` the entry
  `φ(x')` has the first-order expansion `φ(x) + ε ∑ₖ (∂ₖ φ)(x) xₖ Zₖ + o(ε)` (the derivative in `ε`
  at `0`, derived here).
* `pvalue_bound_of_tail`: the `p`-value bound for `τ = σ_{n+1}([A', b'])` under the null from the
  augmented-matrix test, the union bound and the Gaussian tail bound (derived here).
* `IsHadamardNoise`: the noise model `A' - A = ε C ∘ Z` with independent standard Gaussian
  entries `Z_{ij}`, which the source assumes (see below); the Gaussian tail bound for `C ∘ Z` is
  in `WantedExt`, and the additivity formula is `hasLaw_sum_mul_gaussianReal` of `MathlibExt`.

## Modelling choices

* Singular values are those of `Matrix.toEuclideanLin` (the operator `2`-norm, singular values
  zero-indexed): `σ_{n+1}` of the source is `singularValues n`.
* The source assumes the noise model `A' - A = ε C ∘ Z` with independent entries of `Z` and
  motivates it by multiplicative measurement noise on the inputs `x` through a first-order
  expansion and the additivity formula `∑ₖ aₖ Zₖ = ‖a‖ Z` for standard Gaussians. The entries of
  `A'` share the same measurement noise `Zₖ`, so they are not independent in general: the
  independence of the entries of the matrix noise is a modelling assumption, taken as the
  hypothesis `IsHadamardNoise` and not derived.
* The differential elimination producing the invariants is not formalized: the invariants are given
  as functions `ψᵢ`, `ξ` of time along the observed trajectory.

## References

* H. A. Harrington, K. L. Ho and N. Meshkat, *A parameter-free model comparison test using
  differential algebra*, Complexity 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>;
  read as the preprint arXiv:1603.09730v1 (2016), Section 2.4 (differential invariants), Section 3
  (Theorems 3.1 and 3.2, Corollary 3.1) and Section 4 (noise model and Theorem 4.1), numbering of
  the preprint; the published text was not checked.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

variable {m n : ℕ}

/-! ### The linear system of a differential invariant -/

/-- The data matrix `Aⱼᵢ = ψᵢ(tⱼ)` of the differential invariant `∑ᵢ cᵢ ψᵢ = ξ`, where `ψᵢ(t)`
stands for `ψᵢ(u(t), y(t))` along the observed trajectory, at the times `t₁, …, t_m`. -/
def dataMatrix (ψ : Fin n → ℝ → ℝ) (times : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i => ψ i (times j)

/-- The data vector `bⱼ = ξ(tⱼ)` of the differential invariant `∑ᵢ cᵢ ψᵢ = ξ`. -/
def dataVector (ξ : ℝ → ℝ) (times : Fin m → ℝ) : Fin m → ℝ := fun j => ξ (times j)

/-- **The system is solvable when the model generated the data**: if the coefficients `c` satisfy
the differential invariant `∑ᵢ cᵢ ψᵢ(t) = ξ(t)` along the observed trajectory, then `κ = c` solves
`A κ = b` at any times. -/
theorem solvable_of_invariant {ψ : Fin n → ℝ → ℝ} {ξ : ℝ → ℝ} {c : Fin n → ℝ}
    (hinv : ∀ t, ∑ i, c i * ψ i t = ξ t) (times : Fin m → ℝ) :
    dataMatrix ψ times *ᵥ c = dataVector ξ times := by
  ext j
  simp only [dataMatrix, dataVector, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← hinv (times j)]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-! ### The augmented matrix and the test -/

/-- The **augmented matrix** `[A, b]`: the matrix `A` with the column `b` appended. -/
def augment (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) : Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun j => Fin.snoc (α := fun _ => ℝ) (A j) (b j)

/-- The product of the augmented matrix with a vector. -/
theorem augment_mulVec (P : Matrix (Fin m) (Fin n) ℝ) (q : Fin m → ℝ) (z : Fin (n + 1) → ℝ) :
    (augment P q) *ᵥ z = P *ᵥ (Fin.init z) + z (Fin.last n) • q := by
  ext j
  simp [augment, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, Fin.init, mul_comm]

/-- Dropping the last coordinate does not increase the Euclidean norm. -/
theorem norm_init_le (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖(WithLp.toLp 2 (Fin.init z.ofLp) : EuclideanSpace ℝ (Fin n))‖ ≤ ‖z‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The operator norm of an augmented matrix is at most the sum of the operator norm of the
matrix and the Euclidean norm of the column. -/
theorem opNorm_augment_le (P : Matrix (Fin m) (Fin n) ℝ) (q : EuclideanSpace ℝ (Fin m)) :
    ‖augment P q.ofLp‖ ≤ ‖P‖ + ‖q‖ := by
  rw [Matrix.l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (augment P q.ofLp))‖ ≤ _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  have h1 : (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (augment P q.ofLp))) z =
      (Matrix.toEuclideanLin P) (WithLp.toLp 2 (Fin.init z.ofLp)) + z (Fin.last n) • q := by
    ext j
    simp [Matrix.toLpLin_apply, augment_mulVec]
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  have h2 : ‖(Matrix.toEuclideanLin P) (WithLp.toLp 2 (Fin.init z.ofLp))‖ ≤ ‖P‖ * ‖z‖ := by
    calc _ ≤ ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)‖ *
          ‖(WithLp.toLp 2 (Fin.init z.ofLp) : EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousLinearMap.le_opNorm
            (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin P)) _
      _ ≤ ‖P‖ * ‖z‖ := by
          rw [Matrix.l2_opNorm_def]
          exact mul_le_mul_of_nonneg_left (norm_init_le z) (norm_nonneg _)
  have h3 : ‖z (Fin.last n) • q‖ ≤ ‖q‖ * ‖z‖ := by
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le z _) (norm_nonneg _)
  nlinarith

/-- The augmentation is additive. -/
theorem augment_sub (A A' : Matrix (Fin m) (Fin n) ℝ) (b b' : Fin m → ℝ) :
    augment A' b' - augment A b = augment (A' - A) (b' - b) := by
  ext j i
  refine Fin.lastCases ?_ (fun k => ?_) i <;> simp [augment]

/-- **The augmented-matrix test**. Let `A`, `b` be the exact data matrix and vector, solvable
(`b ∈ range A`: the null hypothesis, equivalently `rank [A, b] = rank A`), and `A'`, `b'` the noisy
ones. Then the `(n + 1)`-st singular value of `[A', b']` (`singularValues n`, zero-indexed) is at
most the operator norm of `[A' - A, b' - b]`, which is at most `‖A' - A‖ + ‖b' - b‖`: if the left
side exceeds the right side, the system is not solvable and the model is rejected.

Source: Harrington, Ho and Meshkat (2019), Theorem 3.2 (with Corollary 3.1 and Weyl's inequality,
Theorem 3.1); the proof from Weyl's inequality and the rank bound is derived here. -/
theorem augmented_test (A A' : Matrix (Fin m) (Fin n) ℝ) (b b' : EuclideanSpace ℝ (Fin m))
    (h : ∃ κ : Fin n → ℝ, A *ᵥ κ = b.ofLp) :
    (Matrix.toEuclideanLin (augment A' b'.ofLp)).singularValues n ≤
        ‖augment (A' - A) (b' - b).ofLp‖ ∧
      ‖augment (A' - A) (b' - b).ofLp‖ ≤ ‖A' - A‖ + ‖b' - b‖ := by
  refine ⟨?_, opNorm_augment_le _ _⟩
  obtain ⟨κ, hκ⟩ := h
  set T := Matrix.toEuclideanLin (augment A' b'.ofLp) with hT
  set U := Matrix.toEuclideanLin (augment A b.ofLp) with hU
  have hrange : U.range ≤ (Matrix.toEuclideanLin A).range := by
    rintro _ ⟨z, rfl⟩
    refine ⟨WithLp.toLp 2 (Fin.init z.ofLp + z (Fin.last n) • κ), ?_⟩
    ext j
    simp [hU, Matrix.toLpLin_apply, augment_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, hκ]
  have hU0 : U.singularValues n = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    calc Module.finrank ℝ U.range ≤ Module.finrank ℝ (Matrix.toEuclideanLin A).range :=
          Submodule.finrank_mono hrange
      _ ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.finrank_range_le _
      _ = n := finrank_euclideanSpace_fin
  have hw :=
    MathlibExt.Analysis.InnerProductSpace.SingularValuePerturbation.abs_singularValues_sub_le T U n
  rw [hU0, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _)] at hw
  have hsub : T - U = Matrix.toEuclideanLin (augment (A' - A) (b' - b).ofLp) := by
    rw [hT, hU, ← map_sub, augment_sub]; rfl
  rw [hsub] at hw
  rw [Matrix.l2_opNorm_def]
  exact hw

/-- **First-order expansion under multiplicative noise**: for `x' = (1 + ε Z) ∘ x`, the derivative
at `ε = 0` of `φ(x')` is `∑ₖ (∂ₖ φ)(x) xₖ Zₖ`, so `φ(x') = φ(x) + ε ∑ₖ (∂ₖ φ)(x) xₖ Zₖ + o(ε)`.

Source: Harrington, Ho and Meshkat (2019), Section 4.1; derived here. -/
theorem taylor_multiplicative_noise {K : ℕ} (φ : (Fin K → ℝ) → ℝ) (x z : Fin K → ℝ)
    (hφ : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun ε : ℝ => φ (fun k => (1 + ε * z k) * x k))
      (∑ k, fderiv ℝ φ x (Pi.single k 1) * x k * z k) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => (fun k => (1 + ε * z k) * x k : Fin K → ℝ))
      (fun k => z k * x k) 0 := by
    rw [hasDerivAt_pi]
    intro k
    have := ((hasDerivAt_id (0:ℝ)).mul_const (z k)).const_add 1 |>.mul_const (x k)
    simpa using this
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) (fun k => (1 + (0:ℝ) * z k) * x k) := by
    simpa using hφ.hasFDerivAt
  refine (h2.comp_hasDerivAt (0:ℝ) h1).congr_deriv ?_
  have : (fun k => z k * x k : Fin K → ℝ) = ∑ k, (z k * x k) • (Pi.single k 1 : Fin K → ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [this, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]; simp; ring

/-- **The test is uninformative when `m ≤ n`**: the `(n + 1)`-st singular value of any `m × (n + 1)`
matrix `[A, b]` vanishes, whether or not the null hypothesis holds, since its rank is at most `m`.

Source: Harrington, Ho and Meshkat (2019), Remark 3.5. -/
theorem singularValue_augment_eq_zero_of_le (hmn : m ≤ n) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) : (Matrix.toEuclideanLin (augment A b)).singularValues n = 0 := by
  rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
  calc Module.finrank ℝ (Matrix.toEuclideanLin (augment A b)).range
      ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := Submodule.finrank_le _
    _ = m := finrank_euclideanSpace_fin
    _ ≤ n := hmn

/-! ### The Gaussian noise model -/

section Noise

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A **standard Gaussian matrix**: a random matrix whose entries are independent standard
normal variables. -/
structure IsStdGaussianMatrix (P : Measure Ω) (Z : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop where
  /-- Each entry has the standard normal law. -/
  hasLaw : ∀ i j, HasLaw (fun ω => Z ω i j) (gaussianReal 0 1) P
  /-- The entries are independent. -/
  indep : iIndepFun (fun (p : Fin m × Fin n) ω => Z ω p.1 p.2) P

/-- The **Gaussian noise model** (Harrington, Ho and Meshkat 2019, Section 4.1): the noisy matrix
`A'` differs from `A` by `ε C ∘ Z`, the Hadamard (entrywise) product of the scale matrix `C` with a
standard Gaussian matrix `Z`, times the noise level `ε`. The independence of the entries of `Z` is
an assumption of the source. -/
def IsHadamardNoise (P : Measure Ω) (ε : ℝ) (C : Matrix (Fin m) (Fin n) ℝ)
    (Z : Ω → Matrix (Fin m) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (A' : Ω → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsStdGaussianMatrix P Z ∧ ∀ ω, A' ω - A = ε • (C ⊙ Z ω)

/-- The same noise model for a vector `b`: `b' - b = ε c ∘ Z` with `Z` a standard Gaussian vector (a
random vector with independent standard normal entries). -/
def IsHadamardNoiseVec (P : Measure Ω) (ε : ℝ) (c : Fin m → ℝ) (Z : Ω → Fin m → ℝ)
    (b : Fin m → ℝ) (b' : Ω → Fin m → ℝ) : Prop :=
  (∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) P) ∧
    iIndepFun (fun i ω => Z ω i) P ∧ ∀ ω j, b' ω j - b j = ε * (c j * Z ω j)

/-- The **scale** `σ² = max (max_i ∑_j C_{ij}², max_j ∑_i C_{ij}²)` of a matrix `C` (the largest
squared Euclidean norm of a row or a column), which governs the tail of `C ∘ Z`. -/
noncomputable def noiseScale (C : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  max (⨆ i, ∑ j, C i j ^ 2) (⨆ j, ∑ i, C i j ^ 2)

/-- The operator norm of a one-column matrix is the Euclidean norm of the column. -/
theorem norm_col_eq (v : Fin m → ℝ) :
    ‖(Matrix.of fun j (_ : Fin 1) => v j : Matrix (Fin m) (Fin 1) ℝ)‖ =
      ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m))‖ := by
  rw [Matrix.l2_opNorm_def]
  change ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
    (Matrix.of fun j (_ : Fin 1) => v j : Matrix (Fin m) (Fin 1) ℝ))‖ = _
  have key : ∀ z : EuclideanSpace ℝ (Fin 1),
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.of fun j (_ : Fin 1) => v j : Matrix (Fin m) (Fin 1) ℝ))) z =
        z 0 • (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin m)) := by
    intro z
    ext j
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hz : ∀ z : EuclideanSpace ℝ (Fin 1), ‖z‖ = |z 0| := by
    intro z
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z => ?_
    rw [key, norm_smul, hz, Real.norm_eq_abs, mul_comm]
  · have h := ContinuousLinearMap.le_opNorm (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin
        (Matrix.of fun j (_ : Fin 1) => v j : Matrix (Fin m) (Fin 1) ℝ)))
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    rw [key, hz] at h
    simpa using h

/-- **A computable `p`-value bound for the rejection statistic** (derived here from the Gaussian
tail bound). Under the null hypothesis `b ∈ range A` and the noise `A' - A = ε C ∘ Z`,
`b' - b = ε c ∘ Z_b` (`ε > 0`), suppose that `C ∘ Z` and the one-column matrix `c ∘ Z_b` satisfy
the Gaussian tail bound of the source, `P (‖C ∘ Z‖ ≥ t) ≤ (m + n) exp (−t² / (2σ²))` and its
analogue for the column (`gaussian_hadamard_tail` in `WantedExt` for independent standard Gaussian
`Z`, `Z_b`).
Then the statistic `τ = σ_{n+1}([A', b'])` satisfies, for every `x ≥ 0`,
`P (τ ≥ x) ≤ (m + n) exp (−x² / (8 ε² σ²(C))) + (m + 1) exp (−x² / (8 ε² σ²(c)))`.
The proof is the augmented-matrix test, the union bound over the events `‖A' - A‖ ≥ x / 2` and
`‖b' - b‖ ≥ x / 2`, and the two tail bounds. The source's bound `P₁(x) + P₂(x)`, obtained by a
convolution step that bounds a density by a tail, is not stated.

Source: Harrington, Ho and Meshkat (2019), Section 4.3 (the form of the bound is derived here). -/
theorem pvalue_bound_of_tail
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (hnull : ∃ κ : Fin n → ℝ, A *ᵥ κ = b)
    (P : Measure Ω) {ε : ℝ} (hε : 0 < ε)
    (C : Matrix (Fin m) (Fin n) ℝ) (Z A' : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ ω, A' ω - A = ε • (C ⊙ Z ω))
    (c : Fin m → ℝ) (Zb b' : Ω → Fin m → ℝ) (hb : ∀ ω j, b' ω j - b j = ε * (c j * Zb ω j))
    (htailA : ∀ t : ℝ, 0 ≤ t → P {ω | t ≤ ‖C ⊙ Z ω‖} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(t ^ 2) / (2 * noiseScale C))))
    (htailb : ∀ t : ℝ, 0 ≤ t →
      P {ω | t ≤ ‖(Matrix.of fun j (_ : Fin 1) => c j * Zb ω j : Matrix (Fin m) (Fin 1) ℝ)‖} ≤
        ENNReal.ofReal ((m + 1) * Real.exp (-(t ^ 2) /
          (2 * noiseScale (Matrix.of fun j (_ : Fin 1) => c j : Matrix (Fin m) (Fin 1) ℝ)))))
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | x ≤ (Matrix.toEuclideanLin (augment (A' ω) (b' ω))).singularValues n} ≤
      ENNReal.ofReal ((m + n) * Real.exp (-(x ^ 2) / (8 * ε ^ 2 * noiseScale C)) +
        (m + 1) * Real.exp (-(x ^ 2) / (8 * ε ^ 2 *
          noiseScale (Matrix.of fun j (_ : Fin 1) => c j : Matrix (Fin m) (Fin 1) ℝ)))) := by
  set t : ℝ := x / (2 * ε) with ht
  have ht0 : 0 ≤ t := by positivity
  have hscale : ∀ s : ℝ, -(t ^ 2) / (2 * s) = -(x ^ 2) / (8 * ε ^ 2 * s) := by
    intro s
    by_cases hs : s = 0
    · simp [hs]
    · rw [ht]; field_simp; ring
  -- the pointwise inclusion
  have hsub : {ω | x ≤ (Matrix.toEuclideanLin (augment (A' ω) (b' ω))).singularValues n} ⊆
      {ω | t ≤ ‖C ⊙ Z ω‖} ∪
        {ω | t ≤ ‖(Matrix.of fun j (_ : Fin 1) => c j * Zb ω j : Matrix (Fin m) (Fin 1) ℝ)‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have h := augmented_test A (A' ω) (WithLp.toLp 2 b) (WithLp.toLp 2 (b' ω)) hnull
    have h2 := hω.trans (h.1.trans h.2)
    have hA' : ‖A' ω - A‖ = ε * ‖C ⊙ Z ω‖ := by
      rw [hA ω, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have hb' : ‖(WithLp.toLp 2 (b' ω) : EuclideanSpace ℝ (Fin m)) - WithLp.toLp 2 b‖ =
        ε * ‖(Matrix.of fun j (_ : Fin 1) => c j * Zb ω j : Matrix (Fin m) (Fin 1) ℝ)‖ := by
      rw [norm_col_eq]
      have : (WithLp.toLp 2 (b' ω) : EuclideanSpace ℝ (Fin m)) - WithLp.toLp 2 b =
          ε • (WithLp.toLp 2 (fun j => c j * Zb ω j) : EuclideanSpace ℝ (Fin m)) := by
        ext j; simpa using hb ω j
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [hA', hb'] at h2
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hcon
    have h3 : ε * ‖C ⊙ Z ω‖ < x / 2 := by
      have := mul_lt_mul_of_pos_left hcon.1 hε
      rw [ht] at this; field_simp at this ⊢; linarith
    have h4 : ε * ‖(Matrix.of fun j (_ : Fin 1) => c j * Zb ω j :
      Matrix (Fin m) (Fin 1) ℝ)‖ < x / 2 := by
      have := mul_lt_mul_of_pos_left hcon.2 hε
      rw [ht] at this; field_simp at this ⊢; linarith
    linarith
  calc _ ≤ P ({ω | t ≤ ‖C ⊙ Z ω‖} ∪
        {ω | t ≤ ‖(Matrix.of fun j (_ : Fin 1) => c j * Zb ω j : Matrix (Fin m) (Fin 1) ℝ)‖}) :=
        measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (htailA t ht0) (htailb t ht0)
    _ = _ := by
        rw [hscale, hscale, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end Noise

end Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants
