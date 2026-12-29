/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.StrandSymmetricIdentifiability
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.RCLike.Sqrt
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.LinearAlgebra.Matrix.GeneralLinearGroup.CharpolyFibers
import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation

/-!
# Embeddability of strand-symmetric Markov matrices

A real $4 \times 4$ Markov matrix $M$ (nonnegative entries, rows summing to $1$) is *embeddable*
if $M = e^Q$ for a rate matrix $Q$ (nonnegative off-diagonal entries, rows summing to $0$). With
the nucleotides ordered $A, C, G, T$, the strand-symmetric (centrosymmetric) matrices are those
with $m_{ij} = m_{5-i,5-j}$ (`StrandSymmetric`). Following Ardiyansyah, Kosta and Roca-Lacostena
(Section 3), conjugation by a fixed matrix $S$ splits such a matrix into two $2 \times 2$ blocks
$M_1$ and $M_2$. When the four eigenvalues are distinct this gives every real logarithm
explicitly, and with it a criterion for embeddability.

## Main statements

* `embeddability_criterion`: the block decomposition and the characteristic polynomial of a
  strand-symmetric Markov matrix; for one with distinct eigenvalues, the form of its real
  logarithms (all strand-symmetric), the reality of the quantities in them, the embeddability
  criterion, and the equality of embeddability and strand-symmetric embeddability; and an open
  set of positive Lebesgue measure of strand-symmetric Markov matrices, in the coordinates
  $(m_{11}, m_{12}, m_{13}, m_{21}, m_{22}, m_{23})$, each with two distinct rate matrices as
  logarithms, all of whose rate-matrix logarithms are strand-symmetric.

## Implementation notes

The source's quantities are the undocumented definitions `lam` ($\lambda$), `mu`, `alpha`,
`alpha'`, `beta`, `beta'`, `disc` ($\Delta$), `eig₁`, `eig₂`, `eig₃`, `logX`, `logY`, `logZ`,
`alpha₁`, `beta₁`, `delta`, `gamma`, `epsilon` and `phi`; `logCandidate M k` is the candidate
logarithm, `upperBlock` and `lowerBlock` are the blocks, and `diagBlocks` is the block-diagonal
matrix of two $2 \times 2$ blocks. The square root $\sqrt\Delta$ is the principal complex square
root (`Complex.sqrt`), the logarithms of $\lambda_2, \lambda_3$ are principal complex logarithms,
and $x = \log \lambda_1$ is Lean's real logarithm (`Real.log`, with $\log t = \log |t|$ for
$t \ne 0$ and $\log 0 = 0$). The criterion compares real parts, and the reality statement shows
that the imaginary parts vanish for the admissible $k$. Distinct eigenvalues are stated as the
injectivity of `![1, λ₁, λ₂, λ₃]`, and the characteristic polynomial statement shows that these
are the eigenvalues.

The proofs go as follows. A real logarithm $Q$ of $M$ commutes with $M$, so $S^{-1} Q S$ commutes
with $\operatorname{diag}(M_1, M_2)$. By Sylvester's theorem
(`Matrix.eq_zero_of_mul_eq_mul_of_disjoint`) it is block diagonal, because no eigenvalue of $M_1$
is one of $M_2$, and each block has the form $a + b M_i$
(`Matrix.exists_eq_smul_one_add_smul_of_commute`). These matrices are the images of injective
algebra maps from $\mathbb{R} \times \mathbb{R}$ or $\mathbb{C}$, and the matrix exponential
commutes with these maps (`NormedSpace.map_exp`), which reduces the logarithms to scalar ones. The
open set of positive measure is a neighbourhood of the matrix with
$\lambda = \mu = (1 + e^{-10})/2$, $\alpha = \beta = 0$ and $\alpha' = -\beta' = e^{-6}$, where
$k = 0$ and $k = -1$ both satisfy the criterion with strict inequalities.

## References

* [M. Ardiyansyah, D. Kosta and J. Roca-Lacostena, *Embeddability of centrosymmetric
  matrices capturing the double-helix structure in natural and synthetic
  DNA*][ardiyansyah2022centrosymmetric]
-/

@[expose] public section

open Matrix Complex ProbabilityTheory WantedExt.Biology.StrandSymmetricIdentifiabilityWanted
open scoped ComplexConjugate

namespace Domains.Biology.Phylogenetics.CentrosymmetricEmbeddability

/-! ### The parameters of a `4 × 4` matrix -/

variable (M : Matrix (Fin 4) (Fin 4) ℝ)

-- The parameter `λ = m₁₁ + m₁₄`.
@[nolint docBlame]
def lam : ℝ := M 0 0 + M 0 3

-- The parameter `μ = m₂₂ + m₂₃`.
@[nolint docBlame]
def mu : ℝ := M 1 1 + M 1 2

-- The parameter `α = m₂₂ - m₂₃`.
@[nolint docBlame]
def alpha : ℝ := M 1 1 - M 1 2

-- The parameter `α' = m₂₁ - m₂₄`.
@[nolint docBlame]
def alpha' : ℝ := M 1 0 - M 1 3

-- The parameter `β = m₁₁ - m₁₄`.
@[nolint docBlame]
def beta : ℝ := M 0 0 - M 0 3

-- The parameter `β' = m₁₂ - m₁₃`.
@[nolint docBlame]
def beta' : ℝ := M 0 1 - M 0 2

-- The discriminant `Δ = (α - β)² + 4 α' β'`.
@[nolint docBlame]
def disc : ℝ := (alpha M - beta M) ^ 2 + 4 * alpha' M * beta' M

-- `λ₁ = λ + μ - 1`, an eigenvalue of `M` when `M` is a strand-symmetric Markov matrix.
@[nolint docBlame]
def eig₁ : ℝ := lam M + mu M - 1

-- `λ₂ = ((α + β) + √Δ) / 2`, with `√Δ = Complex.sqrt Δ` the principal complex square root; an
-- eigenvalue of `M` when `M` is a strand-symmetric Markov matrix.
@[nolint docBlame]
noncomputable def eig₂ : ℂ := ((alpha M + beta M : ℝ) + Complex.sqrt (disc M)) / 2

-- `λ₃ = ((α + β) - √Δ) / 2`, with `√Δ = Complex.sqrt Δ`; an eigenvalue of `M` when `M` is a
-- strand-symmetric Markov matrix.
@[nolint docBlame]
noncomputable def eig₃ : ℂ := ((alpha M + beta M : ℝ) - Complex.sqrt (disc M)) / 2

-- `x = log λ₁`.
@[nolint docBlame]
noncomputable def logX : ℝ := Real.log (eig₁ M)

-- `y_k = log λ₂ + 2 k π i`, with the principal branch of the complex logarithm.
@[nolint docBlame]
noncomputable def logY (k : ℤ) : ℂ := Complex.log (eig₂ M) + 2 * k * Real.pi * I

-- `z_k = log λ₃ - 2 k π i`, with the principal branch of the complex logarithm.
@[nolint docBlame]
noncomputable def logZ (k : ℤ) : ℂ := Complex.log (eig₃ M) - 2 * k * Real.pi * I

-- `α₁ = (1 - λ) / (2 - λ - μ) · x`.
@[nolint docBlame]
noncomputable def alpha₁ : ℝ := (1 - lam M) / (2 - lam M - mu M) * logX M

-- `β₁ = (1 - μ) / (2 - λ - μ) · x`.
@[nolint docBlame]
noncomputable def beta₁ : ℝ := (1 - mu M) / (2 - lam M - mu M) * logX M

-- `δ(k) = ((y_k + z_k) + (α - β) (y_k - z_k) / √Δ) / 2`.
@[nolint docBlame]
noncomputable def delta (k : ℤ) : ℂ :=
  ((logY M k + logZ M k) + (alpha M - beta M) * ((logY M k - logZ M k) / Complex.sqrt (disc M))) / 2

-- `γ(k) = ((y_k + z_k) - (α - β) (y_k - z_k) / √Δ) / 2`.
@[nolint docBlame]
noncomputable def gamma (k : ℤ) : ℂ :=
  ((logY M k + logZ M k) - (alpha M - beta M) * ((logY M k - logZ M k) / Complex.sqrt (disc M))) / 2

-- `ε(k) = α' (y_k - z_k) / √Δ`.
@[nolint docBlame]
noncomputable def epsilon (k : ℤ) : ℂ := alpha' M * ((logY M k - logZ M k) / Complex.sqrt (disc M))

-- `φ(k) = β' (y_k - z_k) / √Δ`.
@[nolint docBlame]
noncomputable def phi (k : ℤ) : ℂ := beta' M * ((logY M k - logZ M k) / Complex.sqrt (disc M))

-- The matrix `M₁ = [[λ, 1 - λ], [1 - μ, μ]]`, the upper block of `S⁻¹ M S` when `M` is a
-- strand-symmetric Markov matrix.
@[nolint docBlame]
def upperBlock : Matrix (Fin 2) (Fin 2) ℝ := !![lam M, 1 - lam M; 1 - mu M, mu M]

-- The matrix `M₂ = [[α, α'], [β', β]]`, the lower block of `S⁻¹ M S` when `M` is a
-- strand-symmetric Markov matrix.
@[nolint docBlame]
def lowerBlock : Matrix (Fin 2) (Fin 2) ℝ := !![alpha M, alpha' M; beta' M, beta M]

-- The matrix `S` whose columns are `e₁ + e₄`, `e₂ + e₃`, `e₂ - e₃`, `e₁ - e₄`.
@[nolint docBlame]
def S : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, -1, 0; 1, 0, 0, -1]

-- The block-diagonal matrix `diag(A, B)` of two `2 × 2` blocks, as a `4 × 4` matrix.
@[nolint docBlame]
abbrev diagBlocks {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 4) (Fin 4) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

-- The candidate logarithm `S diag([[α₁, -α₁], [-β₁, β₁]], [[δ(k), ε(k)], [φ(k), γ(k)]]) S⁻¹`,
-- as a complex matrix.
@[nolint docBlame]
noncomputable def logCandidate (k : ℤ) : Matrix (Fin 4) (Fin 4) ℂ :=
  S.map (algebraMap ℝ ℂ) *
    diagBlocks !![(alpha₁ M : ℂ), -alpha₁ M; -beta₁ M, beta₁ M]
      !![delta M k, epsilon M k; phi M k, gamma M k] *
    S⁻¹.map (algebraMap ℝ ℂ)

/-! ### The matrix `S` and block-diagonal matrices -/

private theorem half_S_mul_S : (2⁻¹ : ℝ) • S * S = 1 := by
  norm_num [S, ← Matrix.ext_iff, Fin.forall_fin_succ, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.one_apply]

theorem S_inv : S⁻¹ = (2⁻¹ : ℝ) • S := Matrix.inv_eq_left_inv half_S_mul_S

theorem diagBlocks_eq {R : Type*} [Zero R] (A B : Matrix (Fin 2) (Fin 2) R) :
    diagBlocks A B =
      !![A 0 0, A 0 1, 0, 0; A 1 0, A 1 1, 0, 0; 0, 0, B 0 0, B 0 1; 0, 0, B 1 0, B 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Strand symmetry in components. -/
private theorem strandSymmetric_iff (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    StrandSymmetric Q ↔ Q 3 3 = Q 0 0 ∧ Q 3 2 = Q 0 1 ∧ Q 3 1 = Q 0 2 ∧ Q 3 0 = Q 0 3 ∧
      Q 2 3 = Q 1 0 ∧ Q 2 2 = Q 1 1 ∧ Q 2 1 = Q 1 2 ∧ Q 2 0 = Q 1 3 := by
  constructor
  · intro h
    exact ⟨h 0 0, h 0 1, h 0 2, h 0 3, h 1 0, h 1 1, h 1 2, h 1 3⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ i j
    fin_cases i <;> fin_cases j <;> simp [Fin.rev] <;> simp_all

theorem S_inv_mul_mul_S (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M) :
    S⁻¹ * M * S = diagBlocks (upperBlock M) (lowerBlock M) := by
  obtain ⟨-, hrow⟩ := mem_rowStochastic_iff_sum.mp hM
  have r0 := hrow 0
  have r1 := hrow 1
  simp only [Fin.sum_univ_four] at r0 r1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := (strandSymmetric_iff M).mp hcs
  rw [S_inv, diagBlocks_eq, smul_mul_assoc, smul_mul_assoc]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [S, upperBlock, lowerBlock, lam, mu, alpha, alpha', beta, beta', c1, c2, c3, c4, c5, c6,
      c7, c8] <;> linarith

theorem S_mul_diagBlocks_mul_S_inv (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    S * diagBlocks A B * S⁻¹ = (2⁻¹ : ℝ) •
      !![A 0 0 + B 1 1, A 0 1 + B 1 0, A 0 1 - B 1 0, A 0 0 - B 1 1;
        A 1 0 + B 0 1, A 1 1 + B 0 0, A 1 1 - B 0 0, A 1 0 - B 0 1;
        A 1 0 - B 0 1, A 1 1 - B 0 0, A 1 1 + B 0 0, A 1 0 + B 0 1;
        A 0 0 - B 1 1, A 0 1 - B 1 0, A 0 1 + B 1 0, A 0 0 + B 1 1] := by
  rw [S_inv, diagBlocks_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply] <;>
    simp [S] <;> ring

theorem strandSymmetric_S_mul_diagBlocks_mul_S_inv (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    StrandSymmetric (S * diagBlocks A B * S⁻¹) := by
  rw [strandSymmetric_iff, S_mul_diagBlocks_mul_S_inv]
  simp

/-! ### Two-by-two blocks -/

section PairHom

variable (B : Matrix (Fin 2) (Fin 2) ℝ) (ν₁ ν₂ : ℝ)

-- The spectral idempotent `(B - ν₂) / (ν₁ - ν₂)`.
private noncomputable def idem₁ : Matrix (Fin 2) (Fin 2) ℝ :=
  (ν₁ - ν₂)⁻¹ • (B - algebraMap ℝ _ ν₂)

-- The spectral idempotent `(B - ν₁) / (ν₂ - ν₁)`.
private noncomputable def idem₂ : Matrix (Fin 2) (Fin 2) ℝ :=
  (ν₂ - ν₁)⁻¹ • (B - algebraMap ℝ _ ν₁)

variable {B ν₁ ν₂}

private theorem idem₁_add_idem₂ (hne : ν₁ ≠ ν₂) : idem₁ B ν₁ ν₂ + idem₂ B ν₁ ν₂ = 1 := by
  have hd : ν₁ - ν₂ ≠ 0 := sub_ne_zero.mpr hne
  rw [idem₁, idem₂, show (ν₂ - ν₁)⁻¹ = -(ν₁ - ν₂)⁻¹ by rw [← inv_neg, neg_sub], neg_smul,
    ← sub_eq_add_neg, ← smul_sub, sub_sub_sub_cancel_left, ← map_sub, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ hd, map_one]

private theorem commute_sub_sub (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    Commute (B - algebraMap ℝ _ a) (B - algebraMap ℝ _ b) :=
  ((Commute.refl B).sub_right (Algebra.commute_algebraMap_right b B)).sub_left
    (Algebra.commute_algebraMap_left a _)

private theorem idem₁_mul_idem₂
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    idem₁ B ν₁ ν₂ * idem₂ B ν₁ ν₂ = 0 := by
  rw [idem₁, idem₂, smul_mul_smul_comm, (commute_sub_sub B ν₂ ν₁).eq, h, smul_zero]

private theorem idem₂_mul_idem₁
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    idem₂ B ν₁ ν₂ * idem₁ B ν₁ ν₂ = 0 := by
  rw [idem₁, idem₂, smul_mul_smul_comm, h, smul_zero]

private theorem idem₁_mul_idem₁ (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    idem₁ B ν₁ ν₂ * idem₁ B ν₁ ν₂ = idem₁ B ν₁ ν₂ := by
  have := congrArg (idem₁ B ν₁ ν₂ * ·) (idem₁_add_idem₂ (B := B) hne)
  simpa [mul_add, idem₁_mul_idem₂ h] using this

private theorem idem₂_mul_idem₂ (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    idem₂ B ν₁ ν₂ * idem₂ B ν₁ ν₂ = idem₂ B ν₁ ν₂ := by
  have := congrArg (idem₂ B ν₁ ν₂ * ·) (idem₁_add_idem₂ (B := B) hne)
  simpa [mul_add, idem₂_mul_idem₁ h] using this

-- The algebra homomorphism `(x, y) ↦ x E₁ + y E₂` from `ℝ × ℝ`, for the spectral
-- idempotents `E₁, E₂` of a matrix `B` with `(B - ν₁)(B - ν₂) = 0` and `ν₁ ≠ ν₂`.
private noncomputable def pairHom (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    ℝ × ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  AlgHom.ofLinearMap
    ((LinearMap.fst ℝ ℝ ℝ).smulRight (idem₁ B ν₁ ν₂) +
      (LinearMap.snd ℝ ℝ ℝ).smulRight (idem₂ B ν₁ ν₂))
    (by simp [idem₁_add_idem₂ hne])
    (fun x y => by
      simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.fst_apply,
        LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm,
        idem₁_mul_idem₁ hne h, idem₂_mul_idem₂ hne h, idem₁_mul_idem₂ h, idem₂_mul_idem₁ h,
        smul_zero, add_zero, zero_add])

private theorem pairHom_apply (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) (p : ℝ × ℝ) :
    pairHom hne h p = p.1 • idem₁ B ν₁ ν₂ + p.2 • idem₂ B ν₁ ν₂ := rfl

private theorem pairHom_eig (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    pairHom hne h (ν₁, ν₂) = B := by
  have hd : ν₁ - ν₂ ≠ 0 := sub_ne_zero.mpr hne
  have hd' : ν₂ - ν₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [pairHom_apply, idem₁, idem₂, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  match_scalars <;> field_simp <;> ring

private theorem pairHom_continuous (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0) :
    Continuous (pairHom hne h) := by
  have : ⇑(pairHom hne h) = fun p => p.1 • idem₁ B ν₁ ν₂ + p.2 • idem₂ B ν₁ ν₂ :=
    funext (pairHom_apply hne h)
  rw [this]
  fun_prop

private theorem pairHom_injective (hne : ν₁ ≠ ν₂)
    (h : (B - algebraMap ℝ _ ν₁) * (B - algebraMap ℝ _ ν₂) = 0)
    (h₁ : idem₁ B ν₁ ν₂ ≠ 0) (h₂ : idem₂ B ν₁ ν₂ ≠ 0) :
    Function.Injective (pairHom hne h) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [pairHom_apply] at hp
  have e₁ := congrArg (· * idem₁ B ν₁ ν₂) hp
  have e₂ := congrArg (· * idem₂ B ν₁ ν₂) hp
  simp only [add_mul, smul_mul_assoc, idem₁_mul_idem₁ hne h, idem₂_mul_idem₁ h,
    idem₁_mul_idem₂ h, idem₂_mul_idem₂ hne h, smul_zero, add_zero, zero_add, zero_mul] at e₁ e₂
  exact Prod.ext ((smul_eq_zero.mp e₁).resolve_right h₁) ((smul_eq_zero.mp e₂).resolve_right h₂)

end PairHom

/-- A matrix commuting with `diag(P₁, P₂)`, where no complex eigenvalue of `P₁` is one of `P₂`,
is block diagonal. -/
private theorem eq_diagBlocks_of_commute {X : Matrix (Fin 4) (Fin 4) ℝ}
    {P₁ P₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hP : Disjoint (spectrum ℂ (P₁.map (algebraMap ℝ ℂ))) (spectrum ℂ (P₂.map (algebraMap ℝ ℂ))))
    (hX : X * diagBlocks P₁ P₂ = diagBlocks P₁ P₂ * X) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ,
      X = diagBlocks A B ∧ A * P₁ = P₁ * A ∧ B * P₂ = P₂ * B := by
  have e : ∀ i j, (X * diagBlocks P₁ P₂) i j = (diagBlocks P₁ P₂ * X) i j := fun i j => by
    rw [hX]
  simp only [diagBlocks_eq, Matrix.mul_apply, Fin.sum_univ_four] at e
  have hU : P₁ * !![X 0 2, X 0 3; X 1 2, X 1 3] = !![X 0 2, X 0 3; X 1 2, X 1 3] * P₂ := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 0 2; simp at this; linarith
    · have := e 0 3; simp at this; linarith
    · have := e 1 2; simp at this; linarith
    · have := e 1 3; simp at this; linarith
  have hV : P₂ * !![X 2 0, X 2 1; X 3 0, X 3 1] = !![X 2 0, X 2 1; X 3 0, X 3 1] * P₁ := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 2 0; simp at this; linarith
    · have := e 2 1; simp at this; linarith
    · have := e 3 0; simp at this; linarith
    · have := e 3 1; simp at this; linarith
  have hU0 := Matrix.eq_zero_of_mul_eq_mul_of_disjoint hP hU
  have hV0 := Matrix.eq_zero_of_mul_eq_mul_of_disjoint hP.symm hV
  refine ⟨!![X 0 0, X 0 1; X 1 0, X 1 1], !![X 2 2, X 2 3; X 3 2, X 3 3], ?_, ?_, ?_⟩
  · have u : ∀ i j, (!![X 0 2, X 0 3; X 1 2, X 1 3] : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 :=
      fun i j => by rw [hU0]; rfl
    have v : ∀ i j, (!![X 2 0, X 2 1; X 3 0, X 3 1] : Matrix (Fin 2) (Fin 2) ℝ) i j = 0 :=
      fun i j => by rw [hV0]; rfl
    have u00 := u 0 0
    have u01 := u 0 1
    have u10 := u 1 0
    have u11 := u 1 1
    have v00 := v 0 0
    have v01 := v 0 1
    have v10 := v 1 0
    have v11 := v 1 1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one] at u00 u01 u10 u11 v00 v01 v10 v11
    rw [diagBlocks_eq]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [u00, u01, u10, u11, v00, v01, v10, v11]
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 0 0; simp at this; linarith
    · have := e 0 1; simp at this; linarith
    · have := e 1 0; simp at this; linarith
    · have := e 1 1; simp at this; linarith
  · refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · have := e 2 2; simp at this; linarith
    · have := e 2 3; simp at this; linarith
    · have := e 3 2; simp at this; linarith
    · have := e 3 3; simp at this; linarith

/-! ### Block-diagonal algebra homomorphisms and exponentials -/

-- `(A, B) ↦ fromBlocks A 0 0 B` as an algebra homomorphism.
private def fromBlocksHom :
    Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ]
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  AlgHom.ofLinearMap
    { toFun := fun p => fromBlocks p.1 0 0 p.2
      map_add' := fun p q => by simp [fromBlocks_add]
      map_smul' := fun r p => by simp [fromBlocks_smul] }
    fromBlocks_one
    (fun p q => by simp [fromBlocks_multiply])

-- `(A, B) ↦ diag(A, B)` as an algebra homomorphism.
private def diagBlocksHom :
    Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  (reindexAlgEquiv ℝ ℝ finSumFinEquiv).toAlgHom.comp fromBlocksHom

private theorem diagBlocksHom_apply (p : Matrix (Fin 2) (Fin 2) ℝ × Matrix (Fin 2) (Fin 2) ℝ) :
    diagBlocksHom p = diagBlocks p.1 p.2 := rfl

private theorem continuous_diagBlocksHom : Continuous diagBlocksHom := by
  have : ⇑diagBlocksHom = fun p => diagBlocks p.1 p.2 := funext diagBlocksHom_apply
  rw [this]
  exact (continuous_fst.matrix_fromBlocks continuous_const continuous_const
    continuous_snd).matrix_reindex _ _

private theorem diagBlocks_inj {A B A' B' : Matrix (Fin 2) (Fin 2) ℝ} :
    diagBlocks A B = diagBlocks A' B' ↔ A = A' ∧ B = B' := by
  constructor
  · intro h
    have h' := (reindex finSumFinEquiv finSumFinEquiv).injective h
    rw [fromBlocks_inj] at h'
    exact ⟨h'.1, h'.2.2.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The exponential commutes with a continuous algebra homomorphism into matrices. -/
private theorem exp_algHom {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸]
    [CompleteSpace 𝔸] {n : ℕ} (φ : 𝔸 →ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ) (hφ : Continuous φ)
    (a : 𝔸) : NormedSpace.exp (φ a) = φ (NormedSpace.exp a) := by
  open scoped Norms.Operator in exact (NormedSpace.map_exp φ hφ a).symm

-- `S` as a unit.
private noncomputable def Sunit : (Matrix (Fin 4) (Fin 4) ℝ)ˣ where
  val := S
  inv := S⁻¹
  val_inv := by rw [S_inv]; exact mul_eq_one_comm.mp half_S_mul_S
  inv_val := by rw [S_inv]; exact half_S_mul_S

private theorem coe_Sunit : (Sunit : Matrix (Fin 4) (Fin 4) ℝ) = S := rfl

private theorem coe_Sunit_inv : ((Sunit⁻¹ : (Matrix (Fin 4) (Fin 4) ℝ)ˣ) :
    Matrix (Fin 4) (Fin 4) ℝ) = S⁻¹ := rfl

private theorem S_mul_S_inv : S * S⁻¹ = 1 := Sunit.val_inv

private theorem S_inv_mul_S : S⁻¹ * S = 1 := Sunit.inv_val

private theorem S_conj_S_inv_conj (X : Matrix (Fin 4) (Fin 4) ℝ) : S * (S⁻¹ * X * S) * S⁻¹ = X := by
  rw [show S * (S⁻¹ * X * S) * S⁻¹ = (S * S⁻¹) * X * (S * S⁻¹) by simp only [mul_assoc],
    S_mul_S_inv, one_mul, mul_one]

private theorem S_inv_conj_S_conj (X : Matrix (Fin 4) (Fin 4) ℝ) : S⁻¹ * (S * X * S⁻¹) * S = X := by
  rw [show S⁻¹ * (S * X * S⁻¹) * S = (S⁻¹ * S) * X * (S⁻¹ * S) by simp only [mul_assoc],
    S_inv_mul_S, one_mul, mul_one]

private theorem exp_S_conj (X : Matrix (Fin 4) (Fin 4) ℝ) :
    NormedSpace.exp (S * X * S⁻¹) = S * NormedSpace.exp X * S⁻¹ :=
  Matrix.exp_units_conj Sunit X

private theorem exp_S_inv_conj (X : Matrix (Fin 4) (Fin 4) ℝ) :
    NormedSpace.exp (S⁻¹ * X * S) = S⁻¹ * NormedSpace.exp X * S :=
  Matrix.exp_units_conj' Sunit X

/-! ### The two blocks of a strand-symmetric Markov matrix -/

private theorem upper_rel :
    (upperBlock M - algebraMap ℝ _ 1) * (upperBlock M - algebraMap ℝ _ (eig₁ M)) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [upperBlock, eig₁, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem upper_nonscalar (h1 : (1 : ℝ) ≠ eig₁ M) (c : ℝ) :
    upperBlock M ≠ algebraMap ℝ _ c := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [upperBlock, Algebra.algebraMap_eq_smul_one] at h01 h10
  exact h1 (by rw [eig₁]; linarith)

private theorem upper_idem₁_ne (h1 : (1 : ℝ) ≠ eig₁ M) : idem₁ (upperBlock M) 1 (eig₁ M) ≠ 0 := by
  intro h
  have hd : (1 : ℝ) - eig₁ M ≠ 0 := sub_ne_zero.mpr h1
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [idem₁, upperBlock, Algebra.algebraMap_eq_smul_one, hd] at h01 h10
  exact h1 (by rw [eig₁]; linarith)

private theorem upper_idem₂_ne (h1 : (1 : ℝ) ≠ eig₁ M) : idem₂ (upperBlock M) 1 (eig₁ M) ≠ 0 := by
  intro h
  have hd : eig₁ M - 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  simp [idem₂, upperBlock, Algebra.algebraMap_eq_smul_one, hd] at h01 h10
  exact h1 (by rw [eig₁]; linarith)

theorem lower_charpoly (t : ℝ) :
    (((alpha M - t) * (beta M - t) - alpha' M * beta' M : ℝ) : ℂ) =
      (t - eig₂ M) * (t - eig₃ M) := by
  have h : Complex.sqrt (disc M) ^ 2 =
      (((alpha M - beta M) ^ 2 + 4 * alpha' M * beta' M : ℝ) : ℂ) :=
    Complex.cpow_ofNat_inv_pow _ 2
  rw [eig₂, eig₃]
  push_cast at h ⊢
  linear_combination (1 / 4 : ℂ) * h

private theorem lower_nonscalar (hΔ : disc M ≠ 0) (c : ℝ) : lowerBlock M ≠ algebraMap ℝ _ c := by
  intro h
  have h00 : alpha M = c := by
    simpa [lowerBlock, Algebra.algebraMap_eq_smul_one] using congrFun (congrFun h 0) 0
  have h01 : alpha' M = 0 := by
    simpa [lowerBlock, Algebra.algebraMap_eq_smul_one] using congrFun (congrFun h 0) 1
  have h11 : beta M = c := by
    simpa [lowerBlock, Algebra.algebraMap_eq_smul_one] using congrFun (congrFun h 1) 1
  exact hΔ (by rw [disc, h00, h01, h11]; ring)

theorem eig₂_mul_eig₃ :
    eig₂ M * eig₃ M = ((alpha M * beta M - alpha' M * beta' M : ℝ) : ℂ) := by
  have h := lower_charpoly M 0
  simp only [sub_zero, zero_sub, mul_neg, neg_mul, neg_neg, Complex.ofReal_zero] at h
  rw [← h]

private theorem upper_charpoly_map :
    ((upperBlock M).charpoly).map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (eig₁ M : ℂ)) := by
  rw [charpoly_fin_two, trace_fin_two, det_fin_two]
  simp only [upperBlock, eig₁, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap]
  simp only [map_sub, map_add, map_mul, map_one, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_one]
  ring

private theorem lower_charpoly_map :
    ((lowerBlock M).charpoly).map (algebraMap ℝ ℂ) =
      (Polynomial.X - Polynomial.C (eig₂ M)) * (Polynomial.X - Polynomial.C (eig₃ M)) := by
  have hs : eig₂ M + eig₃ M = ((alpha M + beta M : ℝ) : ℂ) := by rw [eig₂, eig₃]; ring
  have hr : (Polynomial.X - Polynomial.C (eig₂ M)) * (Polynomial.X - Polynomial.C (eig₃ M)) =
      Polynomial.X ^ 2 - Polynomial.C (eig₂ M + eig₃ M) * Polynomial.X +
        Polynomial.C (eig₂ M * eig₃ M) := by
    simp only [map_add, map_mul]
    ring
  rw [hr, hs, eig₂_mul_eig₃, charpoly_fin_two, trace_fin_two, det_fin_two]
  simp [lowerBlock, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul]

-- When `1, λ₁` differ from `λ₂, λ₃`, no complex eigenvalue of the upper block is one of the
-- lower block.
private theorem spectrum_disjoint (h1₂ : (1 : ℂ) ≠ eig₂ M) (h1₃ : (1 : ℂ) ≠ eig₃ M)
    (h₂ : (eig₁ M : ℂ) ≠ eig₂ M) (h₃ : (eig₁ M : ℂ) ≠ eig₃ M) :
    Disjoint (spectrum ℂ ((upperBlock M).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((lowerBlock M).map (algebraMap ℝ ℂ))) := by
  refine Set.disjoint_left.2 fun μ hμ₁ hμ₂ => ?_
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map, upper_charpoly_map] at hμ₁
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_map, lower_charpoly_map] at hμ₂
  simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hμ₁ hμ₂
  rcases hμ₁ with rfl | rfl <;> rcases hμ₂ with h | h
  · exact h1₂ h
  · exact h1₃ h
  · exact h₂ h
  · exact h₃ h

/-! ### Real logarithms through the block decomposition -/

section Generic

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

/-- The real logarithms of a strand-symmetric Markov matrix, given an injective continuous
algebra homomorphism `φ₂` and `β₂` with `φ₂ β₂` the lower block. -/
private theorem exp_eq_iff_aux (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (h1 : (1 : ℝ) ≠ eig₁ M)
    (hdisj : Disjoint (spectrum ℂ ((upperBlock M).map (algebraMap ℝ ℂ)))
      (spectrum ℂ ((lowerBlock M).map (algebraMap ℝ ℂ))))
    (hnsc : ∀ c : ℝ, lowerBlock M ≠ algebraMap ℝ _ c)
    (φ₂ : 𝔸 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (hφ₂ : Continuous φ₂)
    (hinj : Function.Injective φ₂) (β₂ : 𝔸) (hβ₂ : φ₂ β₂ = lowerBlock M)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    NormedSpace.exp Q = M ↔ ∃ u : ℝ × ℝ, ∃ v : 𝔸, NormedSpace.exp u = ((1 : ℝ), eig₁ M) ∧
      NormedSpace.exp v = β₂ ∧
      Q = S * diagBlocks (pairHom h1 (upper_rel M) u) (φ₂ v) * S⁻¹ := by
  set φ₁ := pairHom h1 (upper_rel M) with hφ₁
  have hφ₁c : Continuous φ₁ := pairHom_continuous h1 (upper_rel M)
  have hφ₁i : Function.Injective φ₁ :=
    pairHom_injective h1 (upper_rel M) (upper_idem₁_ne M h1) (upper_idem₂_ne M h1)
  set Ψ : (ℝ × ℝ) × 𝔸 →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ := diagBlocksHom.comp (φ₁.prodMap φ₂)
    with hΨdef
  have hΨ : ∀ u v, Ψ (u, v) = diagBlocks (φ₁ u) (φ₂ v) := fun _ _ => rfl
  have hΨc : Continuous Ψ := continuous_diagBlocksHom.comp (hφ₁c.prodMap hφ₂)
  have hexpΨ : ∀ u v, NormedSpace.exp (diagBlocks (φ₁ u) (φ₂ v)) =
      diagBlocks (φ₁ (NormedSpace.exp u)) (φ₂ (NormedSpace.exp v)) := by
    intro u v
    rw [← hΨ, exp_algHom Ψ hΨc, ← hΨ]
    congr 1
    exact Prod.ext (Prod.fst_exp _) (Prod.snd_exp _)
  have hD :
      diagBlocks (upperBlock M) (lowerBlock M) = diagBlocks (φ₁ ((1 : ℝ), eig₁ M)) (φ₂ β₂) := by
    rw [hφ₁, pairHom_eig, hβ₂]
  constructor
  · intro hQ
    have hexpQ' : NormedSpace.exp (S⁻¹ * Q * S) = diagBlocks (upperBlock M) (lowerBlock M) := by
      rw [exp_S_inv_conj, hQ, S_inv_mul_mul_S M hM hcs]
    have hcomm : S⁻¹ * Q * S * diagBlocks (upperBlock M) (lowerBlock M) =
        diagBlocks (upperBlock M) (lowerBlock M) * (S⁻¹ * Q * S) := by
      rw [← hexpQ']
      exact ((Commute.refl _).exp_right).eq
    obtain ⟨A, B, hAB, hA, hB⟩ := eq_diagBlocks_of_commute hdisj hcomm
    obtain ⟨a, b, rfl⟩ := Matrix.exists_eq_smul_one_add_smul_of_commute (upper_nonscalar M h1) hA
    obtain ⟨c, d, rfl⟩ := Matrix.exists_eq_smul_one_add_smul_of_commute hnsc hB
    have e₁ : φ₁ (a • 1 + b • ((1 : ℝ), eig₁ M)) = a • 1 + b • upperBlock M := by
      rw [map_add, map_smul, map_smul, map_one, hφ₁, pairHom_eig]
    have e₂ : φ₂ (c • 1 + d • β₂) = c • 1 + d • lowerBlock M := by
      rw [map_add, map_smul, map_smul, map_one, hβ₂]
    refine ⟨a • 1 + b • ((1 : ℝ), eig₁ M), c • 1 + d • β₂, ?_⟩
    have key := hexpQ'
    rw [hAB, ← e₁, ← e₂, hexpΨ, hD, diagBlocks_inj] at key
    refine ⟨hφ₁i key.1, hinj key.2, ?_⟩
    rw [e₁, e₂, ← hAB, S_conj_S_inv_conj]
  · rintro ⟨u, v, hu, hv, rfl⟩
    rw [exp_S_conj, hexpΨ, hu, hv, ← hD, ← S_inv_mul_mul_S M hM hcs, S_conj_S_inv_conj]

end Generic

/-! ### Explicit blocks -/

private theorem exp_prod_eq_iff (u : ℝ × ℝ) (a b : ℝ) :
    NormedSpace.exp u = (a, b) ↔ 0 < a ∧ 0 < b ∧ u = (Real.log a, Real.log b) := by
  have h : NormedSpace.exp u = (Real.exp u.1, Real.exp u.2) := by
    rw [Real.exp_eq_exp_ℝ]
    exact Prod.ext (Prod.fst_exp _) (Prod.snd_exp _)
  rw [h, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_pos _, by simp [Real.log_exp]⟩
  · rintro ⟨ha, hb, rfl⟩
    exact ⟨Real.exp_log ha, Real.exp_log hb⟩

private theorem upper_log_block (h1 : (1 : ℝ) ≠ eig₁ M) :
    pairHom h1 (upper_rel M) (0, logX M) = !![alpha₁ M, -alpha₁ M; -beta₁ M, beta₁ M] := by
  have hd : eig₁ M - 1 ≠ 0 := sub_ne_zero.mpr h1.symm
  have hd' : 2 - lam M - mu M ≠ 0 := by
    intro h; apply hd; rw [eig₁]; linarith
  rw [pairHom_apply, idem₁, idem₂, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [upperBlock, alpha₁, beta₁, eig₁] at hd ⊢ <;>
    field_simp <;> ring

theorem S_mul_diagBlocks_map (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (S * diagBlocks A B * S⁻¹).map (algebraMap ℝ ℂ) =
      S.map (algebraMap ℝ ℂ) * diagBlocks (A.map (algebraMap ℝ ℂ)) (B.map (algebraMap ℝ ℂ)) *
        S⁻¹.map (algebraMap ℝ ℂ) := by
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  rw [diagBlocks_eq, diagBlocks_eq]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp

/-! ### The case `Δ > 0` -/

-- The real eigenvalues `((α + β) ± √Δ) / 2` of the lower block when `Δ ≥ 0`.
private noncomputable def rootPlus : ℝ := (alpha M + beta M + Real.sqrt (disc M)) / 2

private noncomputable def rootMinus : ℝ := (alpha M + beta M - Real.sqrt (disc M)) / 2

private theorem eig_of_nonneg (h : 0 ≤ disc M) :
    eig₂ M = (rootPlus M : ℂ) ∧ eig₃ M = (rootMinus M : ℂ) := by
  have hs : Complex.sqrt (disc M) = (Real.sqrt (disc M) : ℂ) := by
    rw [Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr h), Complex.ofReal_re]
  refine ⟨?_, ?_⟩ <;> simp only [eig₂, eig₃, rootPlus, rootMinus, hs] <;> push_cast <;> ring

private theorem rootPlus_ne (h : 0 < disc M) : rootPlus M ≠ rootMinus M := by
  have := Real.sqrt_pos.mpr h
  rw [rootPlus, rootMinus]
  intro h'
  linarith

private theorem lower_rel_pos (h : 0 ≤ disc M) :
    (lowerBlock M - algebraMap ℝ _ (rootPlus M)) *
      (lowerBlock M - algebraMap ℝ _ (rootMinus M)) = 0 := by
  have hs := Real.sq_sqrt h
  have hd : disc M = (alpha M - beta M) ^ 2 + 4 * alpha' M * beta' M := rfl
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [lowerBlock, rootPlus, rootMinus, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linarith [hs, hd]

private theorem lower_idem_ne_of_pos (h : 0 < disc M) (r : ℝ) (c : ℝ) (hc : c ≠ 0) :
    c • (lowerBlock M - algebraMap ℝ _ r) ≠ 0 := by
  intro h0
  rcases smul_eq_zero.mp h0 with h0 | h0
  · exact hc h0
  have e01 : alpha' M = 0 := by
    simpa [lowerBlock, Algebra.algebraMap_eq_smul_one] using congrFun (congrFun h0 0) 1
  have e10 : beta' M = 0 := by
    simpa [lowerBlock, Algebra.algebraMap_eq_smul_one] using congrFun (congrFun h0 1) 0
  have e00 : alpha M = r := by
    have := congrFun (congrFun h0 0) 0
    simp [lowerBlock, Algebra.algebraMap_eq_smul_one] at this
    linarith
  have e11 : beta M = r := by
    have := congrFun (congrFun h0 1) 1
    simp [lowerBlock, Algebra.algebraMap_eq_smul_one] at this
    linarith
  have : disc M = 0 := by rw [disc, e01, e10, e00, e11]; ring
  linarith

-- The algebra homomorphism `ℝ × ℝ → M₂(ℝ)` of the lower block when `Δ > 0`.
private noncomputable def lowerHomPos (h : 0 < disc M) :
    ℝ × ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  pairHom (rootPlus_ne M h) (lower_rel_pos M h.le)

private theorem lowerHomPos_injective (h : 0 < disc M) :
    Function.Injective (lowerHomPos M h) :=
  pairHom_injective _ _
    (lower_idem_ne_of_pos M h _ _ (inv_ne_zero (sub_ne_zero.mpr (rootPlus_ne M h))))
    (lower_idem_ne_of_pos M h _ _ (inv_ne_zero (sub_ne_zero.mpr (rootPlus_ne M h).symm)))

private theorem rootMinus_le_rootPlus : rootMinus M ≤ rootPlus M := by
  have := Real.sqrt_nonneg (disc M)
  rw [rootPlus, rootMinus]
  linarith

private theorem logY_zero_of_pos (h : 0 < disc M) (h3 : 0 < rootMinus M) :
    logY M 0 = (Real.log (rootPlus M) : ℂ) := by
  rw [logY, (eig_of_nonneg M h.le).1,
    ← Complex.ofReal_log (h3.le.trans (rootMinus_le_rootPlus M))]
  simp

private theorem logZ_zero_of_pos (h : 0 < disc M) (h3 : 0 < rootMinus M) :
    logZ M 0 = (Real.log (rootMinus M) : ℂ) := by
  rw [logZ, (eig_of_nonneg M h.le).2, ← Complex.ofReal_log h3.le]
  simp

private theorem lowerHomPos_log (h : 0 < disc M) (h3 : 0 < rootMinus M) :
    !![delta M 0, epsilon M 0; phi M 0, gamma M 0] =
      (lowerHomPos M h (Real.log (rootPlus M), Real.log (rootMinus M))).map
        (algebraMap ℝ ℂ) := by
  have hq : Real.sqrt (disc M) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hreal : lowerHomPos M h (Real.log (rootPlus M), Real.log (rootMinus M)) =
      !![((Real.log (rootPlus M) + Real.log (rootMinus M)) + (alpha M - beta M) *
          ((Real.log (rootPlus M) - Real.log (rootMinus M)) / Real.sqrt (disc M))) / 2,
        alpha' M * ((Real.log (rootPlus M) - Real.log (rootMinus M)) / Real.sqrt (disc M));
        beta' M * ((Real.log (rootPlus M) - Real.log (rootMinus M)) / Real.sqrt (disc M)),
        ((Real.log (rootPlus M) + Real.log (rootMinus M)) - (alpha M - beta M) *
          ((Real.log (rootPlus M) - Real.log (rootMinus M)) / Real.sqrt (disc M))) / 2] := by
    have hd₁ : rootPlus M - rootMinus M = Real.sqrt (disc M) := by rw [rootPlus, rootMinus]; ring
    have hd₂ : rootMinus M - rootPlus M = -Real.sqrt (disc M) := by rw [← hd₁]; ring
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [lowerHomPos, pairHom_apply, idem₁, idem₂, Algebra.algebraMap_eq_smul_one, hd₁, hd₂,
        lowerBlock] <;>
      field_simp <;>
      simp only [rootPlus, rootMinus] <;>
      ring
  rw [hreal]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [delta, gamma, epsilon, phi, logY_zero_of_pos M h h3, logZ_zero_of_pos M h h3,
      Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr h.le), Complex.ofReal_re] <;>
    simp

/-! ### The case `Δ < 0` -/

-- `ω = √(-Δ) / 2`.
private noncomputable def halfRoot : ℝ := Real.sqrt (-disc M) / 2

private theorem halfRoot_pos (h : disc M < 0) : 0 < halfRoot M := by
  have := Real.sqrt_pos.mpr (neg_pos.mpr h)
  rw [halfRoot]
  linarith

-- `J = (M₂ - (α + β) / 2) / ω`, a square root of `-1` when `Δ < 0`.
private noncomputable def rotJ : Matrix (Fin 2) (Fin 2) ℝ :=
  (halfRoot M)⁻¹ • (lowerBlock M - ((alpha M + beta M) / 2) • 1)

private theorem rotJ_mul_rotJ (h : disc M < 0) : rotJ M * rotJ M = -1 := by
  have hω := (halfRoot_pos M h).ne'
  have hs : Real.sqrt (-disc M) ^ 2 = -disc M := Real.sq_sqrt (neg_nonneg.mpr h.le)
  have hd : disc M = (alpha M - beta M) ^ 2 + 4 * alpha' M * beta' M := rfl
  have hω2 : halfRoot M ^ 2 = -disc M / 4 := by rw [halfRoot, div_pow, hs]; ring
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [rotJ, lowerBlock, Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;>
    first | ring1 | linarith [hω2, hd]

-- The algebra homomorphism `ℂ → M₂(ℝ)`, `a + b i ↦ a + b J`, when `Δ < 0`.
private noncomputable def lowerHomNeg (h : disc M < 0) : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Complex.liftAux (rotJ M) (rotJ_mul_rotJ M h)

private theorem lowerHomNeg_apply (h : disc M < 0) (z : ℂ) :
    lowerHomNeg M h z = z.re • 1 + z.im • rotJ M := by
  rw [lowerHomNeg, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

private theorem lowerHomNeg_injective (h : disc M < 0) : Function.Injective (lowerHomNeg M h) :=
  (lowerHomNeg M h : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ).injective

private theorem lowerHomNeg_continuous (h : disc M < 0) : Continuous (lowerHomNeg M h) :=
  (lowerHomNeg M h).toLinearMap.continuous_of_finiteDimensional

private theorem eig₂_of_neg (h : disc M < 0) :
    eig₂ M = (((alpha M + beta M) / 2 : ℝ) : ℂ) + (halfRoot M : ℂ) * I := by
  have hn : (0 : ℝ) ≤ -disc M := by linarith
  rw [eig₂, show (disc M : ℂ) = -((-disc M : ℝ) : ℂ) by push_cast; ring,
    Complex.sqrt_neg_of_nonneg (Complex.zero_le_real.mpr hn),
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr hn), Complex.ofReal_re, halfRoot]
  push_cast
  ring

private theorem eig₃_of_neg (h : disc M < 0) : eig₃ M = conj (eig₂ M) := by
  have e : eig₃ M = ((alpha M + beta M : ℝ) : ℂ) - eig₂ M := by rw [eig₂, eig₃]; ring
  rw [e, eig₂_of_neg M h]
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem lowerHomNeg_eig (h : disc M < 0) : lowerHomNeg M h (eig₂ M) = lowerBlock M := by
  have hω := (halfRoot_pos M h).ne'
  rw [lowerHomNeg_apply, eig₂_of_neg M h]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, rotJ, smul_smul, mul_inv_cancel₀ hω, one_smul]
  abel

private theorem arg_eig₂_ne_pi (h : disc M < 0) : (eig₂ M).arg ≠ Real.pi := by
  rw [Ne, Complex.arg_eq_pi_iff, eig₂_of_neg M h]
  simp [(halfRoot_pos M h).ne']

private theorem logZ_of_neg (h : disc M < 0) (k : ℤ) : logZ M k = conj (logY M k) := by
  rw [logZ, logY, eig₃_of_neg M h, Complex.log_conj _ (arg_eig₂_ne_pi M h)]
  simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem lowerHomNeg_log (h : disc M < 0) (k : ℤ) :
    !![delta M k, epsilon M k; phi M k, gamma M k] =
      (lowerHomNeg M h (logY M k)).map (algebraMap ℝ ℂ) := by
  have hω := (halfRoot_pos M h).ne'
  have hsum : logY M k + logZ M k = ((2 * (logY M k).re : ℝ) : ℂ) := by
    rw [logZ_of_neg M h, Complex.add_conj]
  have hsq : Complex.sqrt (disc M) = ((2 * halfRoot M : ℝ) : ℂ) * I := by
    have e : Complex.sqrt (disc M) = 2 * eig₂ M - ((alpha M + beta M : ℝ) : ℂ) := by
      rw [eig₂]; ring
    rw [e, eig₂_of_neg M h]
    push_cast
    ring
  have hdiv : (logY M k - logZ M k) / Complex.sqrt (disc M) =
      (((logY M k).im / halfRoot M : ℝ) : ℂ) := by
    rw [logZ_of_neg M h, Complex.sub_conj, hsq]
    have hω' : (halfRoot M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hden : ((2 * halfRoot M : ℝ) : ℂ) * I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero hω)) I_ne_zero
    rw [div_eq_iff hden]
    push_cast
    field_simp
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [delta, gamma, epsilon, phi, hsum, hdiv] <;>
    simp [lowerHomNeg_apply, rotJ, lowerBlock] <;>
    field_simp <;>
    ring

/-! ### Main statements -/

theorem charpoly_map_eq (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M) :
    (M.map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (eig₁ M : ℂ)) *
        (Polynomial.X - Polynomial.C (eig₂ M)) * (Polynomial.X - Polynomial.C (eig₃ M)) := by
  have hc : M.charpoly = (diagBlocks (upperBlock M) (lowerBlock M)).charpoly := by
    rw [← charpoly_units_conj Sunit (diagBlocks (upperBlock M) (lowerBlock M)), coe_Sunit,
      ← S_inv_mul_mul_S M hM hcs, S_conj_S_inv_conj]
  rw [charpoly_map, hc, charpoly_reindex, charpoly_fromBlocks_zero₁₂, Polynomial.map_mul,
    upper_charpoly_map, lower_charpoly_map]
  ring

-- The pairwise distinctness of the four eigenvalues, unpacked.
private theorem distinct_facts
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M]) :
    (1 : ℝ) ≠ eig₁ M ∧ (1 : ℂ) ≠ eig₂ M ∧ (1 : ℂ) ≠ eig₃ M ∧ (eig₁ M : ℂ) ≠ eig₂ M ∧
      (eig₁ M : ℂ) ≠ eig₃ M ∧ disc M ≠ 0 := by
  have h01 := hdist.ne (show (0 : Fin 4) ≠ 1 by decide)
  have h02 := hdist.ne (show (0 : Fin 4) ≠ 2 by decide)
  have h03 := hdist.ne (show (0 : Fin 4) ≠ 3 by decide)
  have h12 := hdist.ne (show (1 : Fin 4) ≠ 2 by decide)
  have h13 := hdist.ne (show (1 : Fin 4) ≠ 3 by decide)
  have h23 := hdist.ne (show (2 : Fin 4) ≠ 3 by decide)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h01 h02 h03 h12 h13 h23
  refine ⟨fun h => h01 (by rw [← h]; simp), h02, h03, h12, h13, fun h => h23 ?_⟩
  rw [eig₂, eig₃, h, Complex.ofReal_zero, Complex.sqrt_zero]
  ring

private theorem eq_re_of_eq_map {B : Matrix (Fin 2) (Fin 2) ℝ} {a b c d : ℂ}
    (h : !![a, b; c, d] = B.map (algebraMap ℝ ℂ)) :
    B = !![a.re, b.re; c.re, d.re] ∧
      !![a, b; c, d] = (!![a.re, b.re; c.re, d.re] : Matrix (Fin 2) (Fin 2) ℝ).map
        (algebraMap ℝ ℂ) := by
  have hB : B = !![a.re, b.re; c.re, d.re] := by
    refine Matrix.ext fun i j => ?_
    have := congrArg Complex.re (congrFun (congrFun h i) j)
    fin_cases i <;> fin_cases j <;> simpa using this.symm
  exact ⟨hB, hB ▸ h⟩

theorem isRateMatrix_S_mul_diagBlocks_iff (a b d e f g : ℝ) :
    IsRateMatrix (S * diagBlocks !![a, -a; -b, b] !![d, e; f, g] * S⁻¹) ↔
      |f| ≤ -a ∧ |e| ≤ -b ∧ g ≤ a ∧ d ≤ b := by
  rw [S_mul_diagBlocks_mul_S_inv]
  constructor
  · intro h
    have q01 := h.nonneg_of_ne (i := 0) (j := 1) (by decide)
    have q02 := h.nonneg_of_ne (i := 0) (j := 2) (by decide)
    have q03 := h.nonneg_of_ne (i := 0) (j := 3) (by decide)
    have q10 := h.nonneg_of_ne (i := 1) (j := 0) (by decide)
    have q12 := h.nonneg_of_ne (i := 1) (j := 2) (by decide)
    have q13 := h.nonneg_of_ne (i := 1) (j := 3) (by decide)
    simp at q01 q02 q03 q10 q12 q13
    refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      by linarith, by linarith⟩
  · rintro ⟨hf, he, hg, hd⟩
    obtain ⟨hf1, hf2⟩ := abs_le.mp hf
    obtain ⟨he1, he2⟩ := abs_le.mp he
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
    · fin_cases i <;> simp [Fin.sum_univ_four] <;> ring

private theorem exp_eq_iff_pos (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M]) (hpos : 0 < disc M)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    NormedSpace.exp Q = M ↔ 0 < eig₁ M ∧ 0 < rootMinus M ∧
      Q = S * diagBlocks !![alpha₁ M, -alpha₁ M; -beta₁ M, beta₁ M]
        !![(delta M 0).re, (epsilon M 0).re; (phi M 0).re, (gamma M 0).re] * S⁻¹ := by
  obtain ⟨h1, h1₂, h1₃, h₂, h₃, -⟩ := distinct_facts M hdist
  rw [exp_eq_iff_aux M hM hcs h1 (spectrum_disjoint M h1₂ h1₃ h₂ h₃) (lower_nonscalar M hpos.ne')
    (lowerHomPos M hpos) (pairHom_continuous _ _) (lowerHomPos_injective M hpos)
    (rootPlus M, rootMinus M) (pairHom_eig _ _) Q]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨-, hl1, rfl⟩ := (exp_prod_eq_iff u 1 (eig₁ M)).mp hu
    obtain ⟨-, h3, rfl⟩ := (exp_prod_eq_iff v _ _).mp hv
    refine ⟨hl1, h3, ?_⟩
    rw [Real.log_one, show Real.log (eig₁ M) = logX M from rfl, upper_log_block M h1,
      (eq_re_of_eq_map (lowerHomPos_log M hpos h3)).1]
  · rintro ⟨hl1, h3, rfl⟩
    refine ⟨(0, logX M), (Real.log (rootPlus M), Real.log (rootMinus M)), ?_, ?_, ?_⟩
    · exact (exp_prod_eq_iff _ _ _).mpr ⟨one_pos, hl1, by rw [Real.log_one]; rfl⟩
    · exact (exp_prod_eq_iff _ _ _).mpr ⟨h3.trans_le (rootMinus_le_rootPlus M), h3, rfl⟩
    · rw [upper_log_block M h1, ← (eq_re_of_eq_map (lowerHomPos_log M hpos h3)).1]

private theorem eig₂_ne_zero_of_neg (hneg : disc M < 0) : eig₂ M ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  rw [eig₂_of_neg M hneg] at this
  simp [(halfRoot_pos M hneg).ne'] at this

private theorem exp_eq_iff_neg (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M]) (hneg : disc M < 0)
    (Q : Matrix (Fin 4) (Fin 4) ℝ) :
    NormedSpace.exp Q = M ↔ 0 < eig₁ M ∧ ∃ k : ℤ,
      Q = S * diagBlocks !![alpha₁ M, -alpha₁ M; -beta₁ M, beta₁ M]
        !![(delta M k).re, (epsilon M k).re; (phi M k).re, (gamma M k).re] * S⁻¹ := by
  obtain ⟨h1, h1₂, h1₃, h₂, h₃, -⟩ := distinct_facts M hdist
  have heig := eig₂_ne_zero_of_neg M hneg
  rw [exp_eq_iff_aux M hM hcs h1 (spectrum_disjoint M h1₂ h1₃ h₂ h₃) (lower_nonscalar M hneg.ne)
    (lowerHomNeg M hneg) (lowerHomNeg_continuous M hneg) (lowerHomNeg_injective M hneg)
    (eig₂ M) (lowerHomNeg_eig M hneg) Q]
  have hexpY : ∀ k : ℤ, NormedSpace.exp (logY M k) = eig₂ M := by
    intro k
    rw [← Complex.exp_eq_exp_ℂ, logY, Complex.exp_add, Complex.exp_log heig,
      show (2 * (k : ℂ) * Real.pi * I) = k * (2 * Real.pi * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  constructor
  · rintro ⟨u, v, hu, hv, rfl⟩
    obtain ⟨-, hl1, rfl⟩ := (exp_prod_eq_iff u 1 (eig₁ M)).mp hu
    rw [← hexpY 0, ← Complex.exp_eq_exp_ℂ, Complex.exp_eq_exp_iff_exists_int] at hv
    obtain ⟨k, rfl⟩ := hv
    refine ⟨hl1, k, ?_⟩
    have hy : logY M 0 + k * (2 * Real.pi * I) = logY M k := by
      simp only [logY]
      push_cast
      ring
    rw [Real.log_one, show Real.log (eig₁ M) = logX M from rfl, upper_log_block M h1, hy,
      (eq_re_of_eq_map (lowerHomNeg_log M hneg k)).1]
  · rintro ⟨hl1, k, rfl⟩
    refine ⟨(0, logX M), logY M k, ?_, hexpY k, ?_⟩
    · exact (exp_prod_eq_iff _ _ _).mpr ⟨one_pos, hl1, by rw [Real.log_one]; rfl⟩
    · rw [upper_log_block M h1, ← (eq_re_of_eq_map (lowerHomNeg_log M hneg k)).1]

private theorem upper_map :
    (!![alpha₁ M, -alpha₁ M; -beta₁ M, beta₁ M] : Matrix (Fin 2) (Fin 2) ℝ).map
      (algebraMap ℝ ℂ) = !![(alpha₁ M : ℂ), -alpha₁ M; -beta₁ M, beta₁ M] := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp

-- Every real logarithm of `M` is `logCandidate M k` for an admissible `k`, and is
-- strand-symmetric.
theorem exists_eq_logCandidate (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M])
    (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : NormedSpace.exp Q = M) :
    ∃ k : ℤ, (0 < disc M → k = 0) ∧ Q.map (algebraMap ℝ ℂ) = logCandidate M k ∧
      StrandSymmetric Q := by
  rcases (distinct_facts M hdist).2.2.2.2.2.lt_or_gt with hneg | hpos
  · obtain ⟨-, k, rfl⟩ := (exp_eq_iff_neg M hM hcs hdist hneg Q).mp hQ
    refine ⟨k, fun h => absurd h (not_lt.mpr hneg.le), ?_,
      strandSymmetric_S_mul_diagBlocks_mul_S_inv _ _⟩
    rw [S_mul_diagBlocks_map, logCandidate, upper_map,
      ← (eq_re_of_eq_map (lowerHomNeg_log M hneg k)).2]
  · obtain ⟨-, h3, rfl⟩ := (exp_eq_iff_pos M hM hcs hdist hpos Q).mp hQ
    refine ⟨0, fun _ => rfl, ?_, strandSymmetric_S_mul_diagBlocks_mul_S_inv _ _⟩
    rw [S_mul_diagBlocks_map, logCandidate, upper_map,
      ← (eq_re_of_eq_map (lowerHomPos_log M hpos h3)).2]

-- For admissible `k` the quantities `δ(k)`, `ε(k)`, `φ(k)`, `γ(k)` are real.
theorem im_eq_zero (k : ℤ)
    (hk : disc M < 0 ∨ (0 < disc M ∧ k = 0 ∧ Real.sqrt (disc M) < alpha M + beta M)) :
    (delta M k).im = 0 ∧ (epsilon M k).im = 0 ∧ (phi M k).im = 0 ∧ (gamma M k).im = 0 := by
  have key : !![delta M k, epsilon M k; phi M k, gamma M k] =
      (!![(delta M k).re, (epsilon M k).re; (phi M k).re, (gamma M k).re] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) := by
    rcases hk with hneg | ⟨hpos, rfl, h3⟩
    · exact (eq_re_of_eq_map (lowerHomNeg_log M hneg k)).2
    · refine (eq_re_of_eq_map (lowerHomPos_log M hpos ?_)).2
      rw [rootMinus]
      linarith
  have e : ∀ i j, (!![delta M k, epsilon M k; phi M k, gamma M k] : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((!![(delta M k).re, (epsilon M k).re; (phi M k).re, (gamma M k).re] :
        Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ)) i j := fun i j => by rw [key]
  have e00 := congrArg Complex.im (e 0 0)
  have e01 := congrArg Complex.im (e 0 1)
  have e10 := congrArg Complex.im (e 1 0)
  have e11 := congrArg Complex.im (e 1 1)
  simp at e00 e01 e10 e11
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

-- The embeddability criterion.
theorem embeddable_iff (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M]) :
    (∃ Q, IsRateMatrix Q ∧ NormedSpace.exp Q = M) ↔
      0 < eig₁ M ∧ (0 < disc M → Real.sqrt (disc M) < alpha M + beta M) ∧
        ∃ k : ℤ, (0 < disc M → k = 0) ∧ |(phi M k).re| ≤ -alpha₁ M ∧
          |(epsilon M k).re| ≤ -beta₁ M ∧ (gamma M k).re ≤ alpha₁ M ∧
            (delta M k).re ≤ beta₁ M := by
  rcases (distinct_facts M hdist).2.2.2.2.2.lt_or_gt with hneg | hpos
  · have hn : ¬ 0 < disc M := not_lt.mpr hneg.le
    simp only [exp_eq_iff_neg M hM hcs hdist hneg, hn, false_imp_iff, true_and]
    constructor
    · rintro ⟨Q, hQr, hl1, k, rfl⟩
      exact ⟨hl1, k, (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mp hQr⟩
    · rintro ⟨hl1, k, hk⟩
      exact ⟨_, (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mpr hk, hl1, k, rfl⟩
  · have hroot : 0 < rootMinus M ↔ Real.sqrt (disc M) < alpha M + beta M := by
      rw [rootMinus]
      constructor <;> intro h <;> linarith
    simp only [exp_eq_iff_pos M hM hcs hdist hpos, hpos, true_imp_iff, ← hroot, exists_eq_left]
    constructor
    · rintro ⟨Q, hQr, hl1, h3, rfl⟩
      exact ⟨hl1, h3, (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mp hQr⟩
    · rintro ⟨hl1, h3, hk⟩
      exact ⟨_, (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mpr hk, hl1, h3, rfl⟩

-- Embeddability coincides with embeddability by a strand-symmetric rate matrix.
theorem embeddable_iff_strandSymmetric (hM : M ∈ rowStochastic ℝ (Fin 4))
    (hcs : StrandSymmetric M)
    (hdist : Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M]) :
    (∃ Q, IsRateMatrix Q ∧ NormedSpace.exp Q = M) ↔
      ∃ Q, IsRateMatrix Q ∧ StrandSymmetric Q ∧ NormedSpace.exp Q = M := by
  constructor
  · rintro ⟨Q, hQr, hQ⟩
    exact ⟨Q, hQr, (exists_eq_logCandidate M hM hcs hdist Q hQ).choose_spec.2.2, hQ⟩
  · rintro ⟨Q, hQr, -, hQ⟩
    exact ⟨Q, hQr, hQ⟩

/-! ### Non-identifiable rates on a set of positive measure -/

-- The real parts of `δ(k)`, `γ(k)`, `ε(k)`, `φ(k)` when `Δ < 0`.
private theorem re_formulas (h : disc M < 0) (k : ℤ) :
    (delta M k).re = Real.log ‖eig₂ M‖ +
        ((eig₂ M).arg + 2 * Real.pi * k) * ((halfRoot M)⁻¹ * ((alpha M - beta M) / 2)) ∧
      (gamma M k).re = Real.log ‖eig₂ M‖ +
        ((eig₂ M).arg + 2 * Real.pi * k) * ((halfRoot M)⁻¹ * ((beta M - alpha M) / 2)) ∧
      (epsilon M k).re = ((eig₂ M).arg + 2 * Real.pi * k) * ((halfRoot M)⁻¹ * alpha' M) ∧
      (phi M k).re = ((eig₂ M).arg + 2 * Real.pi * k) * ((halfRoot M)⁻¹ * beta' M) := by
  have key := lowerHomNeg_log M h k
  have e : ∀ i j, (!![delta M k, epsilon M k; phi M k, gamma M k] : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((lowerHomNeg M h (logY M k)).map (algebraMap ℝ ℂ)) i j := fun i j => by rw [key]
  have hy : (logY M k).re = Real.log ‖eig₂ M‖ ∧ (logY M k).im = (eig₂ M).arg + 2 * Real.pi * k :=
    ⟨by simp [logY, Complex.log_re], by simp [logY, Complex.log_im]; ring⟩
  have e00 := congrArg Complex.re (e 0 0)
  have e01 := congrArg Complex.re (e 0 1)
  have e10 := congrArg Complex.re (e 1 0)
  have e11 := congrArg Complex.re (e 1 1)
  simp [lowerHomNeg_apply, rotJ, lowerBlock, hy.1, hy.2] at e00 e01 e10 e11
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private theorem injective_of_neg (hneg : disc M < 0) (h1 : eig₁ M ≠ 1) :
    Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M] := by
  have h2 : (eig₂ M).im = halfRoot M := by rw [eig₂_of_neg M hneg]; simp
  have h3 : (eig₃ M).im = -halfRoot M := by rw [eig₃_of_neg M hneg, Complex.conj_im, h2]
  have hω := halfRoot_pos M hneg
  have hre : ∀ z : ℂ, z.im = 0 → z ≠ eig₂ M ∧ z ≠ eig₃ M := fun z hz =>
    ⟨fun h => by rw [h, h2] at hz; linarith, fun h => by rw [h, h3] at hz; linarith⟩
  have n01 : (1 : ℂ) ≠ eig₁ M := fun h => h1 (by exact_mod_cast h.symm)
  have n12 := hre 1 (by simp)
  have n34 := hre (eig₁ M) (by simp)
  have n23 : eig₂ M ≠ eig₃ M := fun h => by
    have := congrArg Complex.im h
    rw [h2, h3] at this
    linarith
  have key : ∀ i j : Fin 4, i ≠ j →
      ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M] i ≠ ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M] j := by
    intro i j hne
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hne
      | simpa using n01 | simpa using n01.symm | simpa using n12.1 | simpa using n12.1.symm
      | simpa using n12.2 | simpa using n12.2.symm | simpa using n34.1 | simpa using n34.1.symm
      | simpa using n34.2 | simpa using n34.2.symm | simpa using n23 | simpa using n23.symm
  exact fun i j hij => by_contra fun hne => key i j hne hij

-- Two distinct generators, and every generator strand-symmetric, when `Δ < 0`, `0 < λ₁ < 1` and
-- both `k = 0` and `k = -1` satisfy the criterion's inequalities.
private theorem two_generators (hM : M ∈ rowStochastic ℝ (Fin 4)) (hcs : StrandSymmetric M)
    (hneg : disc M < 0) (h1 : 0 < eig₁ M) (h1' : eig₁ M < 1)
    (hk : ∀ k ∈ ({0, -1} : Set ℤ), |(phi M k).re| ≤ -alpha₁ M ∧ |(epsilon M k).re| ≤ -beta₁ M ∧
      (gamma M k).re ≤ alpha₁ M ∧ (delta M k).re ≤ beta₁ M) :
    (∃ Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ, Q₁ ≠ Q₂ ∧ IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
      NormedSpace.exp Q₁ = M ∧ NormedSpace.exp Q₂ = M) ∧
      ∀ Q, IsRateMatrix Q → NormedSpace.exp Q = M → StrandSymmetric Q := by
  have hdist := injective_of_neg M hneg h1'.ne
  refine ⟨?_, fun Q _ hQ => (exists_eq_logCandidate M hM hcs hdist Q hQ).choose_spec.2.2⟩
  set Q : ℤ → Matrix (Fin 4) (Fin 4) ℝ := fun k => S * diagBlocks
    !![alpha₁ M, -alpha₁ M; -beta₁ M, beta₁ M]
    !![(delta M k).re, (epsilon M k).re; (phi M k).re, (gamma M k).re] * S⁻¹ with hQdef
  refine ⟨Q 0, Q (-1), ?_, (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mpr (hk 0 (by simp)),
    (isRateMatrix_S_mul_diagBlocks_iff _ _ _ _ _ _).mpr (hk (-1) (by simp)),
    (exp_eq_iff_neg M hM hcs hdist hneg _).mpr ⟨h1, 0, rfl⟩,
    (exp_eq_iff_neg M hM hcs hdist hneg _).mpr ⟨h1, -1, rfl⟩⟩
  intro hQ
  have hb := congrArg (fun X => S⁻¹ * X * S) hQ
  simp only [hQdef] at hb
  simp only [S_inv_conj_S_conj] at hb
  have h01 := congrFun (congrFun (diagBlocks_inj.mp hb).2 0) 1
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one] at h01
  rw [(re_formulas M hneg 0).2.2.1, (re_formulas M hneg (-1)).2.2.1] at h01
  have hα' : alpha' M ≠ 0 := by
    intro h0
    have : disc M = (alpha M - beta M) ^ 2 := by rw [disc, h0]; ring
    nlinarith [sq_nonneg (alpha M - beta M)]
  have hc : (halfRoot M)⁻¹ * alpha' M ≠ 0 := mul_ne_zero (inv_ne_zero (halfRoot_pos M hneg).ne') hα'
  have := mul_right_cancel₀ hc h01
  push_cast at this
  linarith [Real.pi_pos]

-- The strand-symmetric matrix whose first two rows are `(p₀, p₁, p₂, 1 - p₀ - p₁ - p₂)` and
-- `(p₃, p₄, p₅, 1 - p₃ - p₄ - p₅)`: its free entries `m₁₁, m₁₂, m₁₃, m₂₁, m₂₂, m₂₃` are `p`.
@[nolint docBlame]
def csMatrix (p : Fin 6 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![p 0, p 1, p 2, 1 - p 0 - p 1 - p 2;
    p 3, p 4, p 5, 1 - p 3 - p 4 - p 5;
    1 - p 3 - p 4 - p 5, p 5, p 4, p 3;
    1 - p 0 - p 1 - p 2, p 2, p 1, p 0]

theorem strandSymmetric_csMatrix (p : Fin 6 → ℝ) : StrandSymmetric (csMatrix p) := fun i j => by
  fin_cases i <;> fin_cases j <;> rfl

private theorem csMatrix_mem (p : Fin 6 → ℝ) (h : 0 < p 0 ∧ 0 < p 1 ∧ 0 < p 2 ∧ 0 < p 3 ∧
    0 < p 4 ∧ 0 < p 5 ∧ 0 < 1 - p 0 - p 1 - p 2 ∧ 0 < 1 - p 3 - p 4 - p 5) :
    csMatrix p ∈ rowStochastic ℝ (Fin 4) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine mem_rowStochastic_iff_sum.mpr ⟨fun i j => ?_, fun i => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [csMatrix] <;> linarith
  · fin_cases i <;> simp [csMatrix, Fin.sum_univ_four]

private theorem csMatrix_params (p : Fin 6 → ℝ) :
    lam (csMatrix p) = 1 - p 1 - p 2 ∧ mu (csMatrix p) = p 4 + p 5 ∧
      alpha (csMatrix p) = p 4 - p 5 ∧ alpha' (csMatrix p) = 2 * p 3 + p 4 + p 5 - 1 ∧
      beta (csMatrix p) = 2 * p 0 + p 1 + p 2 - 1 ∧ beta' (csMatrix p) = p 1 - p 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [lam, mu, alpha, alpha', beta, beta', csMatrix] <;> ring

-- `((α + β) / 2) + ω i` for `csMatrix p`; it is `λ₂` when `Δ < 0`.
private noncomputable def gp (p : Fin 6 → ℝ) : ℂ :=
  (((alpha (csMatrix p) + beta (csMatrix p)) / 2 : ℝ) : ℂ) + (halfRoot (csMatrix p) : ℂ) * I

-- The rotation part `(arg λ₂ + 2 π k) / ω` for `csMatrix p`.
private noncomputable def rot (k : ℤ) (p : Fin 6 → ℝ) : ℝ :=
  ((gp p).arg + 2 * Real.pi * k) * (halfRoot (csMatrix p))⁻¹

private theorem re_formulas_csMatrix (p : Fin 6 → ℝ) (h : disc (csMatrix p) < 0) (k : ℤ) :
    (delta (csMatrix p) k).re = Real.log ‖gp p‖ +
        rot k p * ((alpha (csMatrix p) - beta (csMatrix p)) / 2) ∧
      (gamma (csMatrix p) k).re = Real.log ‖gp p‖ +
        rot k p * ((beta (csMatrix p) - alpha (csMatrix p)) / 2) ∧
      (epsilon (csMatrix p) k).re = rot k p * alpha' (csMatrix p) ∧
      (phi (csMatrix p) k).re = rot k p * beta' (csMatrix p) := by
  have hg : eig₂ (csMatrix p) = gp p := eig₂_of_neg _ h
  obtain ⟨h1, h2, h3, h4⟩ := re_formulas (csMatrix p) h k
  rw [hg] at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, rot]; ring
  · rw [h2, rot]; ring
  · rw [h3, rot]; ring
  · rw [h4, rot]; ring

-- Non-identifiable rates on an open set of parameters.
theorem exists_nonidentifiable :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ 0 < MeasureTheory.volume U ∧ ∀ p ∈ U,
      csMatrix p ∈ rowStochastic ℝ (Fin 4) ∧
      (∃ Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ, Q₁ ≠ Q₂ ∧ IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
        NormedSpace.exp Q₁ = csMatrix p ∧ NormedSpace.exp Q₂ = csMatrix p) ∧
      ∀ Q, IsRateMatrix Q → NormedSpace.exp Q = csMatrix p → StrandSymmetric Q := by
  -- The base point: `λ = μ = (1 + e⁻¹⁰) / 2`, `α = β = 0`, `α' = -β' = e⁻⁶`.
  set e := Real.exp (-10) with he
  set s := Real.exp (-6) with hs
  have he0 : 0 < e := Real.exp_pos _
  have hs0 : 0 < s := Real.exp_pos _
  have he1 : e < 1 / 4 := by
    rw [he, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp (10 : ℝ)]
  have hs1 : s < 1 / 4 := by
    rw [hs, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    nlinarith [Real.add_one_le_exp (6 : ℝ)]
  set p₀ : Fin 6 → ℝ := ![(1 + e) / 4, (1 - e - 2 * s) / 4, (1 - e + 2 * s) / 4,
    (1 - e + 2 * s) / 4, (1 + e) / 4, (1 + e) / 4] with hp₀
  obtain ⟨hl, hm, ha, ha', hb, hb'⟩ := csMatrix_params p₀
  simp only [hp₀] at hl hm ha ha' hb hb'
  simp only [cons_val_zero, cons_val_one, cons_val_two, cons_val_three,
    cons_val_four] at hl hm ha ha' hb hb'
  replace hl : lam (csMatrix p₀) = (1 + e) / 2 := by rw [hl]; simp; ring
  replace hm : mu (csMatrix p₀) = (1 + e) / 2 := by rw [hm]; simp; ring
  replace ha : alpha (csMatrix p₀) = 0 := by rw [ha]; simp
  replace ha' : alpha' (csMatrix p₀) = s := by rw [ha']; simp; ring
  replace hb : beta (csMatrix p₀) = 0 := by rw [hb]; simp; ring
  replace hb' : beta' (csMatrix p₀) = -s := by rw [hb']; simp; ring
  have hdisc0 : disc (csMatrix p₀) = -4 * s ^ 2 := by rw [disc, ha, hb, ha', hb']; ring
  have heig0 : eig₁ (csMatrix p₀) = e := by rw [eig₁, hl, hm]; ring
  have homg0 : halfRoot (csMatrix p₀) = s := by
    rw [halfRoot, hdisc0, show -(-4 * s ^ 2) = (2 * s) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    ring
  have hgp0 : gp p₀ = s * I := by rw [gp, ha, hb, homg0]; simp
  have hnorm0 : ‖gp p₀‖ = s := by
    rw [hgp0, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0,
      mul_one]
  have hrot0 : ∀ k : ℤ, rot k p₀ * s = Real.pi / 2 + 2 * Real.pi * k := by
    intro k
    rw [rot, hgp0, Complex.arg_real_mul _ hs0, Complex.arg_I, homg0, mul_assoc,
      inv_mul_cancel₀ hs0.ne', mul_one]
  have hloge : Real.log e = -10 := by rw [he, Real.log_exp]
  have ha10 : alpha₁ (csMatrix p₀) = -5 := by
    have : (1 : ℝ) - e ≠ 0 := by linarith
    rw [alpha₁, logX, heig0, hl, hm, hloge,
      show (2 : ℝ) - (1 + e) / 2 - (1 + e) / 2 = 1 - e by ring]
    field_simp
    ring
  have hb10 : beta₁ (csMatrix p₀) = -5 := by
    have : (1 : ℝ) - e ≠ 0 := by linarith
    rw [beta₁, logX, heig0, hl, hm, hloge,
      show (2 : ℝ) - (1 + e) / 2 - (1 + e) / 2 = 1 - e by ring]
    field_simp
    ring
  -- Continuity.
  have hcl : Continuous fun p => lam (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).1]; fun_prop
  have hcm : Continuous fun p => mu (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).2.1]; fun_prop
  have hca : Continuous fun p => alpha (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).2.2.1]; fun_prop
  have hca' : Continuous fun p => alpha' (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).2.2.2.1]; fun_prop
  have hcb : Continuous fun p => beta (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).2.2.2.2.1]; fun_prop
  have hcb' : Continuous fun p => beta' (csMatrix p) := by
    rw [funext fun p => (csMatrix_params p).2.2.2.2.2]; fun_prop
  have hcdisc : Continuous fun p => disc (csMatrix p) := by
    simp only [disc]; fun_prop
  have hceig : Continuous fun p => eig₁ (csMatrix p) := by
    simp only [eig₁]; fun_prop
  have hcomg : Continuous fun p => halfRoot (csMatrix p) := by
    simp only [halfRoot]; exact (Real.continuous_sqrt.comp hcdisc.neg).div_const 2
  have hcgp : Continuous gp :=
    (Complex.continuous_ofReal.comp ((hca.add hcb).div_const 2)).add
      ((Complex.continuous_ofReal.comp hcomg).mul continuous_const)
  have hLog : ContinuousAt (fun p => Real.log ‖gp p‖) p₀ :=
    hcgp.norm.continuousAt.log (by rw [hnorm0]; exact hs0.ne')
  have hArg : ContinuousAt (fun p => (gp p).arg) p₀ :=
    (Complex.continuousAt_arg (by rw [hgp0, Complex.mem_slitPlane_iff]; right; simp [hs0.ne']))
      |>.comp hcgp.continuousAt
  have hRot : ∀ k : ℤ, ContinuousAt (rot k) p₀ := fun k =>
    (hArg.add continuousAt_const).mul
      (hcomg.continuousAt.inv₀ (by rw [homg0]; exact hs0.ne'))
  have hX : ContinuousAt (fun p => logX (csMatrix p)) p₀ :=
    hceig.continuousAt.log (by rw [heig0]; exact he0.ne')
  have hden : (2 : ℝ) - lam (csMatrix p₀) - mu (csMatrix p₀) ≠ 0 := by rw [hl, hm]; linarith
  have hA1 : ContinuousAt (fun p => alpha₁ (csMatrix p)) p₀ :=
    ((continuous_const.sub hcl).continuousAt.div
      ((continuous_const.sub hcl).sub hcm).continuousAt hden).mul hX
  have hB1 : ContinuousAt (fun p => beta₁ (csMatrix p)) p₀ :=
    ((continuous_const.sub hcm).continuousAt.div
      ((continuous_const.sub hcl).sub hcm).continuousAt hden).mul hX
  -- The strict inequalities near `p₀`.
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  have hlog6 : Real.log ‖gp p₀‖ = -6 := by rw [hnorm0, hs, Real.log_exp]
  have hK : ∀ k ∈ ({0, -1} : Set ℤ), ∀ᶠ p in nhds p₀,
      (rot k p * beta' (csMatrix p) < -alpha₁ (csMatrix p) ∧
        -(rot k p * beta' (csMatrix p)) < -alpha₁ (csMatrix p)) ∧
      (rot k p * alpha' (csMatrix p) < -beta₁ (csMatrix p) ∧
        -(rot k p * alpha' (csMatrix p)) < -beta₁ (csMatrix p)) ∧
      Real.log ‖gp p‖ + rot k p * ((beta (csMatrix p) - alpha (csMatrix p)) / 2) <
        alpha₁ (csMatrix p) ∧
      Real.log ‖gp p‖ + rot k p * ((alpha (csMatrix p) - beta (csMatrix p)) / 2) <
        beta₁ (csMatrix p) := by
    intro k hk
    have ht : -5 < Real.pi / 2 + 2 * Real.pi * k ∧ Real.pi / 2 + 2 * Real.pi * k < 5 := by
      rcases hk with rfl | rfl <;> constructor <;> push_cast <;> linarith
    have hrb : rot k p₀ * beta' (csMatrix p₀) = -(Real.pi / 2 + 2 * Real.pi * k) := by
      rw [hb', mul_neg, hrot0]
    have hra : rot k p₀ * alpha' (csMatrix p₀) = Real.pi / 2 + 2 * Real.pi * k := by
      rw [ha', hrot0]
    have c1 := ((hRot k).mul hcb'.continuousAt).eventually_lt hA1.neg
      (by simp only [Pi.mul_apply, Pi.neg_apply]; rw [hrb, ha10]; linarith)
    have c2 := ((hRot k).mul hcb'.continuousAt).neg.eventually_lt hA1.neg
      (by simp only [Pi.mul_apply, Pi.neg_apply]; rw [hrb, ha10]; linarith)
    have c3 := ((hRot k).mul hca'.continuousAt).eventually_lt hB1.neg
      (by simp only [Pi.mul_apply, Pi.neg_apply]; rw [hra, hb10]; linarith)
    have c4 := ((hRot k).mul hca'.continuousAt).neg.eventually_lt hB1.neg
      (by simp only [Pi.mul_apply, Pi.neg_apply]; rw [hra, hb10]; linarith)
    have c5 := (hLog.add ((hRot k).mul ((hcb.sub hca).div_const 2).continuousAt)).eventually_lt
      hA1 (by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; rw [hlog6, ha, hb, ha10]; norm_num)
    have c6 := (hLog.add ((hRot k).mul ((hca.sub hcb).div_const 2).continuousAt)).eventually_lt
      hB1 (by
        simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]; rw [hlog6, ha, hb, hb10]; norm_num)
    filter_upwards [c1, c2, c3, c4, c5, c6] with p h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  have ev_pos : ∀ i : Fin 6, ∀ᶠ p in nhds p₀, 0 < p i := fun i =>
    continuousAt_const.eventually_lt (continuous_apply i).continuousAt
      (by fin_cases i <;> simp [hp₀] <;> linarith)
  have ev_r1 : ∀ᶠ p in nhds p₀, 0 < 1 - p 0 - p 1 - p 2 :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp [hp₀]; linarith)
  have ev_r2 : ∀ᶠ p in nhds p₀, 0 < 1 - p 3 - p 4 - p 5 :=
    continuousAt_const.eventually_lt (by fun_prop) (by simp [hp₀]; linarith)
  have ev_disc : ∀ᶠ p in nhds p₀, disc (csMatrix p) < 0 :=
    hcdisc.continuousAt.eventually_lt continuousAt_const (by rw [hdisc0]; nlinarith)
  have ev_e1 : ∀ᶠ p in nhds p₀, 0 < eig₁ (csMatrix p) :=
    continuousAt_const.eventually_lt hceig.continuousAt (by rw [heig0]; exact he0)
  have ev_e2 : ∀ᶠ p in nhds p₀, eig₁ (csMatrix p) < 1 :=
    hceig.continuousAt.eventually_lt continuousAt_const (by rw [heig0]; linarith)
  have hev : ∀ᶠ p in nhds p₀, csMatrix p ∈ rowStochastic ℝ (Fin 4) ∧
      (∃ Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ, Q₁ ≠ Q₂ ∧ IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
        NormedSpace.exp Q₁ = csMatrix p ∧ NormedSpace.exp Q₂ = csMatrix p) ∧
      ∀ Q, IsRateMatrix Q → NormedSpace.exp Q = csMatrix p → StrandSymmetric Q := by
    filter_upwards [ev_pos 0, ev_pos 1, ev_pos 2, ev_pos 3, ev_pos 4, ev_pos 5, ev_r1, ev_r2,
      ev_disc, ev_e1, ev_e2, hK 0 (by simp), hK (-1) (by simp)] with
      p h0 h1 h2 h3 h4 h5 h6 h7 hd he1' he2' hk0 hk1
    have hM := csMatrix_mem p ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨hM, two_generators (csMatrix p) hM (strandSymmetric_csMatrix p) hd he1' he2' ?_⟩
    intro k hk
    have hkk : (rot k p * beta' (csMatrix p) < -alpha₁ (csMatrix p) ∧
        -(rot k p * beta' (csMatrix p)) < -alpha₁ (csMatrix p)) ∧
      (rot k p * alpha' (csMatrix p) < -beta₁ (csMatrix p) ∧
        -(rot k p * alpha' (csMatrix p)) < -beta₁ (csMatrix p)) ∧
      Real.log ‖gp p‖ + rot k p * ((beta (csMatrix p) - alpha (csMatrix p)) / 2) <
        alpha₁ (csMatrix p) ∧
      Real.log ‖gp p‖ + rot k p * ((alpha (csMatrix p) - beta (csMatrix p)) / 2) <
        beta₁ (csMatrix p) := by
      rcases hk with rfl | rfl
      · exact hk0
      · exact hk1
    obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, c5, c6⟩ := hkk
    obtain ⟨r1, r2, r3, r4⟩ := re_formulas_csMatrix p hd k
    rw [r1, r2, r3, r4]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩, c5.le,
      c6.le⟩
  obtain ⟨U, hUsub, hUopen, hp₀U⟩ := mem_nhds_iff.mp hev
  exact ⟨U, hUopen, hUopen.measure_pos _ ⟨p₀, hp₀U⟩, fun p hp => hUsub hp⟩

open Polynomial in
/-- **Real logarithms and embeddability of strand-symmetric Markov matrices.** Index the
nucleotides $A, C, G, T$ by $1, 2, 3, 4$. A real $4 \times 4$ matrix $M = (m_{ij})$ is a Markov
matrix if its entries are nonnegative and its rows sum to $1$, and it is strand-symmetric
(centrosymmetric) if $m_{ij} = m_{5-i,5-j}$ for all $i, j$; a rate matrix is a real
$4 \times 4$ matrix with nonnegative off-diagonal entries and rows summing to $0$, and $e^Q$ is the
matrix exponential. For a real $4 \times 4$ matrix $M$ put $\lambda = m_{11} + m_{14}$,
$\mu = m_{22} + m_{23}$, $\alpha = m_{22} - m_{23}$, $\alpha' = m_{21} - m_{24}$,
$\beta = m_{11} - m_{14}$, $\beta' = m_{12} - m_{13}$,
$\Delta = (\alpha - \beta)^2 + 4 \alpha' \beta'$, $\lambda_1 = \lambda + \mu - 1$ and
$\lambda_{2,3} = ((\alpha + \beta) \pm \sqrt\Delta)/2$, where $\sqrt\Delta$ is the principal
complex square root (equal to $i \sqrt{-\Delta}$ when $\Delta < 0$).
Let $S$ be the matrix with rows $(1, 0, 0, 1)$, $(0, 1, 1, 0)$, $(0, 1, -1, 0)$, $(1, 0, 0, -1)$,
and let $\operatorname{diag}(A, B)$ be the $4 \times 4$ block-diagonal matrix with $2 \times 2$
diagonal blocks $A$ and $B$.

1. For every strand-symmetric Markov matrix $M$,
   $S^{-1} M S = \operatorname{diag}(M_1, M_2)$ with $M_1$ the matrix with rows
   $(\lambda, 1 - \lambda)$, $(1 - \mu, \mu)$ and $M_2$ the matrix with rows $(\alpha, \alpha')$,
   $(\beta', \beta)$; and the characteristic polynomial of $M$, as a complex matrix, is
   $(X - 1)(X - \lambda_1)(X - \lambda_2)(X - \lambda_3)$.
2. Let $M$ be a strand-symmetric Markov matrix whose eigenvalues
   $1, \lambda_1, \lambda_2, \lambda_3$ are pairwise distinct. For an integer $k$ put
   $x = \log \lambda_1$ (the real logarithm, with $\log t = \log |t|$ for $t \ne 0$ and
   $\log 0 = 0$), $y_k = \log \lambda_2 + 2 k \pi i$ and
   $z_k = \log \lambda_3 - 2 k \pi i$ (principal complex logarithms),
   $\alpha_1 = \frac{1 - \lambda}{2 - \lambda - \mu} x$,
   $\beta_1 = \frac{1 - \mu}{2 - \lambda - \mu} x$,
   $\delta(k) = \frac12 \bigl((y_k + z_k) + (\alpha - \beta) \frac{y_k - z_k}{\sqrt\Delta}\bigr)$,
   $\gamma(k) = \frac12 \bigl((y_k + z_k) - (\alpha - \beta) \frac{y_k - z_k}{\sqrt\Delta}\bigr)$,
   $\varepsilon(k) = \alpha' \frac{y_k - z_k}{\sqrt\Delta}$ and
   $\phi(k) = \beta' \frac{y_k - z_k}{\sqrt\Delta}$, and let $L_k$ be the complex matrix
   $S \operatorname{diag}(A, B_k) S^{-1}$ with $A$ the matrix with rows $(\alpha_1, -\alpha_1)$,
   $(-\beta_1, \beta_1)$ and $B_k$ the matrix with rows $(\delta(k), \varepsilon(k))$,
   $(\phi(k), \gamma(k))$. Then: every real matrix $Q$ with $e^Q = M$ is strand-symmetric and,
   as a complex matrix, equals $L_k$ for some integer $k$, with $k = 0$ when $\Delta > 0$; the
   numbers $\delta(k)$, $\varepsilon(k)$, $\phi(k)$ and $\gamma(k)$ are real when $\Delta < 0$, and
   also when
   $\Delta > 0$, $k = 0$ and $\sqrt\Delta < \alpha + \beta$; $M = e^Q$ for some rate matrix $Q$ if
   and only if $\lambda_1 > 0$, $\sqrt\Delta < \alpha + \beta$ when $\Delta > 0$, and some integer
   $k$, with $k = 0$ when $\Delta > 0$, satisfies $|\operatorname{Re} \phi(k)| \le -\alpha_1$,
   $|\operatorname{Re} \varepsilon(k)| \le -\beta_1$, $\operatorname{Re} \gamma(k) \le \alpha_1$ and
   $\operatorname{Re} \delta(k) \le \beta_1$; and $M = e^Q$ for some rate matrix $Q$ if and only if
   $M = e^Q$ for some strand-symmetric rate matrix $Q$.
3. For $p \in \mathbb{R}^6$ let $M_p$ be the strand-symmetric matrix with rows
   $(p_1, p_2, p_3, 1 - p_1 - p_2 - p_3)$ and $(p_4, p_5, p_6, 1 - p_4 - p_5 - p_6)$ as its first
   two rows. There is an open set $U \subseteq \mathbb{R}^6$ of positive Lebesgue measure such that
   for every $p \in U$ the matrix $M_p$ is a strand-symmetric Markov matrix,
   $M_p = e^{Q_1} = e^{Q_2}$ for two different rate matrices $Q_1 \ne Q_2$, and every rate matrix
   $Q$ with $e^Q = M_p$ is strand-symmetric.

Source: [M. Ardiyansyah, D. Kosta and J. Roca-Lacostena, *Embeddability of centrosymmetric
matrices capturing the double-helix structure in natural and synthetic DNA* (§3: (3.1)–(3.3),
(3.8), (3.10), Lemma 3.5(1), the paragraph before Theorem 3.6, Theorems 3.6 and 3.7 with the proof
of Theorem 3.7, Proposition 3.9)][ardiyansyah2022centrosymmetric], which states Theorems 3.6 and
3.7 for diagonalizable matrices with distinct eigenvalues and Theorem 3.6 with positive and
distinct eigenvalues; states in Lemma 3.5(1) the condition $\alpha + \beta > \sqrt\Delta$ for the
listed logarithms of $M_2$ to be real when $\Delta > 0$; lists $(\alpha + \beta)^2 > \Delta$ among
the conditions of Theorem 3.7; and states Proposition 3.9 as the existence of a subset of positive
measure of embeddable $4 \times 4$ centrosymmetric Markov matrices with non-identifiable rates, all
of whose Markov generators are centrosymmetric. The following are derived here: item 2 without the
positivity of the eigenvalues assumed in Theorem 3.6, the criterion with
$\sqrt\Delta < \alpha + \beta$ in place of $(\alpha + \beta)^2 > \Delta$, the statement of the
eigenvalues as a characteristic polynomial, and the coordinates and the open set of item 3. -/
theorem embeddability_criterion :
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, M ∈ rowStochastic ℝ (Fin 4) → StrandSymmetric M →
      S⁻¹ * M * S = diagBlocks (upperBlock M) (lowerBlock M) ∧
        (M.map (algebraMap ℝ ℂ)).charpoly =
          (X - C 1) * (X - C (eig₁ M : ℂ)) * (X - C (eig₂ M)) * (X - C (eig₃ M))) ∧
    (∀ M : Matrix (Fin 4) (Fin 4) ℝ, M ∈ rowStochastic ℝ (Fin 4) → StrandSymmetric M →
      Function.Injective ![(1 : ℂ), (eig₁ M : ℂ), eig₂ M, eig₃ M] →
      (∀ Q : Matrix (Fin 4) (Fin 4) ℝ, NormedSpace.exp Q = M →
          ∃ k : ℤ, (0 < disc M → k = 0) ∧ Q.map (algebraMap ℝ ℂ) = logCandidate M k ∧
            StrandSymmetric Q) ∧
        (∀ k : ℤ, disc M < 0 ∨ (0 < disc M ∧ k = 0 ∧ Real.sqrt (disc M) < alpha M + beta M) →
          (delta M k).im = 0 ∧ (epsilon M k).im = 0 ∧ (phi M k).im = 0 ∧
            (gamma M k).im = 0) ∧
        ((∃ Q, IsRateMatrix Q ∧ NormedSpace.exp Q = M) ↔
          0 < eig₁ M ∧ (0 < disc M → Real.sqrt (disc M) < alpha M + beta M) ∧
            ∃ k : ℤ, (0 < disc M → k = 0) ∧ |(phi M k).re| ≤ -alpha₁ M ∧
              |(epsilon M k).re| ≤ -beta₁ M ∧ (gamma M k).re ≤ alpha₁ M ∧
                (delta M k).re ≤ beta₁ M) ∧
        ((∃ Q, IsRateMatrix Q ∧ NormedSpace.exp Q = M) ↔
          ∃ Q, IsRateMatrix Q ∧ StrandSymmetric Q ∧ NormedSpace.exp Q = M)) ∧
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ 0 < MeasureTheory.volume U ∧ ∀ p ∈ U,
      csMatrix p ∈ rowStochastic ℝ (Fin 4) ∧ StrandSymmetric (csMatrix p) ∧
      (∃ Q₁ Q₂ : Matrix (Fin 4) (Fin 4) ℝ, Q₁ ≠ Q₂ ∧ IsRateMatrix Q₁ ∧ IsRateMatrix Q₂ ∧
        NormedSpace.exp Q₁ = csMatrix p ∧ NormedSpace.exp Q₂ = csMatrix p) ∧
      ∀ Q, IsRateMatrix Q → NormedSpace.exp Q = csMatrix p → StrandSymmetric Q := by
  refine ⟨fun M hM hcs => ⟨S_inv_mul_mul_S M hM hcs, charpoly_map_eq M hM hcs⟩,
    fun M hM hcs hdist => ⟨exists_eq_logCandidate M hM hcs hdist, fun k hk => im_eq_zero M k hk,
      embeddable_iff M hM hcs hdist, embeddable_iff_strandSymmetric M hM hcs hdist⟩, ?_⟩
  obtain ⟨U, hUo, hU, hUp⟩ := exists_nonidentifiable
  exact ⟨U, hUo, hU, fun p hp => ⟨(hUp p hp).1, strandSymmetric_csMatrix p, (hUp p hp).2⟩⟩

end Domains.Biology.Phylogenetics.CentrosymmetricEmbeddability
