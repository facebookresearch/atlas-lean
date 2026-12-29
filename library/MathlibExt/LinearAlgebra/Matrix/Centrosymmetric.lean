/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.LinearCombination
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Fourier blocks of centrosymmetric matrices

In even order, pair each index in the first half with the reversed index in the second half.
The columns `(I,J)` and `(I,-J)` span the two parity spaces. The negative coordinates here
are in paired order: reverse their rows and columns to obtain the lower block in the convention
of Ardiyansyah, Kosta and Roca-Lacostena. A single polynomial represents a primary matrix
function on a fixed finite spectrum (Hermite interpolation); independent logarithms of the
two blocks need not use the same polynomial.
-/

@[expose] public section

namespace Matrix.Centrosymmetric

open Matrix Polynomial NormedSpace
open scoped Matrix

variable {n : ℕ} {K : Type*}

/-- Reflection in an even alphabet with two successive halves of length `n` exchanges the
halves and reverses the index within each half.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.2. -/
def reflect : Fin n ⊕ Fin n → Fin n ⊕ Fin n
  | .inl i => .inr i.rev
  | .inr i => .inl i.rev

/-- For two blocks `U,V` over a field (with totalized division), with indices `Fin n`, the
reconstructed matrix has upper blocks `(U+V)/2` and `(U-V)J/2`; reflection supplies the
lower blocks. The negative Fourier basis is in paired order.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemmas 5.6–5.7. -/
def ofBlocks [Field K] (U V : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks (of fun i j => (U i j + V i j) / 2)
    (of fun i j => (U i j.rev - V i j.rev) / 2)
    (of fun i j => (U i.rev j - V i.rev j) / 2)
    (of fun i j => (U i.rev j.rev + V i.rev j.rev) / 2)

/-- Over a characteristic-zero field, a matrix on two halves of length `n` is invariant under
simultaneous reflection of row and column exactly when it is reconstructed from two blocks.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemmas 5.6–5.7;
the characteristic-zero field generalization is derived here. -/
theorem exists_blocks_iff [Field K] [CharZero K]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) :
    (∃ U V, ofBlocks U V = M) ↔ ∀ i j, M (reflect i) (reflect j) = M i j := by
  constructor
  · rintro ⟨U, V, rfl⟩ (i | i) (j | j) <;> simp [ofBlocks, reflect]
  · intro h
    let A := M.toBlocks₁₁
    let B : Matrix (Fin n) (Fin n) K := of fun i j => M (.inl i) (.inr j.rev)
    refine ⟨A + B, A - B, ?_⟩
    ext (i | i) (j | j)
    · simp [ofBlocks, A, B, toBlocks₁₁]
    · simp [ofBlocks, A, B, toBlocks₁₁]
    · simpa [ofBlocks, A, B, toBlocks₁₁, reflect] using h (.inr i) (.inl j)
    · simpa [ofBlocks, A, B, toBlocks₁₁, reflect] using h (.inr i) (.inr j)

private theorem blocks_inj [Field K] [CharZero K] {A B C D : Matrix (Fin n) (Fin n) K}
    (h : ofBlocks A B = ofBlocks C D) : A = C ∧ B = D := by
  constructor <;> ext i j
  all_goals
    have h₁ := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
      X (.inl i) (.inl j)) h
    have h₂ := congrArg (fun X : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K =>
      X (.inl i) (.inr j.rev)) h
    have ha : A i j + B i j = C i j + D i j := by simpa [ofBlocks] using h₁
    have hb : A i j - B i j = C i j - D i j := by simpa [ofBlocks] using h₂
  · linear_combination (ha + hb) / 2
  · linear_combination (ha - hb) / 2

private abbrev J (K : Type*) [Zero K] [One K] (n : ℕ) :=
  (@Fin.revPerm n).permMatrix K

private theorem J_left [Semiring K] (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (J K n * A) i j = A i.rev j := by
  simp [J, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul, submatrix_apply]

private theorem J_right [Semiring K] (A : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (A * J K n) i j = A i j.rev := by
  simp [J, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv, submatrix_apply]

private theorem J_sq [Semiring K] : J K n * J K n = 1 := by
  have h : (Fin.revPerm * Fin.revPerm : Equiv.Perm (Fin n)) = 1 := by ext; simp
  rw [J, ← permMatrix_mul, h, permMatrix_one]

private theorem J_transpose [Semiring K] : (J K n)ᵀ = J K n := by
  simp [J, Equiv.Perm.inv_def]

private def basisMatrix (K : Type*) [Field K] (n : ℕ) :=
  fromBlocks (1 : Matrix (Fin n) (Fin n) K) 1 (J K n) (-J K n)

private theorem basis_square [Field K] :
    (basisMatrix K n)ᵀ * basisMatrix K n = (2 : K) • 1 ∧
      basisMatrix K n * (basisMatrix K n)ᵀ = (2 : K) • 1 := by
  constructor <;>
    simp only [basisMatrix, fromBlocks_transpose, transpose_one, transpose_neg, J_transpose,
      fromBlocks_multiply, one_mul, mul_one, neg_mul, mul_neg, neg_neg, J_sq,
      add_neg_cancel] <;>
    rw [← fromBlocks_one (l := Fin n) (m := Fin n), fromBlocks_smul] <;> simp [two_smul]

private noncomputable def basisUnit (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    (Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K)ˣ where
  val := basisMatrix K n
  inv := (2 : K)⁻¹ • (basisMatrix K n)ᵀ
  val_inv := by rw [Matrix.mul_smul, basis_square.2, smul_smul]; simp
  inv_val := by rw [Matrix.smul_mul, basis_square.1, smul_smul]; simp

private theorem basis_conj [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) :
    (basisUnit K n).val * fromBlocks U 0 0 V * (basisUnit K n).inv = ofBlocks U V := by
  change basisMatrix K n * _ * ((2 : K)⁻¹ • (basisMatrix K n)ᵀ) = _
  rw [Matrix.mul_smul]
  simp only [basisMatrix, fromBlocks_transpose, transpose_one, transpose_neg, J_transpose,
    fromBlocks_multiply, mul_zero, one_mul, mul_one, zero_add, add_zero,
    neg_mul, mul_neg, neg_neg, fromBlocks_smul]
  ext (i | i) (j | j) <;> simp [ofBlocks, J_left, J_right, div_eq_mul_inv] <;> ring

/-- For even order `2n`, the real orthogonal Fourier matrix has block rows `(I,I)` and
`(J,-J)`, divided by `√2`, where `J` reverses the `n` indices.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4
(normalized, with the negative basis in paired order). -/
noncomputable def fourier (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (Real.sqrt 2)⁻¹ • fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 1
    (Fin.revPerm.permMatrix ℝ) (-Fin.revPerm.permMatrix ℝ)

private theorem fourier_eq : fourier n = (Real.sqrt 2)⁻¹ • basisMatrix ℝ n := rfl

private theorem norm_factor : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
  rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]

/-- For any half-size `n`, the real Fourier matrix is orthogonal on both sides.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4. -/
theorem fourier_orthogonal (n : ℕ) :
    (fourier n)ᵀ * fourier n = 1 ∧ fourier n * (fourier n)ᵀ = 1 := by
  constructor <;> simp only [fourier_eq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, basis_square.1, basis_square.2] <;> rw [← mul_assoc, norm_factor] <;> norm_num

/-- For a real matrix invariant under simultaneous reflection in even order `2n`, orthogonal
Fourier conjugation has blocks `A + JB` and `A - JB`, where `A` and `B` are its upper-left
and lower-left blocks and `J` reverses the `n` indices.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6. -/
theorem fourier_diagonalizes (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (h : ∀ i j, M (reflect i) (reflect j) = M i j) :
    (fourier n)ᵀ * M * fourier n =
      fromBlocks (M.toBlocks₁₁ + Fin.revPerm.permMatrix ℝ * M.toBlocks₂₁) 0 0
        (M.toBlocks₁₁ - Fin.revPerm.permMatrix ℝ * M.toBlocks₂₁) := by
  obtain ⟨U, V, rfl⟩ := (exists_blocks_iff M).mpr h
  have hb : U = (ofBlocks U V).toBlocks₁₁ + J ℝ n * (ofBlocks U V).toBlocks₂₁ ∧
      V = (ofBlocks U V).toBlocks₁₁ - J ℝ n * (ofBlocks U V).toBlocks₂₁ := by
    constructor <;> ext i j <;> simp [J_left, toBlocks₁₁, toBlocks₂₁, ofBlocks] <;> ring
  rw [← hb.1, ← hb.2]
  let D := fromBlocks U 0 0 V
  have hrep : fourier n * D * (fourier n)ᵀ = ofBlocks U V := by
    rw [← basis_conj]
    change _ = basisMatrix ℝ n * D * ((2 : ℝ)⁻¹ • (basisMatrix ℝ n)ᵀ)
    simp only [fourier_eq, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, norm_factor]
  rw [← hrep]
  change (fourier n)ᵀ * (fourier n * D * (fourier n)ᵀ) * fourier n = D
  calc
    _ = ((fourier n)ᵀ * fourier n) * D * ((fourier n)ᵀ * fourier n) := by
      simp only [Matrix.mul_assoc]
    _ = D := by simp [(fourier_orthogonal n).1]

private def diagonalHom (K : Type*) [Field K] (ι κ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] :
    (Matrix ι ι K × Matrix κ κ K) →ₐ[K]
      Matrix (ι ⊕ κ) (ι ⊕ κ) K where
  toFun x := fromBlocks x.1 0 0 x.2
  map_zero' := fromBlocks_zero
  map_one' := fromBlocks_one
  map_mul' x y := by simp [fromBlocks_multiply]
  map_add' x y := by simp [fromBlocks_add]
  commutes' c := by
    change fromBlocks (algebraMap K _ c) 0 0 (algebraMap K _ c) = algebraMap K _ c
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one (l := ι) (m := κ), fromBlocks_smul]; simp

private def innerHom {R : Type*} [Field K] [Ring R] [Algebra K R] (u : Rˣ) : R →ₐ[K] R where
  toFun a := ↑u * a * ↑u⁻¹
  map_zero' := by simp
  map_one' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  map_mul' a b := by simp [mul_assoc]
  commutes' c := by rw [← Algebra.commutes]; simp [mul_assoc]

private noncomputable def blockHom (K : Type*) [Field K] [CharZero K] (n : ℕ) :=
  (innerHom (K := K) (basisUnit K n)).comp (diagonalHom K (Fin n) (Fin n))

private theorem blockHom_apply [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) :
    blockHom K n (U, V) = ofBlocks U V := basis_conj U V

open scoped Matrix.Norms.Operator in
private theorem exp_ofBlocks_aux [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    exp (ofBlocks U V) = ofBlocks (exp U) (exp V) := by
  let f := blockHom K n
  let g := AlgHom.fst K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  let k := AlgHom.snd K (Matrix (Fin n) (Fin n) K) (Matrix (Fin n) (Fin n) K)
  have hf := NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hg := NormedSpace.map_exp g g.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hk := NormedSpace.map_exp k k.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hp : exp (U, V) = (exp U, exp V) := Prod.ext hg hk
  exact (congrArg exp (blockHom_apply U V)).symm.trans
    (hf.symm.trans ((congrArg f hp).trans (blockHom_apply _ _)))

/-- For real or complex Fourier blocks `U,V` of size `n`, matrix exponentiation acts
separately on the two blocks, in particular preserving centrosymmetry.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem exp_ofBlocks [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    exp (ofBlocks U V) = ofBlocks (exp U) (exp V) := by
  open scoped Matrix.Norms.Operator in
  exact exp_ofBlocks_aux U V

/-- For real or complex blocks `U,V` on `Fin n`, the reconstructed matrix has a logarithm
invariant under simultaneous row and column reflection if and only if both blocks have
logarithms over the same scalar field. No branch compatibility is needed for this claim.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem exists_log_iff [RCLike K] (U V : Matrix (Fin n) (Fin n) K) :
    (∃ L, (∀ i j, L (reflect i) (reflect j) = L i j) ∧ exp L = ofBlocks U V) ↔
      (∃ X, exp X = U) ∧ (∃ Y, exp Y = V) := by
  constructor
  · rintro ⟨L, hc, he⟩
    obtain ⟨X, Y, rfl⟩ := (exists_blocks_iff L).mpr hc
    rw [exp_ofBlocks] at he
    exact ⟨⟨X, (blocks_inj he).1⟩, ⟨Y, (blocks_inj he).2⟩⟩
  · rintro ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩
    exact ⟨ofBlocks X Y, (exists_blocks_iff _).mp ⟨X, Y, rfl⟩, exp_ofBlocks X Y⟩

/-- A single polynomial `p` over a characteristic-zero field acts separately on the two
size-`n` Fourier blocks. In the primary matrix-function calculus `p` is the common Hermite
interpolating polynomial, so repeated eigenvalues do not acquire independent branches.
Sources: Higham, *Functions of Matrices* (2008), Definition 1.4; applied here to the
block decomposition of Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5. -/
theorem aeval_ofBlocks [Field K] [CharZero K] (U V : Matrix (Fin n) (Fin n) K) (p : K[X]) :
    aeval (ofBlocks U V) p = ofBlocks (aeval U p) (aeval V p) := by
  rw [← blockHom_apply, aeval_algHom_apply]
  refine Eq.trans ?_ (blockHom_apply _ _)
  apply congrArg (blockHom K n)
  exact Prod.ext (aeval_algHom_apply (AlgHom.fst K _ _) (U, V) p).symm
    (aeval_algHom_apply (AlgHom.snd K _ _) (U, V) p).symm

/-- For an order-`n` matrix over a semiring, conjugation by the anti-diagonal exchange matrix
fixes the matrix exactly when simultaneous reversal fixes every entry.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.2;
the semiring generalization is derived here. -/
theorem exchange_conj_iff [Semiring K] (M : Matrix (Fin n) (Fin n) K) :
    Fin.revPerm.permMatrix K * M * Fin.revPerm.permMatrix K = M ↔
      ∀ i j : Fin n, M i.rev j.rev = M i j := by
  change J K n * M * J K n = M ↔ _
  rw [← Matrix.ext_iff]
  simp only [J_right, J_left]

open scoped Matrix.Norms.Operator in
/-- In every order `n`, if simultaneous index reversal fixes a real or complex matrix `M`,
then it also fixes its matrix exponential.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5.2; derived here
by applying the exponential to the reversal automorphism. -/
theorem exp_reversal [RCLike K] (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j : Fin n, M i.rev j.rev = M i j) (i j : Fin n) : (exp M) i.rev j.rev = exp M i j := by
  let e := reindexAlgEquiv K K (@Fin.revPerm n)
  have he : e M = M := Matrix.ext h
  have hx := NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional M
  exact congrFun (congrFun (hx.trans (congrArg exp he)) i) j

/-- For any order `n` and any polynomial `p` over a field, if simultaneous reversal fixes
`M`, it fixes `p(M)`; in particular this applies to the common interpolating polynomial
representing a primary function at `M`.
Sources: Higham, *Functions of Matrices* (2008), Definition 1.4; applied here to the
reversal symmetry in Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5.2. -/
theorem aeval_reversal [Field K] (M : Matrix (Fin n) (Fin n) K) (p : K[X])
    (h : ∀ i j : Fin n, M i.rev j.rev = M i j) (i j : Fin n) :
    aeval M p i.rev j.rev = aeval M p i j := by
  let e := reindexAlgEquiv K K (@Fin.revPerm n)
  have he : e M = M := Matrix.ext h
  have hx := (aeval_algHom_apply e M p).symm.trans (congrArg (fun x => aeval x p) he)
  exact congrFun (congrFun hx i) j

/-- Over the real or complex numbers, a matrix reconstructed from size-`n` blocks `X,Y` is
a primary logarithm of the matrix reconstructed from `U,V` exactly when `exp X = U`,
`exp Y = V`, and a single polynomial represents `X` on `U` and `Y` on `V`.
Sources: derived here from Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2,
Theorems 5.8 and 5.11, using Higham, *Functions of Matrices* (2008), Definition 1.4. -/
theorem primary_log_iff [RCLike K] (U V X Y : Matrix (Fin n) (Fin n) K) :
    (exp (ofBlocks X Y) = ofBlocks U V ∧
      ∃ p : K[X], aeval (ofBlocks U V) p = ofBlocks X Y) ↔
      exp X = U ∧ exp Y = V ∧ ∃ p : K[X], aeval U p = X ∧ aeval V p = Y := by
  simp only [exp_ofBlocks, aeval_ofBlocks]
  constructor
  · rintro ⟨he, p, hp⟩
    exact ⟨(blocks_inj he).1, (blocks_inj he).2, p, blocks_inj hp⟩
  · rintro ⟨he, hf, p, hp, hq⟩
    exact ⟨congrArg₂ ofBlocks he hf, p, congrArg₂ ofBlocks hp hq⟩

/-- Over the complex numbers, `πi [[1,-1],[-1,1]]` is a centrosymmetric logarithm of the
identity of size two but is not a polynomial in that identity, hence is not primary. Its
Fourier eigenvalues `0` and `2πi` use different logarithm branches at the same eigenvalue `1`.
Sources: counterexample derived here to the unrestricted primary-function assertion in
Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.11. -/
theorem identity_nonprimary_log :
    let L : Matrix (Fin 2) (Fin 2) ℂ := (Real.pi * Complex.I : ℂ) • !![1, -1; -1, 1]
    (∀ i j : Fin 2, L i.rev j.rev = L i j) ∧ exp L = 1 ∧
      ¬ ∃ p : ℂ[X], aeval (1 : Matrix (Fin 2) (Fin 2) ℂ) p = L := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := (Real.pi * Complex.I : ℂ) • !![1, -1; -1, 1]
  change (∀ i j, L i.rev j.rev = L i j) ∧ _ ∧ _
  let u : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
    ⟨!![1, 1; 1, -1], !![1/2, 1/2; 1/2, -1/2],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [mul_apply, Fin.sum_univ_two]⟩
  let d : Fin 2 → ℂ := ![0, 2 * Real.pi * Complex.I]
  have hL : L = u.val * diagonal d * u.inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, u, d, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal] <;> ring
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  constructor
  · change exp L = 1
    rw [hL, u.inv_eq_val_inv, exp_units_conj u (diagonal d), exp_diagonal]
    have he : diagonal (exp d) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hd : exp d = (1 : Fin 2 → ℂ) := by
        funext i
        have hx := NormedSpace.map_exp (Pi.evalRingHom (fun _ : Fin 2 => ℂ) i)
          (continuous_apply i) d
        change (exp d) i = exp (d i) at hx
        rw [hx, ← Complex.exp_eq_exp_ℂ]
        fin_cases i <;> simp [d, Complex.exp_two_pi_mul_I]
      rw [hd]; exact diagonal_one
    rw [he, mul_one]
    exact u.val_inv
  · rintro ⟨p, hp⟩
    have hscalar : aeval (1 : Matrix (Fin 2) (Fin 2) ℂ) p = algebraMap ℂ _ (p.eval 1) := by
      simpa using aeval_algebraMap_apply_eq_algebraMap_eval
        (A := Matrix (Fin 2) (Fin 2) ℂ) (1 : ℂ) p
    have h := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) (hscalar.symm.trans hp)
    simp [Algebra.algebraMap_eq_smul_one] at h

/-- For a nonempty finite order, let `L` be a complex logarithm of a reversal-invariant
matrix `A`, given by one polynomial in `A`. For each integer `k`, adding `2πik I` to `L`
gives a primary reversal-invariant logarithm of `A`; distinct integers give distinct matrices.
Sources: compatible-branch family derived here from the construction of Ardiyansyah,
Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.11, and the scalar exponential period. -/
theorem primary_log_integer_shifts [NeZero n] (A L : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ i j : Fin n, A i.rev j.rev = A i j) (he : exp L = A)
    (hp : ∃ p : ℂ[X], aeval A p = L) :
    let F := fun k : ℤ => L + algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
      (k * (2 * Real.pi * Complex.I))
    Function.Injective F ∧ ∀ k, exp (F k) = A ∧ (∀ i j : Fin n, F k i.rev j.rev = F k i j) ∧
      ∃ p : ℂ[X], aeval A p = F k := by
  obtain ⟨p, hL⟩ := hp
  let t := fun k : ℤ => (k : ℂ) * (2 * Real.pi * Complex.I)
  let f := algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)
  change Function.Injective (fun k => L + f (t k)) ∧ _
  constructor
  · intro k j h
    have hs := f.injective (add_left_cancel h)
    have hk : (k : ℂ) = j := mul_right_cancel₀ (by simp [Real.pi_ne_zero]) hs
    exact_mod_cast hk
  · intro k
    have hpk : aeval A (p + C (t k)) = L + f (t k) := by rw [map_add, aeval_C, hL]
    refine ⟨?_, ?_, ⟨_, hpk⟩⟩
    · change exp (L + f (t k)) = A
      rw [Matrix.exp_add_of_commute _ _ (Algebra.commutes (t k) L).symm, he]
      open scoped Matrix.Norms.Operator in
      have hf : exp (f (t k)) = f (exp (t k)) := (algebraMap_exp_comm (t k)).symm
      rw [hf, ← Complex.exp_eq_exp_ℂ, Complex.exp_int_mul_two_pi_mul_I, map_one, mul_one]
    · intro i j
      change (L + f (t k)) i.rev j.rev = (L + f (t k)) i j
      rw [← hpk]
      exact aeval_reversal A _ hA i j

/-- The determinant of the exponential of any real matrix indexed by a finite decidable type
is strictly positive: the exponential is the square of the invertible half-time exponential.
Sources: derived here for the real-logarithm obstruction in Ardiyansyah, Kosta and
Roca-Lacostena, arXiv:2202.05889v2, §5.2. -/
theorem real_det_exp_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    0 < (exp A).det := by
  let H := (1 / 2 : ℝ) • A
  have hh : H + H = A := by dsimp [H]; rw [← add_smul]; norm_num
  have he : exp A = exp H * exp H := hh ▸ Matrix.exp_add_of_commute H H (.refl H)
  have hn := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp H)).ne_zero
  rw [he, det_mul]
  exact mul_self_pos.mpr hn

/-- The exchange matrix `[[0,1],[1,0]]` of order two has determinant `-1` and hence has
no real matrix logarithm, centrosymmetric or otherwise.
Sources: the order-two real obstruction is derived here from determinant positivity,
clarifying the scalar field in Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, §5.2. -/
theorem exchange_two_no_real_log :
    let E : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    E.det = -1 ∧ ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ, exp L = E := by
  dsimp only
  have hd : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ).det = -1 := by norm_num [det_fin_two]
  refine ⟨hd, ?_⟩
  rintro ⟨L, he⟩
  have h := real_det_exp_pos L
  rw [he, hd] at h
  norm_num at h

section Odd

local notation "OddIdx" => ((Fin n ⊕ Unit) ⊕ Fin n)
local notation "PosIdx" => (Fin n ⊕ Unit)
local notation "topIdx" => fun i : Fin n => (Sum.inl (Sum.inl i) : OddIdx)
local notation "midIdx" => (Sum.inl (Sum.inr ()) : OddIdx)
local notation "botIdx" => fun i : Fin n => (Sum.inr i : OddIdx)

/-- In order `2n+1`, reversal exchanges the two outer halves in reverse order and fixes the
single middle index. The positive-index type is `Fin n ⊕ Unit`.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4. -/
def oddReflect : OddIdx → OddIdx
  | .inl (.inl i) => .inr i.rev
  | .inl (.inr _) => .inl (.inr ())
  | .inr i => .inl (.inl i.rev)

/-- For scalars with zero, one and negation, and `n` pairs with a single middle index, the Fourier
matrix at scale `c` fixes the center. Its paired-coordinate blocks are `cI,cJ,cJ,-cI` in row order.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4
(`c=1` for the basis, `c=1/2` for the inverse); the scalar parametrization is derived here. -/
def oddParityMatrix [Zero K] [One K] [Neg K] (c : K) : Matrix OddIdx OddIdx K := of fun i j =>
  match i, j with
  | .inl (.inl a), .inl (.inl b) => if a = b then c else 0
  | .inl (.inl a), .inr b | .inr a, .inl (.inl b) => if a.rev = b then c else 0
  | .inr a, .inr b => if a = b then -c else 0
  | .inl (.inr _), .inl (.inr _) => 1
  | _, _ => 0

private theorem odd_left [Field K] (c : K) (M : Matrix OddIdx OddIdx K) (i j : OddIdx) :
    (oddParityMatrix (n := n) c * M) i j = match i with
      | .inl (.inl a) => c * (M (topIdx a) j + M (botIdx a.rev) j)
      | .inl (.inr _) => M midIdx j
      | .inr a => c * (M (topIdx a.rev) j - M (botIdx a) j) := by
  rw [Matrix.mul_apply]
  rcases i with (a | ⟨⟩) | a <;>
    simp [Fintype.sum_sum_type, oddParityMatrix, ite_mul, mul_add, sub_eq_add_neg]

private theorem odd_right [Field K] (M : Matrix OddIdx OddIdx K) (c : K) (i j : OddIdx) :
    (M * oddParityMatrix (n := n) c) i j = match j with
      | .inl (.inl a) => (M i (topIdx a) + M i (botIdx a.rev)) * c
      | .inl (.inr _) => M i midIdx
      | .inr a => (M i (topIdx a.rev) - M i (botIdx a)) * c := by
  rw [Matrix.mul_apply]
  rcases j with (a | ⟨⟩) | a <;>
    simp [Fintype.sum_sum_type, oddParityMatrix, mul_ite, Fin.rev_eq_iff,
      add_mul, sub_eq_add_neg]

private theorem odd_inverse [Field K] (a b : K) (h : 2 * a * b = 1) :
    oddParityMatrix (n := n) a * oddParityMatrix b = 1 := by
  ext i j
  rw [odd_left]
  rcases i with (i | ⟨⟩) | i <;> rcases j with (j | ⟨⟩) | j <;>
    simp only [oddParityMatrix, of_apply, Matrix.one_apply, Fin.rev_rev, Fin.rev_eq_iff,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
    split_ifs <;> first | rfl | contradiction | (solve | ring) | linear_combination h

private def oddUnit (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    (Matrix ((Fin m ⊕ Unit) ⊕ Fin m) ((Fin m ⊕ Unit) ⊕ Fin m) K)ˣ where
  val := oddParityMatrix 1
  inv := oddParityMatrix (1 / 2)
  val_inv := odd_inverse _ _ (by norm_num)
  inv_val := odd_inverse _ _ (by norm_num)

/-- In odd order over a characteristic-zero field, scaling the two paired halves by `1/2`
while leaving the middle state unscaled gives the two-sided inverse of the Fourier basis.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.4;
the characteristic-zero field generalization is derived here. -/
theorem odd_fourier_inverse [Field K] [CharZero K] :
    oddParityMatrix (n := n) (1 : K) * oddParityMatrix (1 / 2) = 1 ∧
      oddParityMatrix (n := n) (1 / 2 : K) * oddParityMatrix 1 = 1 :=
  ⟨(oddUnit K n).val_inv, (oddUnit K n).inv_val⟩

/-- For an odd-order matrix with addition, the positive block sums the two
columns of each reflected pair in each representative row and keeps the center column.
The block has `n+1` rows and columns, including the center.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6;
the entry formula with addition alone is derived here. -/
def oddPositive [Add K] (M : Matrix OddIdx OddIdx K) : Matrix PosIdx PosIdx K := of fun i j =>
  match j with
  | .inl a => M (.inl i) (topIdx a) + M (.inl i) (botIdx a.rev)
  | .inr _ => M (.inl i) midIdx

/-- For an odd-order matrix with subtraction, the negative block, of size `n`, subtracts the
right-column entry from its reflected left-column entry in the reflected upper row.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, proof of Lemma 5.6;
the subtraction-only entry formula is derived here. -/
def oddNegative [Sub K] (M : Matrix OddIdx OddIdx K) : Matrix (Fin n) (Fin n) K :=
  of fun i j => M (topIdx i.rev) (topIdx j.rev) - M (topIdx i.rev) (botIdx j)

/-- Over a characteristic-zero field, if simultaneous reversal fixes a matrix of order
`2n+1`, conjugation by the odd Fourier basis gives its positive block of size `n+1` and
negative block of size `n`, with both off-diagonal blocks zero.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6;
the characteristic-zero field generalization is derived here. -/
theorem odd_diagonalizes [Field K] [CharZero K] (M : Matrix OddIdx OddIdx K)
    (h : ∀ i j, M (oddReflect i) (oddReflect j) = M i j) :
    oddParityMatrix (1 / 2) * M * oddParityMatrix 1 = fromBlocks (oddPositive M) 0 0
      (oddNegative M) := by
  have bb (i j : Fin n) : M (botIdx i) (botIdx j) = M (topIdx i.rev) (topIdx j.rev) :=
    (h (botIdx i) (botIdx j)).symm
  have bt (i j : Fin n) : M (botIdx i) (topIdx j) = M (topIdx i.rev) (botIdx j.rev) :=
    (h (botIdx i) (topIdx j)).symm
  have bc (i : Fin n) : M (botIdx i) midIdx = M (topIdx i.rev) midIdx := (h (botIdx i) midIdx).symm
  have cb (i : Fin n) : M midIdx (botIdx i) = M midIdx (topIdx i.rev) := (h midIdx (botIdx i)).symm
  ext i j
  rcases i with (i | ⟨⟩) | i <;> rcases j with (j | ⟨⟩) | j <;>
    simp only [odd_right, odd_left] <;>
    simp [oddPositive, oddNegative, bb, bt, bc, cb] <;> ring

/-- For blocks `U` of size `n+1` and `V` of size `n` over a field, multiply `diag(U,V)` by the
parity matrices at scales `1` on the left and `1/2` on the right (totalized division). In
characteristic zero this reconstructs `S diag(U,V) S⁻¹` in the source's coordinate order.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.7;
the characteristic-zero field generalization is derived here. -/
def ofOddBlocks [Field K] (U : Matrix PosIdx PosIdx K) (V : Matrix (Fin n) (Fin n) K) :=
  oddParityMatrix 1 * fromBlocks U 0 0 V * oddParityMatrix (1 / 2)

private theorem odd_symmetric [Field K] (U : Matrix PosIdx PosIdx K) (V : Matrix (Fin n) (Fin n) K)
    (i j : OddIdx) : ofOddBlocks U V (oddReflect i) (oddReflect j) = ofOddBlocks U V i j := by
  rcases i with (i | ⟨⟩) | i <;> rcases j with (j | ⟨⟩) | j <;>
    simp only [ofOddBlocks, oddReflect, odd_right, odd_left] <;> simp <;> ring_nf <;> simp

private theorem odd_reconstruct [Field K] [CharZero K] (M : Matrix OddIdx OddIdx K)
    (h : ∀ i j, M (oddReflect i) (oddReflect j) = M i j) :
    ofOddBlocks (oddPositive M) (oddNegative M) = M := by
  rw [ofOddBlocks, ← odd_diagonalizes M h]
  let S := oddUnit K n
  change S.val * (S.inv * M * S.val) * S.inv = M
  calc
    _ = (S.val * S.inv) * M * (S.val * S.inv) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [S.val_inv, one_mul, mul_one]

private theorem odd_blocks_inj [Field K] [CharZero K] {A C : Matrix PosIdx PosIdx K}
    {B D : Matrix (Fin n) (Fin n) K} (h : ofOddBlocks A B = ofOddBlocks C D) : A = C ∧ B = D := by
  let S := oddUnit K n
  have cancel (X : Matrix OddIdx OddIdx K) : S.inv * (S.val * X * S.inv) * S.val = X := by
    calc
      _ = (S.inv * S.val) * X * (S.inv * S.val) := by simp only [Matrix.mul_assoc]
      _ = X := by rw [S.inv_val, one_mul, mul_one]
  have e := congrArg (fun X => S.inv * X * S.val) h
  change S.inv * (S.val * fromBlocks A 0 0 B * S.inv) * S.val =
    S.inv * (S.val * fromBlocks C 0 0 D * S.inv) * S.val at e
  rw [cancel, cancel, fromBlocks_inj] at e
  exact ⟨e.1, e.2.2.2⟩

open scoped Matrix.Norms.Operator in
/-- For real or complex Fourier blocks of sizes `n+1` and `n`, exponentiation commutes with
reconstruction in odd order, including the unscaled middle coordinate.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem exp_ofOddBlocks [RCLike K] (U : Matrix PosIdx PosIdx K) (V : Matrix (Fin n) (Fin n) K) :
    exp (ofOddBlocks U V) = ofOddBlocks (exp U) (exp V) := by
  let f := (innerHom (K := K) (oddUnit K n)).comp (diagonalHom K PosIdx (Fin n))
  let g := AlgHom.fst K (Matrix PosIdx PosIdx K) (Matrix (Fin n) (Fin n) K)
  let k := AlgHom.snd K (Matrix PosIdx PosIdx K) (Matrix (Fin n) (Fin n) K)
  have hf := NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hg := NormedSpace.map_exp g g.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hk := NormedSpace.map_exp k k.toLinearMap.continuous_of_finiteDimensional (U, V)
  have hp : exp (U, V) = (exp U, exp V) := Prod.ext hg hk
  exact hf.symm.trans (congrArg f hp)

/-- Over the real or complex field, an odd-order matrix fixed by simultaneous reversal has
a reversal-invariant logarithm if and only if its positive and negative Fourier blocks each
have a logarithm over the same field.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Theorem 5.8. -/
theorem odd_exists_log_iff [RCLike K] (M : Matrix OddIdx OddIdx K)
    (h : ∀ i j, M (oddReflect i) (oddReflect j) = M i j) :
    (∃ L, (∀ i j, L (oddReflect i) (oddReflect j) = L i j) ∧ exp L = M) ↔
      (∃ X, exp X = oddPositive M) ∧ (∃ Y, exp Y = oddNegative M) := by
  constructor
  · rintro ⟨L, hs, he⟩
    have e : ofOddBlocks (exp (oddPositive L)) (exp (oddNegative L)) =
        ofOddBlocks (oddPositive M) (oddNegative M) := by
      rw [← exp_ofOddBlocks, odd_reconstruct L hs, odd_reconstruct M h, he]
    exact ⟨⟨_, (odd_blocks_inj e).1⟩, ⟨_, (odd_blocks_inj e).2⟩⟩
  · rintro ⟨⟨X, hx⟩, ⟨Y, hy⟩⟩
    refine ⟨ofOddBlocks X Y, odd_symmetric X Y, ?_⟩
    rw [exp_ofOddBlocks, hx, hy, odd_reconstruct M h]

/-- For a real or complex odd-order matrix fixed by simultaneous reversal, taking the positive
Fourier block commutes with matrix exponentiation.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, proof of Theorem 5.8. -/
theorem oddPositive_exp [RCLike K] (M : Matrix OddIdx OddIdx K)
    (h : ∀ i j, M (oddReflect i) (oddReflect j) = M i j) :
    oddPositive (exp M) = exp (oddPositive M) := by
  have he : ofOddBlocks (exp (oddPositive M)) (exp (oddNegative M)) = exp M := by
    rw [← exp_ofOddBlocks, odd_reconstruct M h]
  have hs : ∀ i j, exp M (oddReflect i) (oddReflect j) = exp M i j := by
    rw [← he]; exact odd_symmetric _ _
  exact (odd_blocks_inj ((odd_reconstruct (exp M) hs).trans he.symm)).1

end Odd

end Matrix.Centrosymmetric

namespace Matrix

open Polynomial NormedSpace Filter Set
open scoped Topology

private def logarithmicUnits {B : Type*} [NormedRing B] [NormedAlgebra ℚ B] [CompleteSpace B]
    (hc : ∀ x y : B, Commute x y) : Subgroup Bˣ where
  carrier := {u | ∃ x : B, exp x = (u : B)}
  one_mem' := ⟨0, exp_zero⟩
  mul_mem' := by
    rintro u v ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, (NormedSpace.exp_add_of_commute (hc x y)).trans (congrArg₂ (· * ·) hx hy)⟩
  inv_mem' := by
    rintro u ⟨x, hx⟩
    refine ⟨-x, ?_⟩
    have h : (u : B) * exp (-x) = 1 := by
      rw [← hx, ← NormedSpace.exp_add_of_commute (hc x (-x)), add_neg_cancel, exp_zero]
    calc
      exp (-x) = (↑u⁻¹ : B) * (u * exp (-x)) := (u.inv_mul_cancel_left _).symm
      _ = (↑u⁻¹ : B) := by rw [h, mul_one]

private theorem logarithmicUnits_clopen {B : Type*} [NormedRing B] [NormedAlgebra ℚ B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (hc : ∀ x y : B, Commute x y) :
    IsClopen (logarithmicUnits hc : Set Bˣ) := by
  let H := logarithmicUnits hc
  have hd : HasStrictFDerivAt (exp : B → B) (1 : B →L[ℂ] B) 0 := hasStrictFDerivAt_exp_zero
  have hn : Set.range (exp : B → B) ∈ 𝓝 (1 : B) := by
    have h : Set.range (exp : B → B) ∈ Filter.map exp (𝓝 (0 : B)) := Filter.range_mem_map
    rwa [hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr fun x => ⟨x, rfl⟩), exp_zero] at h
  have ho : IsOpen (H : Set Bˣ) := H.isOpen_of_mem_nhds (g := 1) <|
    (Units.continuous_val.continuousAt : ContinuousAt (Units.val : Bˣ → B) 1).preimage_mem_nhds hn
  exact ⟨H.isClosed_of_isOpen ho, ho⟩

private theorem unit_in_generated_algebra {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Subalgebra ℂ (Matrix ι ι ℂ)) (hc : ∀ x y : S, Commute x y) (b : S)
    (hu : IsUnit (b : Matrix ι ι ℂ)) : IsUnit b := by
  have hi : Function.Injective (LinearMap.mulLeft ℂ b) := by
    intro x y h
    exact Subtype.ext (hu.mul_right_injective (congrArg S.val h))
  obtain ⟨c, h⟩ := LinearMap.surjective_of_injective hi 1
  change b * c = 1 at h
  exact ⟨⟨b, c, h, (hc c b).eq.trans h⟩, rfl⟩

private theorem log_along_pencil {B E : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedAlgebra ℚ B] [FiniteDimensional ℂ B] [NormedRing E] [NormedAlgebra ℂ E]
    [NormedAlgebra ℚ E] (φ : B →ₐ[ℂ] E) (a : B) (hc : ∀ x y : B, Commute x y)
    (D : Set ℂ) [PreconnectedSpace D] (hz : (0 : ℂ) ∈ D) (ho : (1 : ℂ) ∈ D)
    (hu : ∀ z : D, IsUnit (1 + (z : ℂ) • (a - 1))) : ∃ w : B, exp (φ w) = φ a := by
  let g : D → Bˣ := fun z => (hu z).unit
  let : CompleteSpace B := FiniteDimensional.completeSpace ℂ B
  let H := logarithmicUnits hc
  have hcl := logarithmicUnits_clopen hc
  have hF : Continuous (fun z : D => (1 : B) + (z : ℂ) • (a - 1)) := continuous_const.add
    (continuous_subtype_val.smul continuous_const)
  have hg : Continuous g := Units.isOpenEmbedding_val.toIsEmbedding.continuous_iff.mpr <| by
    change Continuous (fun z : D => ((hu z).unit : B))
    simpa only [IsUnit.unit_spec] using hF
  have hpre : IsClopen (g ⁻¹' (H : Set Bˣ)) := ⟨hcl.1.preimage hg, hcl.2.preimage hg⟩
  have hstart : g ⟨0, hz⟩ = 1 := by
    apply Units.ext
    exact (hu _).unit_spec.trans (by simp)
  have heq := hpre.eq_univ ⟨⟨0, hz⟩, show g ⟨0, hz⟩ ∈ H by rw [hstart]; exact H.one_mem⟩
  have hmem : (⟨1, ho⟩ : D) ∈ g ⁻¹' (H : Set Bˣ) := heq.symm ▸ Set.mem_univ _
  change ∃ w : B, exp w = (g ⟨1, ho⟩ : B) at hmem
  obtain ⟨w, hw⟩ := hmem
  have hw' : exp w = a := hw.trans ((hu _).unit_spec.trans (by simp))
  exact ⟨w, (NormedSpace.map_exp φ φ.toLinearMap.continuous_of_finiteDimensional w).symm.trans
    (congrArg φ hw')⟩

open scoped Matrix.Norms.Operator in
/-- Every invertible complex square matrix on a finite decidable index type has a primary
logarithm: there is a single complex polynomial `p` with `exp (p(A)) = A`. No spectral cut,
normality, distinct eigenvalues, or diagonalizability hypothesis is required.
Sources: Higham, *Functions of Matrices* (2008), Theorem 1.28. The proof here uses the inverse
function theorem in the algebra generated by `A` and a pencil with finitely many singular values. -/
theorem exists_primary_log_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : IsUnit A) : ∃ p : ℂ[X], exp (aeval A p) = A := by
  classical
  let S := Algebra.adjoin ℂ ({A} : Set (Matrix ι ι ℂ))
  let : NormedRing S := S.normedRing
  let : NormedAlgebra ℂ S := S.toNormedAlgebra
  let : NormedAlgebra ℚ S := NormedAlgebra.restrictScalars ℚ ℂ S
  let a : S := ⟨A, Algebra.subset_adjoin (Set.mem_singleton A)⟩
  let M : Matrix ι ι ℂ[X] := of fun i j => C ((1 : Matrix ι ι ℂ) i j) + X * C ((A - 1) i j)
  let q := M.det
  have evalq (z : ℂ) : q.eval z = (1 + z • (A - 1)).det := by
    change evalRingHom z M.det = _
    rw [RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change (C ((1 : Matrix ι ι ℂ) i j) + X * C ((A - 1) i j)).eval z = _
    simp
  have hq0 : q.eval 0 = 1 := by simp [evalq]
  have hq : q ≠ 0 := fun h => by simp [h] at hq0
  let D := {z : ℂ | q.IsRoot z}ᶜ
  have hz : (0 : ℂ) ∈ D := by change q.eval 0 ≠ 0; rw [hq0]; exact one_ne_zero
  have ho : (1 : ℂ) ∈ D := by
    change q.eval 1 ≠ 0
    simpa [evalq] using ((isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hdim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have : PreconnectedSpace D := Subtype.preconnectedSpace
    ((Polynomial.finite_setOfPred_isRoot hq).countable.isConnected_compl_of_one_lt_rank
      hdim).isPreconnected
  let F : ℂ → S := fun z => 1 + z • (a - 1)
  have hc (x y : S) : Commute x y := by
    apply Subtype.ext
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute y.property
      (Algebra.commute_of_mem_adjoin_self x.property).symm
  have hu (z : D) : IsUnit (F z) := by
    apply unit_in_generated_algebra S hc
    apply (isUnit_iff_isUnit_det _).mpr
    apply isUnit_iff_ne_zero.mpr
    change (1 + (z : ℂ) • (A - 1)).det ≠ 0
    rw [← evalq]
    exact z.property
  obtain ⟨w, hw⟩ := log_along_pencil S.val a hc D hz ho hu
  obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval ℂ A w
  refine ⟨p, ?_⟩
  rw [hp]
  exact hw

namespace Centrosymmetric

/-- For any nonempty order and invertible complex matrix `A` fixed by simultaneous index
reversal, there is an injectively integer-indexed family of reversal-invariant logarithms
of `A`, each represented by a single polynomial in `A`.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.9 and
Theorem 5.11, with common branches as in Higham, *Functions of Matrices* (2008), Theorem 1.28. -/
theorem exists_injective_primary_logs {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℂ)
    (hu : IsUnit A) (hs : ∀ i j : Fin n, A i.rev j.rev = A i j) :
    ∃ F : ℤ → Matrix (Fin n) (Fin n) ℂ, Function.Injective F ∧
      ∀ k, exp (F k) = A ∧ (∀ i j : Fin n, F k i.rev j.rev = F k i j) ∧
        ∃ p : ℂ[X], aeval A p = F k := by
  obtain ⟨p, hp⟩ := exists_primary_log_of_isUnit A hu
  exact ⟨_, primary_log_integer_shifts A (aeval A p) hs hp ⟨p, rfl⟩⟩

open scoped Matrix.Norms.Operator in
/-- If `A` is a complex centrosymmetric matrix of order `n` and `L` is its unique logarithm
with spectrum in a specified region `T`, then conjugation by the exchange matrix fixes `L`.
For the usual principal logarithm take `T = {z | -π < im(z) ∧ im(z) < π}`. Only spectral
uniqueness is assumed; invariance of the spectrum under reversal is proved by similarity.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Proposition 5.10;
the formulation for an arbitrary specified spectral region is derived here. -/
theorem isPrincipalLog_centrosymmetric {n : ℕ} (A L : Matrix (Fin n) (Fin n) ℂ) (T : Set ℂ)
    (hA : ∀ i j : Fin n, A i.rev j.rev = A i j) (he : exp L = A) (hs : spectrum ℂ L ⊆ T)
    (hu : ∀ X, exp X = A → spectrum ℂ X ⊆ T → X = L) :
    Fin.revPerm.permMatrix ℂ * L * Fin.revPerm.permMatrix ℂ = L := by
  let e := reindexAlgEquiv ℂ ℂ (@Fin.revPerm n)
  have hfixed : e A = A := Matrix.ext hA
  have hlog : exp (e L) = A :=
    (NormedSpace.map_exp e e.toLinearMap.continuous_of_finiteDimensional L).symm.trans
      ((congrArg e he).trans hfixed)
  have hspec : spectrum ℂ (e L) = spectrum ℂ L := AlgEquiv.spectrum_eq e L
  have hL := hu (e L) hlog (hspec ▸ hs)
  exact (exchange_conj_iff L).mpr (fun i j => congrFun (congrFun hL i) j)

end Centrosymmetric
end Matrix
