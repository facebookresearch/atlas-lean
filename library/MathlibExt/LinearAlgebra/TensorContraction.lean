/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt

/-!
# Tensor contractions, whitening and Kronecker products over a finite set

Real third-order tensors are functions `α → β → γ → ℝ` on finite index types; matrices act on
them by multilinear transforms, and sums of rank-one tensors are given by the columns of three
matrices. Kronecker products of a family of matrices indexed by a finite set `H` have rows and
columns indexed by tuples on `H`.

* `tensorApply_tripleProduct`: transforming `∑ₕ Xₕ ⊗ Yₕ ⊗ Zₕ` by matrices `(A, B, C)` gives
  `∑ₕ (Aᵀ X)ₕ ⊗ (Bᵀ Y)ₕ ⊗ (Cᵀ Z)ₕ`.
* `whitened_recovery`: for a square matrix `Θ`, weights `πᵢ > 0` and a square matrix `W` with
  `Wᵀ (Θ diag(π) Θᵀ) W = 1`, whitening the tensor `∑ᵢ πᵢ θᵢ ⊗ θᵢ ⊗ θᵢ` by `W` gives orthonormal
  columns `vᵢ = √πᵢ Wᵀ θᵢ` with cubic values `1 / √πᵢ`, and `θᵢ = (1 / √πᵢ) (Wᵀ)⁻¹ vᵢ`.
* `finsetKron_mul_finsetKron`: `(⊗ᵥ Xᵥ)(⊗ᵥ Yᵥ) = ⊗ᵥ (Xᵥ Yᵥ)` for families indexed by a finite
  set; `finsetKron_mul_finsetKron_of_mul_eq`: if `Pᵥ Oᵥ = Oᵥ` for every index `v`, then
  `(⊗ᵥ Pᵥ)(⊗ᵥ Oᵥ) = ⊗ᵥ Oᵥ`.

These are the linear-algebra steps of C. Zhang, J. Song, K. C. Chen and K. Chaudhuri,
*Spectral Learning of Large Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744
(2015), Section 2 (tensor notation), Appendix A (Algorithm 2), Appendix C.3 (Lemma 4) and
Appendix E.4 (Algorithm 3 and Lemma 11).
-/

@[expose] public section

open Matrix Finset

namespace MathlibExt.LinearAlgebra.TensorContraction

/-! ### Third-order tensors -/

section Tensor

variable {α β γ ι₁ ι₂ ι₃ κ : Type*} [Fintype α] [Fintype β] [Fintype γ] [Fintype κ]

/-- **Multilinear transform of a third-order tensor.** For `P : α → β → γ → ℝ` and matrices
`A`, `B`, `C` whose rows are indexed by `α`, `β`, `γ`, the entry `(i, j, k)` is
`∑ a, ∑ b, ∑ c, P a b c * A a i * B b j * C c k`, the tensor written `P(A, B, C)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2,
paragraph "Tensors". -/
def tensorApply (P : α → β → γ → ℝ) (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ)
    (C : Matrix γ ι₃ ℝ) : ι₁ → ι₂ → ι₃ → ℝ :=
  fun i j k => ∑ a, ∑ b, ∑ c, P a b c * A a i * B b j * C c k

/-- **Sum of rank-one third-order tensors.** For matrices `X`, `Y`, `Z` with columns indexed by
`κ`, the entry `(a, b, c)` is `∑ h, X a h * Y b h * Z c h`, the sum over `h` of the tensor
products of the `h`-th columns.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 2,
paragraph "Tensors". -/
def tripleProduct (X : Matrix α κ ℝ) (Y : Matrix β κ ℝ) (Z : Matrix γ κ ℝ) :
    α → β → γ → ℝ :=
  fun a b c => ∑ h, X a h * Y b h * Z c h

/-- **Cubic form of a third-order tensor.** For `G : α → α → α → ℝ` and `v : α → ℝ`, this is
`∑ i, ∑ j, ∑ k, G i j k * v i * v j * v k`, the value written `G(v, v, v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3. -/
def tensorEval (G : α → α → α → ℝ) (v : α → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, G i j k * v i * v j * v k

/-- **Product of three finite sums.** For real functions `p`, `q`, `r` on finite types,
`(∑ a, p a) (∑ b, q b) (∑ c, r c) = ∑ a, ∑ b, ∑ c, p a * q b * r c`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.1, proof of
Lemma 1. -/
theorem sum_mul_sum_mul_sum (p : α → ℝ) (q : β → ℝ) (r : γ → ℝ) :
    (∑ a, p a) * (∑ b, q b) * (∑ c, r c) = ∑ a, ∑ b, ∑ c, p a * q b * r c := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]

private theorem sum_comm_four (f : α → β → γ → κ → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := by
  calc ∑ a, ∑ b, ∑ c, ∑ h, f a b c h = ∑ a, ∑ b, ∑ h, ∑ c, f a b c h :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ a, ∑ h, ∑ b, ∑ c, f a b c h := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ h, ∑ a, ∑ b, ∑ c, f a b c h := Finset.sum_comm

/-- **Multilinear transform of a sum of rank-one tensors.** For matrices `X`, `Y`, `Z` with
columns indexed by `κ` and matrices `A`, `B`, `C` with rows indexed like theirs, transforming
`∑ₕ Xₕ ⊗ Yₕ ⊗ Zₕ` by `(A, B, C)` gives `∑ₕ (Aᵀ X)ₕ ⊗ (Bᵀ Y)ₕ ⊗ (Cᵀ Z)ₕ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix C.2, proof of
Lemma 3. -/
theorem tensorApply_tripleProduct (X : Matrix α κ ℝ) (Y : Matrix β κ ℝ) (Z : Matrix γ κ ℝ)
    (A : Matrix α ι₁ ℝ) (B : Matrix β ι₂ ℝ) (C : Matrix γ ι₃ ℝ) :
    tensorApply (tripleProduct X Y Z) A B C = tripleProduct (Aᵀ * X) (Bᵀ * Y) (Cᵀ * Z) := by
  funext i j k
  simp only [tensorApply, tripleProduct, Matrix.mul_apply, Matrix.transpose_apply]
  simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

/-- **Cubic form of a sum of rank-one tensors.** For matrices `X`, `Y`, `Z` with columns
indexed by `κ` and a vector `v`, the tensor `G = ∑ₕ Xₕ ⊗ Yₕ ⊗ Zₕ` has
`G(v, v, v) = ∑ₕ (Xₕ ⬝ᵥ v) (Yₕ ⬝ᵥ v) (Zₕ ⬝ᵥ v)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4, proof of
Lemma 11, step 5. -/
theorem tensorEval_tripleProduct (X Y Z : Matrix α κ ℝ) (v : α → ℝ) :
    tensorEval (tripleProduct X Y Z) v = ∑ h, (Xᵀ *ᵥ v) h * (Yᵀ *ᵥ v) h * (Zᵀ *ᵥ v) h := by
  simp only [tensorEval, tripleProduct, mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [sum_mul_sum_mul_sum, Finset.sum_mul]
  rw [sum_comm_four]
  refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  ring

end Tensor

/-! ### Whitening -/

section Whitening

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- **Whitened recovery of the components.** Let `Θ` be a square matrix with columns `θᵢ`, let
`πᵢ > 0` be weights, put `M₂ = Θ diag(π) Θᵀ` and `M₃ = ∑ᵢ πᵢ θᵢ ⊗ θᵢ ⊗ θᵢ`, and let `W` be a
square matrix with `Wᵀ M₂ W = 1`. Put `vᵢ = √πᵢ Wᵀ θᵢ` (the columns of `Wᵀ Θ diag(√π)`) and
`G = M₃(W, W, W)`. Then the `vᵢ` are orthonormal, `G(vᵢ, vᵢ, vᵢ) = 1 / √πᵢ`, and
`θᵢ = G(vᵢ, vᵢ, vᵢ) (Wᵀ)⁻¹ vᵢ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.4,
Algorithm 3 and the proof of Lemma 11, steps 1 and 5. -/
theorem whitened_recovery (Θ : Matrix μ μ ℝ) (π : μ → ℝ) (hπ : ∀ i, 0 < π i)
    (W : Matrix μ μ ℝ) (hW : Wᵀ * (Θ * diagonal π * Θᵀ) * W = 1) (j : μ) :
    (Wᵀ * Θ * diagonal (fun i => √(π i)))ᵀ * (Wᵀ * Θ * diagonal (fun i => √(π i))) = 1 ∧
    tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
        (fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) = (√(π j))⁻¹ ∧
    tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
        (fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) •
      ((Wᵀ)⁻¹ *ᵥ fun a => (Wᵀ * Θ * diagonal (fun i => √(π i))) a j) = fun a => Θ a j := by
  set D2 : Matrix μ μ ℝ := diagonal fun i => √(π i)
  set Dinv : Matrix μ μ ℝ := diagonal fun i => (√(π i))⁻¹
  set N := Wᵀ * Θ * D2
  have hsqrt : ∀ i, √(π i) ≠ 0 := fun i => (Real.sqrt_pos.mpr (hπ i)).ne'
  have hsq : D2 * D2ᵀ = diagonal π := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact Real.mul_self_sqrt (hπ i).le
  have hNN : N * Nᵀ = 1 := by
    rw [← hW]
    simp only [N, transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D2 D2ᵀ, hsq]
  have hNtN : Nᵀ * N = 1 := mul_eq_one_comm.mp hNN
  have hL : Wᵀ * Θ = N * Dinv := by
    simp only [N, D2, Dinv, Matrix.mul_assoc, diagonal_mul_diagonal]
    rw [show (fun i => √(π i) * (√(π i))⁻¹) = fun _ => (1 : ℝ) from
      funext fun i => mul_inv_cancel₀ (hsqrt i), diagonal_one, Matrix.mul_one]
  have hLN : (Wᵀ * Θ)ᵀ * N = Dinv := by
    rw [hL, transpose_mul, Matrix.mul_assoc, hNtN, Matrix.mul_one, diagonal_transpose]
  have hcol : ∀ A : Matrix μ μ ℝ, (A *ᵥ fun a => N a j) = fun h => (A * N) h j := by
    intro A
    funext h
    simp only [mulVec, dotProduct, Matrix.mul_apply]
  have hG : tensorEval (tensorApply (tripleProduct (Θ * diagonal π) Θ Θ) W W W)
      (fun a => N a j) = (√(π j))⁻¹ := by
    rw [tensorApply_tripleProduct, tensorEval_tripleProduct]
    simp only [hcol]
    have e1 : (Wᵀ * (Θ * diagonal π))ᵀ * N = diagonal π * Dinv := by
      rw [show Wᵀ * (Θ * diagonal π) = Wᵀ * Θ * diagonal π from (Matrix.mul_assoc _ _ _).symm,
        transpose_mul, diagonal_transpose, Matrix.mul_assoc, hLN]
    rw [e1, hLN]
    simp only [Dinv, diagonal_mul_diagonal, diagonal_apply]
    rw [Finset.sum_eq_single j (fun h _ hh => by simp [hh]) (by simp)]
    simp only [↓reduceIte]
    set s := √(π j) with hs
    have h2 : s * s = π j := Real.mul_self_sqrt (hπ j).le
    rw [← h2]
    field_simp [hsqrt j]
  refine ⟨hNtN, hG, ?_⟩
  rw [hG, hcol]
  have hWdet : IsUnit Wᵀ.det := by
    have hl : (Wᵀ * (Θ * diagonal π * Θᵀ)) * W = 1 := hW
    have := isUnit_det_of_left_inverse hl
    rwa [det_transpose]
  have hinv : (Wᵀ)⁻¹ * N = Θ * D2 := by
    simp only [N, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hWdet, Matrix.one_mul]
  rw [hinv]
  funext a
  simp only [Pi.smul_apply, smul_eq_mul, D2, mul_diagonal]
  field_simp [hsqrt j]

end Whitening

/-! ### Kronecker products over a finite set -/

section FinsetKron

variable {V : Type*}

/-- **Kronecker product over a finite set of indices.** For `H : Finset V` and matrices
`X v : Matrix α β ℝ`, the entry `(a, h)` for `a : H → α`, `h : H → β` is
`∏ v : H, X v (a v) (h v)`, the Kronecker product `⊗_{v ∈ H} X v` with rows and columns indexed
by tuples.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3.1,
Algorithm 1, line 6, and Appendix C.3, Lemma 4. -/
def finsetKron (H : Finset V) {α β : Type*} (X : V → Matrix α β ℝ) :
    Matrix (H → α) (H → β) ℝ :=
  of fun a h => ∏ v : H, X v (a v) (h v)

variable {α β γ : Type*}

/-- **Mixed-product rule for Kronecker products over a finite set.** For `H : Finset V`, a
finite type `β` and matrices `X v : Matrix α β ℝ`, `Y v : Matrix β γ ℝ`,
`(⊗ᵥ Xᵥ)(⊗ᵥ Yᵥ) = ⊗ᵥ (Xᵥ Yᵥ)`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.2, proof of
Lemma 7. -/
theorem finsetKron_mul_finsetKron [DecidableEq V] [Fintype β] (H : Finset V)
    (X : V → Matrix α β ℝ) (Y : V → Matrix β γ ℝ) :
    finsetKron H X * finsetKron H Y = finsetKron H fun v => X v * Y v := by
  ext a c
  simp only [finsetKron, Matrix.mul_apply, of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (v : H) (j : β) => X v (a v) j * Y v j (c v)).symm

/-- **Kronecker product of identity matrices.** For `H : Finset V` and a type `β` with
decidable equality, the Kronecker product over `H` of identity matrices on `β` is the identity.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.2, proof of
Lemma 7. -/
theorem finsetKron_one [DecidableEq β] (H : Finset V) :
    finsetKron H (fun _ => (1 : Matrix β β ℝ)) = 1 := by
  ext a h
  rw [Matrix.one_apply]
  simp only [finsetKron, of_apply]
  by_cases hah : a = h
  · subst hah
    simp only [Matrix.one_apply_eq, Finset.prod_const_one, ↓reduceIte]
  · obtain ⟨v, hv⟩ := Function.ne_iff.mp hah
    simp only [hah, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (Matrix.one_apply_ne hv)

/-- **Transpose of a Kronecker product over a finite set.** For `H : Finset V` and matrices
`X v : Matrix α β ℝ`, `(⊗ᵥ Xᵥ)ᵀ = ⊗ᵥ Xᵥᵀ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, proof of
Lemma 8. -/
theorem finsetKron_transpose (H : Finset V) (X : V → Matrix α β ℝ) :
    (finsetKron H X)ᵀ = finsetKron H fun v => (X v)ᵀ := by
  ext a h
  rfl

/-- **Invertible Kronecker products.** For `H : Finset V` and square matrices `X v` over a
finite type `β` with decidable equality, if every `det (X v)` is a unit, then
`det (⊗ᵥ Xᵥ)` is a unit.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix E.3, proof of
Lemma 8. -/
theorem isUnit_det_finsetKron [DecidableEq V] [Fintype β] [DecidableEq β] (H : Finset V)
    (X : V → Matrix β β ℝ) (hX : ∀ v, IsUnit (X v).det) : IsUnit (finsetKron H X).det :=
  isUnit_det_of_right_inverse (B := finsetKron H fun v => (X v)⁻¹) (by
    rw [finsetKron_mul_finsetKron]
    simp_rw [mul_nonsing_inv _ (hX _)]
    exact finsetKron_one H)

/-- **Factorwise fixed matrices fix the Kronecker product.** For `H : Finset V`, a finite type
`β`, square matrices `P v` over `β` and matrices `O v : Matrix β γ ℝ` with `P v * O v = O v`
for every `v`, `(⊗ᵥ Pᵥ)(⊗ᵥ Oᵥ) = ⊗ᵥ Oᵥ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Section 3,
paragraph "Product Projections", and Appendix C.3, Lemma 4. -/
theorem finsetKron_mul_finsetKron_of_mul_eq [DecidableEq V] [Fintype β] (H : Finset V)
    (P : V → Matrix β β ℝ) (O : V → Matrix β γ ℝ) (hP : ∀ v, P v * O v = O v) :
    finsetKron H P * finsetKron H O = finsetKron H O := by
  rw [finsetKron_mul_finsetKron]
  simp_rw [hP]

end FinsetKron

/-! ### Singular values and the left pseudoinverse -/

section Singular

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq μ]

/-- **Lower bound on a singular value.** `IsSingularLowerBound A k s`: there is a matrix `E`
with `k` orthonormal columns (`Eᵀ E = 1`) such that
`s * √(x ⬝ᵥ x) ≤ √((A *ᵥ (E *ᵥ x)) ⬝ᵥ (A *ᵥ (E *ᵥ x)))` for every `x : Fin k → ℝ`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix D,
Theorem 2 (the quantities `σ₁`, `σ₂`, `σ₃`). -/
def IsSingularLowerBound (A : Matrix ι κ ℝ) (k : ℕ) (s : ℝ) : Prop :=
  ∃ E : Matrix κ (Fin k) ℝ, Eᵀ * E = 1 ∧
    ∀ x : Fin k → ℝ, s * √(x ⬝ᵥ x) ≤ √((A *ᵥ (E *ᵥ x)) ⬝ᵥ (A *ᵥ (E *ᵥ x)))

/-- **Left pseudoinverse for full column rank.** `(Aᵀ A)⁻¹ Aᵀ`, the left inverse formula for a
matrix `A` of full column rank. When `Aᵀ A` is singular, Mathlib's inverse is `0` and the value
is `0`.

Source: C. Zhang, J. Song, K. C. Chen and K. Chaudhuri, *Spectral Learning of Large
Structured HMMs for Comparative Epigenomics*, arXiv:1506.01744 (2015), Appendix A,
Algorithm 2. -/
noncomputable def leftPinv (A : Matrix ι μ ℝ) : Matrix μ ι ℝ :=
  (Aᵀ * A)⁻¹ * Aᵀ

end Singular

end MathlibExt.LinearAlgebra.TensorContraction
