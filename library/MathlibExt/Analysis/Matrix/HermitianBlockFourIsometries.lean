/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PartialTrace
import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import Mathlib.Tactic.LinearCombination

/-!
# A four-isometry decomposition for positive matrices with three or four Hermitian block rows

Doubling the matrix allows four quaternion phases to act on the two copies. Hadamard signs
produce four tall matrices with equal weighted Gram matrices and a scalar resolution of the
identity. Padding by zero columns and taking a square polar decomposition completes the proof.
-/

@[expose] public section

open Finset MathlibExt.LinearAlgebra.Matrix.PartialTrace
open scoped ComplexOrder MatrixOrder Kronecker

namespace Matrix
namespace FourIsometries

private abbrev Sq (α : Type*) := Matrix α α ℂ
private abbrev Two := Sq (Fin 2)
private abbrev Ambient (β n : ℕ) := Fin 2 × (Fin β × Fin n)
private abbrev Source (n : ℕ) := Fin 2 × Fin n

private def unit : Fin 4 → Two := ![1, !![Complex.I, 0; 0, -Complex.I],
  !![0, Complex.I; Complex.I, 0], !![0, -1; 1, 0]]

private def sign : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]

private lemma unit_conj (s : Fin 4) : (unit s)ᴴ * unit s = 1 := by
  fin_cases s <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [unit, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Matrix.one_apply]

private lemma unit_outer (s : Fin 4) : unit s * (unit s)ᴴ = 1 :=
  mem_unitaryGroup_iff.mp (mem_unitaryGroup_iff'.mpr (unit_conj s))

private lemma unit_cross (s t : Fin 4) (h : s ≠ t) :
    (unit s)ᴴ * unit t + (unit t)ᴴ * unit s = 0 := by
  fin_cases s <;> fin_cases t <;> first | contradiction | (
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [unit, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff, Matrix.one_apply])

private lemma sign_star (j s : Fin 4) : star (sign j s) = sign j s := by
  fin_cases j <;> fin_cases s <;> norm_num [sign]

private lemma sign_sq (j s : Fin 4) : sign j s * sign j s = 1 := by
  fin_cases j <;> fin_cases s <;> norm_num [sign]

private lemma sign_orth (s t : Fin 4) : (∑ j, sign j s * sign j t) = if s = t then 4 else 0 := by
  fin_cases s <;> fin_cases t <;> norm_num [sign, Fin.sum_univ_four]

private def coeff (j s : Fin 4) : Two := sign j s • unit s

private lemma coeff_self (j s : Fin 4) : (coeff j s)ᴴ * coeff j s = 1 := by
  simp only [coeff, conjTranspose_smul, sign_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sign_sq, one_smul, unit_conj]

private lemma coeff_cross (j s t : Fin 4) (h : s ≠ t) :
    (coeff j s)ᴴ * coeff j t + (coeff j t)ᴴ * coeff j s = 0 := by
  simp only [coeff, conjTranspose_smul, sign_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm (sign j t) (sign j s), ← smul_add, unit_cross _ _ h, smul_zero]

private lemma coeff_orth (s t : Fin 4) :
    ∑ j, coeff j s * (coeff j t)ᴴ = if s = t then (4 : ℂ) • (1 : Two) else 0 := by
  simp only [coeff, conjTranspose_smul, sign_star, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← sum_smul, sign_orth]
  by_cases h : s = t
  · subst t; simp [unit_outer]
  · simp [h, Ne.symm h]

variable {β n : ℕ}

private abbrev slice (s : Fin β) : Matrix (Fin β × Fin n) (Fin n) ℂ :=
  (1 : Sq (Fin β × Fin n)).submatrix (Equiv.refl _) (Prod.mk s)

private lemma slice_block (H : Sq (Fin β × Fin n)) (s t : Fin β) :
    (slice s)ᴴ * H * slice t = H.submatrix (Prod.mk s) (Prod.mk t) := by
  unfold slice
  rw [conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul, mul_submatrix_one]
  rfl

private lemma slice_partition :
    (∑ s : Fin β, (slice s : Matrix _ (Fin n) ℂ) * (slice s)ᴴ) = 1 := by
  ext ⟨s, i⟩ ⟨t, j⟩
  simp [slice, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, submatrix_apply, Prod.mk.injEq,
    ite_and]

-- Global and blockwise Hermitian symmetry together say the off-diagonal blocks coincide
-- in opposite positions, not merely that one is the adjoint of the other.
private lemma block_symm (H : Sq (Fin β × Fin n)) (hp : H.IsHermitian)
    (hb : ∀ s t, (H.submatrix (Prod.mk s) (Prod.mk t)).IsHermitian) (s t : Fin β) :
    H.submatrix (Prod.mk s) (Prod.mk t) = H.submatrix (Prod.mk t) (Prod.mk s) := by
  rw [← (hb t s).eq, conjTranspose_submatrix, hp.eq]

private lemma kron_sum_left {α γ μ ν κ : Type*} [Fintype κ] (a : κ → Matrix α γ ℂ)
    (b : Matrix μ ν ℂ) : ∑ i, (a i ⊗ₖ b) = (∑ i, a i) ⊗ₖ b := by
  ext ⟨i, j⟩ ⟨u, v⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private lemma kron_sum_right {α γ μ ν κ : Type*} [Fintype κ] (a : Matrix α γ ℂ)
    (b : κ → Matrix μ ν ℂ) : ∑ i, (a ⊗ₖ b i) = a ⊗ₖ (∑ i, b i) := by
  ext ⟨i, j⟩ ⟨u, v⟩
  simp [Matrix.sum_apply, Finset.mul_sum]

-- e picks three or four distinct quaternion phases; using an injection handles three block
-- rows directly without projecting an isometry from a larger space back to a smaller one.
private def leg (e : Fin β ↪ Fin 4) (j : Fin 4) (s : Fin β) : Matrix (Ambient β n) (Source n) ℂ :=
  coeff j (e s) ⊗ₖ slice s

private def phase (e : Fin β ↪ Fin 4) (j : Fin 4) : Matrix (Ambient β n) (Source n) ℂ :=
  ∑ s, leg e j s

private lemma leg_gram (e : Fin β ↪ Fin 4) (H : Sq (Fin β × Fin n)) (j : Fin 4) (s t : Fin β) :
    (leg e j s)ᴴ * ((1 : Two) ⊗ₖ H) * leg e j t =
      ((coeff j (e s))ᴴ * coeff j (e t)) ⊗ₖ H.submatrix (Prod.mk s) (Prod.mk t) := by
  rw [leg, leg, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.mul_one, slice_block]

private lemma sum_cross {α κ : Type*} [Fintype κ] (g : κ → κ → Sq α)
    (hg : ∀ s t, s ≠ t → g s t + g t s = 0) : (∑ s, ∑ t, g s t) = ∑ s, g s s := by
  classical
  have hpair (s t : κ) : g s t + g t s = if t = s then g s s + g s s else 0 := by
    split_ifs with h
    · subst t; rfl
    · exact hg s t (Ne.symm h)
  have heq : (∑ s, ∑ t, g s t) + (∑ s, ∑ t, g s t) = (∑ s, g s s) + ∑ s, g s s := by
    conv_lhs => rhs; rw [Finset.sum_comm]
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    rw [← sum_add_distrib]
    calc (∑ t, (g s t + g t s)) = ∑ t, (if t = s then g s s + g s s else 0) :=
           sum_congr rfl fun t _ ↦ hpair s t
         _ = _ := by simp
  ext i j
  have hij := congrArg (fun m : Sq α ↦ m i j) heq
  simp only [Matrix.add_apply] at hij
  linear_combination (1 / 2 : ℂ) * hij

private lemma phase_gram (e : Fin β ↪ Fin 4) (H : Sq (Fin β × Fin n)) (hp : H.IsHermitian)
    (hb : ∀ s t, (H.submatrix (Prod.mk s) (Prod.mk t)).IsHermitian) (j : Fin 4) :
    (phase e j)ᴴ * ((1 : Two) ⊗ₖ H) * phase e j = (1 : Two) ⊗ₖ partialTraceLeft H := by
  simp only [phase, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, leg_gram]
  rw [sum_cross]
  swap
  · intro s t h
    rw [block_symm H hp hb t s, ← add_kronecker, coeff_cross j _ _ (e.injective.ne (Ne.symm h)),
      zero_kronecker]
  simp only [coeff_self, kron_sum_right]
  congr 1
  ext i j
  simp [Matrix.sum_apply, submatrix_apply, partialTraceLeft_apply]

private lemma phase_partition (e : Fin β ↪ Fin 4) :
    (∑ j, (phase e j : Matrix (Ambient β n) (Source n) ℂ) * (phase e j)ᴴ) =
      (4 : ℂ) • (1 : Sq (Ambient β n)) := by
  simp only [phase, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (f := fun (j : Fin 4) (t : Fin β) ↦ _)]
  simp only [leg, conjTranspose_kronecker, ← mul_kronecker_mul, kron_sum_left, coeff_orth,
    EmbeddingLike.apply_eq_iff_eq]
  have diag (s t : Fin β) :
      (if t = s then (4 : ℂ) • (1 : Two) else 0) ⊗ₖ
          ((slice t : Matrix _ (Fin n) ℂ) * (slice s)ᴴ) =
        if t = s then ((4 : ℂ) • (1 : Two)) ⊗ₖ (slice s * (slice s)ᴴ) else 0 := by
    split_ifs with h
    · subst t; rfl
    · rw [zero_kronecker]
  simp_rw [diag]
  simp only [sum_ite_eq', mem_univ, ite_true]
  rw [kron_sum_right, slice_partition, smul_kronecker, one_kronecker_one]

-- Pad a factor Z with zero columns using any coordinate isometry E, take a square unitary
-- polar factor, and keep its restriction to the image of E. No Gram inverse is required.
private lemma gram_orbit {α δ : Type*} [Fintype α] [Fintype δ] [DecidableEq δ]
    (E Z : Matrix α δ ℂ) (he : Eᴴ * E = 1) :
    ∃ U : Matrix α δ ℂ, Uᴴ * U = 1 ∧ Z * Zᴴ = U * (Zᴴ * Z) * Uᴴ := by
  classical
  let T := Z * Eᴴ
  obtain ⟨Q, P, hp, hPP, hT⟩ := exists_unitaryGroup_posSemidef T
  let Q₀ := Q.val
  have hQ : Q₀ᴴ * Q₀ = 1 := mem_unitaryGroup_iff'.mp Q.2
  have htt : T * Tᴴ = Z * Zᴴ := by
    simp only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Eᴴ E Zᴴ, he, Matrix.one_mul]
  have hgram : Tᴴ * T = E * (Zᴴ * Z) * Eᴴ := by
    simp only [T, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  refine ⟨Q₀ * E, ?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q₀ᴴ Q₀ E, hQ, Matrix.one_mul, he]
  calc Z * Zᴴ = T * Tᴴ := htt.symm
       _ = Q₀ * (P * P) * Q₀ᴴ := by
          rw [hT, conjTranspose_mul, hp.isHermitian.eq]
          simp only [Q₀, Matrix.mul_assoc]
       _ = _ := by rw [hPP, hgram, conjTranspose_mul]; simp only [Matrix.mul_assoc]

end FourIsometries

open FourIsometries in
/-- **Doubled positive matrices with three or four Hermitian block rows.**
Suppose $\beta\in\{3,4\}$ and $H$ is a complex positive semidefinite matrix partitioned into
$\beta\times\beta$ Hermitian blocks of size $n$. Write $\Delta$ for the sum of the diagonal
blocks. There are four complex $2\beta n$-by-$2n$ matrices $V_j$, each with $V_j^*V_j=I_{2n}$,
such that $H\oplus H=\tfrac14\sum_{j=1}^4 V_j(\Delta\oplus\Delta)V_j^*$. Here $I_2\otimes H$
and $I_2\otimes\Delta$ are the two respective direct sums. No invertibility is required.

Source: J.-C. Bourin, E.-Y. Lee and M. Lin, *Positive matrices partitioned into a small number
of Hermitian blocks*, Linear Algebra and its Applications 438 (2013), 2591–2598
(https://doi.org/10.1016/j.laa.2012.10.033), read in arXiv:1210.2914v1, §3, Theorem 3.1, p. 6
(https://arxiv.org/pdf/1210.2914v1#page=6). The empty block-size convention is included here. -/
theorem PosSemidef.exists_four_isometries_of_hermitian_blocks {β n : ℕ} (hβ : β = 3 ∨ β = 4)
    {H : Matrix (Fin β × Fin n) (Fin β × Fin n) ℂ} (hp : H.PosSemidef)
    (hb : ∀ s t : Fin β, (H.submatrix (Prod.mk s) (Prod.mk t)).IsHermitian) :
    ∃ V : Fin 4 → Matrix (Fin 2 × (Fin β × Fin n)) (Fin 2 × Fin n) ℂ,
      (∀ j, (V j)ᴴ * V j = 1) ∧ (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ H =
        (1 / 4 : ℂ) • ∑ j, V j * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ partialTraceLeft H) *
          (V j)ᴴ := by
  let e : Fin β ↪ Fin 4 := ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let s₀ : Fin β := ⟨0, by omega⟩
  let E := (1 : Two) ⊗ₖ (slice s₀ : Matrix _ (Fin n) ℂ)
  have he₀ : (slice s₀ : Matrix _ (Fin n) ℂ)ᴴ * slice (n := n) s₀ = (1 : Sq (Fin n)) := by
    simpa [submatrix_one _ (Prod.mk_right_injective s₀)] using
      slice_block (1 : Sq (Fin β × Fin n)) s₀ s₀
  have he : Eᴴ * E = 1 := by
    rw [show E = (1 : Two) ⊗ₖ slice s₀ from rfl, conjTranspose_kronecker, ← mul_kronecker_mul,
      he₀, conjTranspose_one, one_mul, one_kronecker_one]
  let G := (1 : Two) ⊗ₖ H
  have hG : G.PosSemidef := PosSemidef.one.kronecker hp
  let R := CFC.sqrt G
  have hr : Rᴴ = R := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian.eq
  have hs : R * R = G := CFC.sqrt_mul_sqrt_self G hG.nonneg
  let F (j : Fin 4) := (phase e j : Matrix (Ambient β n) (Source n) ℂ)
  let Z (j : Fin 4) := R * F j
  have hgram (j : Fin 4) : (Z j)ᴴ * Z j = (1 : Two) ⊗ₖ partialTraceLeft H := by
    dsimp only [Z]
    rw [conjTranspose_mul, hr, Matrix.mul_assoc, ← Matrix.mul_assoc R R, hs, ← Matrix.mul_assoc]
    exact phase_gram e H hp.isHermitian hb j
  have hout (j : Fin 4) : Z j * (Z j)ᴴ = R * (F j * (F j)ᴴ) * R := by
    dsimp only [Z]
    rw [conjTranspose_mul, hr]
    simp only [Matrix.mul_assoc]
  choose V hv hv' using fun j ↦ gram_orbit E (Z j) he
  refine ⟨V, hv, ?_⟩
  simp_rw [hgram] at hv'
  simp_rw [← hv', hout]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, phase_partition, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, hs, smul_smul]
  norm_num [G]

end Matrix
