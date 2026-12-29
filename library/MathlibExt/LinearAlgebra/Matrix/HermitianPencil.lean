/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import MathlibExt.Analysis.Matrix.NormalSpectralTheorem
import Mathlib.Tactic.LinearCombination

/-!
# Simultaneous congruence diagonalization with an invertible Hermitian form

For simultaneous diagonalization by congruence of complex Hermitian $H,K$ with $H$ invertible,
the normalized matrix $H^{-1}K$ must have an eigenbasis with real eigenvalues; the vectors can
be complex. In this eigenbasis the Gram matrix of $H$ commutes with the eigenvalue diagonal.
A unitary change of this intermediate basis then diagonalizes the two forms together, without
any definiteness assumption on $H$.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev realDiag (a : n → ℝ) := diagonal (fun i ↦ (a i : ℂ))

omit [Fintype n] in
private lemma realDiag_star (a : n → ℝ) : star (realDiag a) = realDiag a := by
  simp [realDiag, star_eq_conjTranspose]

private lemma diag_upper {a b c : ℂ} (h : a + Complex.I * b = c)
    (h' : a - Complex.I * b = star c) : a = (c.re : ℂ) ∧ b = (c.im : ℂ) := by
  have sum := Complex.re_add_im c
  have diff : (c.re : ℂ) - c.im * Complex.I = star c := by
    apply Complex.ext <;> simp
  constructor
  · linear_combination (h + h' - sum - diff) / 2
  · have e : Complex.I * (b - c.im) = 0 := by
      linear_combination (h - h' - sum + diff) / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left Complex.I_ne_zero)

private lemma joint_unitary_real_diag {G D : Matrix n n ℂ} (g : star G = G) (d : star D = D)
    (comm : G * D = D * G) : ∃ U : unitaryGroup n ℂ, ∃ a b : n → ℝ,
      star U.val * G * U.val = realDiag a ∧ star U.val * D * U.val = realDiag b := by
  let Z := G + Complex.I • D
  have adj : star Z = G - Complex.I • D := by
    simp [Z, star_add, star_smul, g, d, RCLike.star_def, sub_eq_add_neg]
  have normal : IsStarNormal Z := by
    constructor; change star Z * Z = Z * star Z
    rw [adj]; dsimp only [Z]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, comm]; abel
  obtain ⟨V, hV, w, h⟩ := exists_unitary_diagonal_of_isStarNormal normal
  let A := star V * G * V
  let B := star V * D * V
  have e : A + Complex.I • B = diagonal w := by
    simpa only [Z, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, A, B] using h
  have e' : A - Complex.I • B = diagonal fun i ↦ star (w i) := by
    have hh := congrArg star h
    rw [star_mul, star_mul, star_star, adj] at hh
    simpa only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, A, B,
      star_eq_conjTranspose, diagonal_conjTranspose, Pi.star_def] using hh
  refine ⟨⟨V, hV⟩, fun i ↦ (w i).re, fun i ↦ (w i).im, ?_⟩
  have coeff (i j : n) := diag_upper (a := A i j) (b := B i j) (c := diagonal w i j)
    (congrFun (congrFun e i) j) (by
      have hh := congrFun (congrFun e' i) j
      simpa only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply, apply_ite star,
        star_zero] using hh)
  constructor <;> ext i j
  · by_cases he : i = j <;> simpa [A, realDiag, diagonal_apply, he] using (coeff i j).1
  · by_cases he : i = j <;> simpa [B, realDiag, diagonal_apply, he] using (coeff i j).2

/-- **Simultaneous diagonalization of an invertible Hermitian pencil.** Let $H,K$ be complex
Hermitian square matrices of the same finite size, with $H$ invertible but not necessarily
positive definite. There is an invertible complex $S$ such that $S^*HS$ and $S^*KS$ are both
real diagonal matrices if and only if $H^{-1}K$ is similar over the complex numbers to a real
diagonal matrix (equivalently, it is diagonalizable with real spectrum). No invertibility of
$K$ is required.

Source: T. H. Le and T. N. Nguyen, *Simultaneous Diagonalization via Congruence of Hermitian
Matrices: Some Equivalent Conditions and a Numerical Solution*, SIAM J. Matrix Anal. Appl.
43 (2022), no. 2, 882–911, [DOI](https://doi.org/10.1137/21M1390657); read in
[arXiv:2007.14034v2](https://arxiv.org/pdf/2007.14034v2#page=7), Theorem 4(1)(b), p. 7, with
the definition on p. 2. This is the two-form specialization with pencil member $H$: the common
kernel vanishes and the other normalized matrix is the identity. The source assumes nonzero
input matrices; the zero second matrix and size zero are included here. -/
theorem isHermitian_congr_realDiagonal_iff {H K : Matrix n n ℂ} (hH : H.IsHermitian)
    (hK : K.IsHermitian) (invH : IsUnit H) :
    (∃ (S : (Matrix n n ℂ)ˣ) (a b : n → ℝ),
      star S.val * H * S.val = diagonal (fun i ↦ (a i : ℂ)) ∧
      star S.val * K * S.val = diagonal (fun i ↦ (b i : ℂ))) ↔
    ∃ (P : (Matrix n n ℂ)ˣ) (d : n → ℝ),
      (↑P⁻¹ : Matrix n n ℂ) * (H⁻¹ * K) * P.val = diagonal (fun i ↦ (d i : ℂ)) := by
  classical
  have hHdet := H.isUnit_iff_isUnit_det.mp invH
  constructor
  · rintro ⟨S, a, b, h₁, h₂⟩
    have us := isUnit_star.mpr S.isUnit
    have ua : IsUnit (diagonal fun i ↦ (a i : ℂ)) := by
      rw [← h₁]; exact (us.mul invH).mul S.isUnit
    have nz (i) : a i ≠ 0 := by
      have hi : IsUnit (a i : ℂ) := (isUnit_diagonal.mp ua).map (Pi.evalMonoidHom _ i)
      exact_mod_cast isUnit_iff_ne_zero.mp hi
    let d := fun i ↦ b i / a i
    have hd : realDiag a * realDiag d = realDiag b := by
      rw [realDiag, realDiag, diagonal_mul_diagonal]; congr 1; funext i
      change (a i : ℂ) * ((b i / a i : ℝ) : ℂ) = (b i : ℂ)
      rw [← Complex.ofReal_mul]; congr 1; field_simp [nz i]
    have inter : K * S.val = H * S.val * realDiag d := by
      apply us.mul_left_cancel
      simpa only [Matrix.mul_assoc] using
        h₂.trans (hd.symm.trans (congrArg (· * realDiag d) h₁.symm))
    refine ⟨S, d, ?_⟩
    calc (↑S⁻¹ : Matrix n n ℂ) * (H⁻¹ * K) * S.val = ↑S⁻¹ * (H⁻¹ * (K * S.val)) := by
          simp only [Matrix.mul_assoc]
         _ = _ := by rw [inter]; simp only [← Matrix.mul_assoc, H.nonsing_inv_mul hHdet,
                       one_mul, Units.inv_mul, realDiag]
  · rintro ⟨P, d, hP⟩
    let G := star P.val * H * P.val
    let D := realDiag d
    have factor : K * P.val = H * P.val * D := by
      have eq := congrArg (fun X ↦ H * (P.val * X)) hP
      simpa only [← Matrix.mul_assoc, Units.mul_inv, mul_one, H.mul_nonsing_inv hHdet,
        one_mul] using eq
    have hk : star P.val * K * P.val = G * D := by
      simpa only [G, Matrix.mul_assoc] using congrArg (star P.val * ·) factor
    have herm {M : Matrix n n ℂ} (hm : M.IsHermitian) : star (star P.val * M * P.val) =
        star P.val * M * P.val := (isHermitian_conjTranspose_mul_mul P.val hm).isSelfAdjoint
    have g : star G = G := herm hH
    have dstar : star D = D := realDiag_star d
    have comm : G * D = D * G := by
      have e := herm hK; rw [hk, star_mul, g, dstar] at e; exact e.symm
    obtain ⟨U, a, b, hg, hd⟩ := joint_unitary_real_diag g dstar comm
    let S := P * Unitary.toUnits U
    have valS : S.val = P.val * U.val := rfl
    refine ⟨S, a, fun i ↦ a i * b i, ?_, ?_⟩
    · simpa only [valS, star_mul, G, Matrix.mul_assoc] using hg
    · have insert : star U.val * (G * D) * U.val =
          (star U.val * G * U.val) * (star U.val * D * U.val) := by
        have rem (X : Matrix n n ℂ) : U.val * (star U.val * X) = X := by
          rw [← Matrix.mul_assoc, Unitary.mul_star_self_of_mem U.property, one_mul]
        simp only [Matrix.mul_assoc, rem]
      rw [hg, hd, realDiag, realDiag, diagonal_mul_diagonal] at insert
      simpa only [valS, star_mul, ← hk, Matrix.mul_assoc,
        Complex.ofReal_mul] using insert

end Matrix
