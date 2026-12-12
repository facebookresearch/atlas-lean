/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import MathlibExt.LinearAlgebra.Matrix.BorderedDeterminant
import MathlibExt.LinearAlgebra.Matrix.DeterminantLemma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.LinearCombination

/-!
# Principal minors determine a real symmetric matrix up to signs

Delete one row and column and add a variable multiple of the outer product of its border.
The bordered determinant formula and the matrix determinant lemma give the principal minors of
this pencil from those of the original matrix. By induction, the values of the pencil at two
parameters with the same sign pattern recover the compressed block up to sign conjugation and the
aligned border up to a common sign.
-/

namespace Matrix
namespace PrincipalSigns

private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Minors {n : ℕ} (A B : M n) := ∀ k (e : Fin k ↪ Fin n),
  (A.submatrix e e).det = (B.submatrix e e).det
private abbrev sign (b : Bool) : ℝ := if b then -1 else 1
private abbrev trim {n : ℕ} (A : M (n + 1)) : M n := A.submatrix Fin.castSucc Fin.castSucc
private abbrev col₀ {n : ℕ} (A : M (n + 1)) (i : Fin n) := A i.castSucc (Fin.last n)
private abbrev pencil {n : ℕ} (A : M (n + 1)) (t : ℝ) : M n :=
  trim A + vecMulVec (t • col₀ A) (col₀ A)

private lemma square_sign (b : Bool) : sign b * sign b = 1 := by cases b <;> norm_num [sign]

private lemma corner {n : ℕ} {A B : M (n + 1)} (h : Minors A B) :
    A (Fin.last n) (Fin.last n) = B (Fin.last n) (Fin.last n) := by
  let e : Fin 1 ↪ Fin (n + 1) := ⟨fun _ ↦ Fin.last n, fun _ _ _ ↦ Subsingleton.elim ..⟩
  have he := h 1 e
  rw [det_unique, det_unique] at he
  exact he

private lemma bordered {n k : ℕ} (A : M (n + 1)) (ha : A.IsSymm) (e : Fin k ↪ Fin n) :
    let f := Fin.snoc (fun i ↦ (e i).castSucc) (Fin.last n)
    let T := (trim A).submatrix e e
    let u := col₀ A ∘ e
    (A.submatrix f f).det = A (Fin.last n) (Fin.last n) * T.det - u ⬝ᵥ (T.adjugate *ᵥ u) := by
  intro f T u
  have eq : (A.submatrix f f).submatrix Fin.castSucc Fin.castSucc = T := by
    ext i j; simp [f, T, submatrix_apply]
  have h := det_eq_corner_mul_det_sub_sum_adjugate (A.submatrix f f)
  dsimp only at h
  rw [eq] at h
  simpa only [submatrix_apply, f, Fin.snoc_castSucc, Fin.snoc_last, u, col₀, Function.comp_apply,
    dotProduct, mulVec, Finset.mul_sum, ← mul_assoc, ha.apply (Fin.castSucc _) (Fin.last n)] using h

private lemma pencil_minors {n : ℕ} {A B : M (n + 1)} (ha : A.IsSymm) (hb : B.IsSymm)
    (h : Minors A B) (t : ℝ) : Minors (pencil A t) (pencil B t) := by
  intro k e
  let e₀ : Fin k ↪ Fin (n + 1) :=
    ⟨fun i ↦ (e i).castSucc, (Fin.castSucc_injective _).comp e.injective⟩
  let f : Fin (k + 1) ↪ Fin (n + 1) := ⟨Fin.snoc e₀ (Fin.last n),
    Fin.snoc_injective_of_injective e₀.injective (by
      rintro ⟨i, hi⟩; exact (e i).castSucc_lt_last.ne hi)⟩
  have small : ((trim A).submatrix e e).det = ((trim B).submatrix e e).det := h k e₀
  have pair := h (k + 1) f
  rw [show (A.submatrix f f).det = _ from bordered A ha e,
    show (B.submatrix f f).det = _ from bordered B hb e, corner h, small] at pair
  have expand (C : M (n + 1)) : ((pencil C t).submatrix e e).det =
      ((trim C).submatrix e e).det + t * ((col₀ C ∘ e) ⬝ᵥ
        (((trim C).submatrix e e).adjugate *ᵥ (col₀ C ∘ e))) := by
    change (((trim C).submatrix e e) + vecMulVec (t • (col₀ C ∘ e)) (col₀ C ∘ e)).det = _
    rw [det_add_vecMulVec, mulVec_smul, dotProduct_smul]; rfl
  rw [expand, expand, small, sub_right_inj.mp pair]

private lemma pencil_symm {n : ℕ} {A : M (n + 1)} (ha : A.IsSymm) (t : ℝ) :
    (pencil A t).IsSymm := by
  ext i j
  change A j.castSucc i.castSucc + t * col₀ A j * col₀ A i = _
  rw [ha.apply]; change _ = A i.castSucc j.castSucc + t * col₀ A i * col₀ A j; ring

private lemma affine_coeff {a b c d s t : ℝ} (hne : s ≠ t) (hs : a + s * b = c + s * d)
    (ht : a + t * b = c + t * d) : a = c ∧ b = d := by
  have h : (s - t) * (b - d) = 0 := by linear_combination hs - ht
  have h' := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))
  exact ⟨by rwa [h', add_left_inj] at hs, h'⟩

private lemma outer_sign {ι : Type*} (u v : ι → ℝ) (h : ∀ i j, u i * u j = v i * v j) :
    ∃ b : Bool, ∀ i, u i = sign b * v i := by
  classical
  by_cases zero : ∀ i, v i = 0
  · refine ⟨false, fun i ↦ ?_⟩
    have e := h i i; rw [zero i] at e ⊢; simpa using e
  · push Not at zero
    obtain ⟨i, hi⟩ := zero
    rcases eq_or_eq_neg_of_sq_eq_sq (u i) (v i) (by simpa [sq] using h i i) with hp | hm
    · exact ⟨false, fun j ↦ by simpa [sign] using mul_left_cancel₀ hi ((hp ▸ h i j))⟩
    · refine ⟨true, fun j ↦ ?_⟩
      have e := h i j; rw [hm, neg_mul] at e
      simp only [sign, ite_true, neg_one_mul]; apply mul_left_cancel₀ hi; rw [mul_neg]; linarith

private lemma recover (n : ℕ) (A B : M n) (ha : A.IsSymm) (hb : B.IsSymm) (h : Minors A B) :
    ∃ b : Fin n → Bool, ∀ i j, B i j = sign (b i) * A i j * sign (b j) := by
  induction n with
  | zero => exact ⟨Fin.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    choose b eq using fun t : ℝ ↦ ih (pencil A t) (pencil B t) (pencil_symm ha t)
      (pencil_symm hb t) (pencil_minors ha hb h t)
    obtain ⟨s, t, hst, he⟩ := Finite.exists_ne_map_eq_of_infinite b
    let d (i : Fin n) := sign (b s i)
    have coeff (i j : Fin n) : (trim B) i j = d i * (trim A) i j * d j ∧
        col₀ B i * col₀ B j = (d i * col₀ A i) * (d j * col₀ A j) := by
      apply affine_coeff hst
      · have e := eq s i j
        change _ + s * _ * _ = _ * (_ + s * _ * _) * _ at e
        simp only [trim, submatrix_apply, d] at e ⊢; linear_combination e
      · have e := eq t i j; rw [← he] at e
        change _ + t * _ * _ = _ * (_ + t * _ * _) * _ at e
        simp only [trim, submatrix_apply, d] at e ⊢; linear_combination e
    obtain ⟨last, hl⟩ := outer_sign (col₀ B) (fun i ↦ d i * col₀ A i) (fun i j ↦ (coeff i j).2)
    refine ⟨Fin.snoc (b s) last, ?_⟩
    intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp only [Fin.snoc_last]; rw [← corner h]
      linear_combination -A (Fin.last n) (Fin.last n) * square_sign last
    · rename_i j; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hb.apply j.castSucc (Fin.last n), ha.apply j.castSucc (Fin.last n)]
      simpa only [d, col₀, mul_assoc, mul_comm, mul_left_comm] using hl j
    · rename_i i; simp only [Fin.snoc_castSucc, Fin.snoc_last]
      simpa only [d, col₀, mul_assoc, mul_comm, mul_left_comm] using hl i
    · exact (by simpa [d, trim] using (coeff _ _).1)

end PrincipalSigns

open PrincipalSigns in
/-- **Principal minors of real symmetric matrices.** Two real symmetric matrices of the same
size have equal corresponding principal minors of every order if and only if one is obtained
from the other by conjugation by a diagonal matrix with entries $\pm1$. The support may be
disconnected and off-diagonal entries may vanish.

Source: G. M. Engel and H. Schneider, *Matrices diagonally similar to a symmetric matrix*,
Linear Algebra Appl. 29 (1980), 131–138, [DOI](https://doi.org/10.1016/0024-3795%2880%2990234-7),
[Theorem 3.5,
p. 136](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs062.pdf#page=6).
Their theorem uses selected circuit minors, a completely reducible first matrix and a symmetric
second matrix, and concludes diagonal similarity. The all-minor real symmetric sign form is
derived here. Complete reducibility is automatic by Definition 2.3(iii), p. 133; the proof of
Corollary 3.6, p. 137 compares squared diagonal multipliers along each edge. For real symmetric
matrices, normalizing those multipliers separately on each component gives the signs.
The paper fixes positive order in §2, p. 132; the empty case is included here. -/
public theorem isSymm_principalMinors_eq_iff_diagonal_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (ha : A.IsSymm) (hb : B.IsSymm) :
    (∀ k (e : Fin k ↪ ι), (A.submatrix e e).det = (B.submatrix e e).det) ↔
      ∃ d : ι → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧ B = diagonal d * A * diagonal d := by
  classical
  constructor
  · intro h
    let f := (Fintype.equivFin ι).symm
    obtain ⟨b, eq⟩ := recover _ (A.submatrix f f) (B.submatrix f f)
      (ha.submatrix _) (hb.submatrix _) (fun k e ↦ h k (e.trans f.toEmbedding))
    refine ⟨fun i ↦ sign (b (f.symm i)), fun i ↦ ?_, ?_⟩
    · cases he : b (f.symm i) <;> simp [sign, he]
    · ext i j
      simpa only [submatrix_apply, Equiv.apply_symm_apply, diagonal_mul, mul_diagonal] using
        eq (f.symm i) (f.symm j)
  · rintro ⟨d, hd, rfl⟩ k e
    let D := diagonal (d ∘ e)
    have he : (diagonal d * A * diagonal d).submatrix e e = D * A.submatrix e e * D := by
      ext i j; simp [D, submatrix_apply, mul_diagonal, diagonal_mul]
    have invol : D * D = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i
      rcases hd (e i) with hi | hi <;> simp [Function.comp_apply, hi]
    rw [he, det_mul, det_mul]
    have de : D.det * D.det = 1 := by rw [← det_mul, invol, det_one]
    linear_combination -(A.submatrix e e).det * de

end Matrix
