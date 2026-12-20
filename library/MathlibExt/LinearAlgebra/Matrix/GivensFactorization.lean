/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factorization by coordinate-plane rotations

A Givens rotation changes two standard coordinates and fixes the rest. Applying these rotations
one column at a time makes a real square matrix upper triangular. For a special orthogonal
matrix the resulting triangular matrix is the identity, giving a factorization of the original
matrix into at most $n(n-1)/2$ rotations.

## Main results

- `Matrix.exists_givens_prod_mulVec`: rotate a vector onto the nonnegative first axis.
- `Matrix.exists_givens_prod_mul_isUpperTriangular`: triangularize a real square matrix, with
  nonnegative diagonal entries before the last.
- `Matrix.exists_givens_prod_of_mem_specialOrthogonalGroup`: factor a real rotation into a
  bounded number of coordinate-plane rotations.
-/

@[expose] public section

namespace Matrix

variable {n : ℕ}

/-- **Coordinate-plane rotation parameters.** Choose two distinct coordinates $i,j$ of
$\mathbb R^n$ and two real coefficients $c,s$ with $c^2+s^2=1$.

Source: T. Frerix and J. Bruna, *Approximating Orthogonal Matrices with Effective Givens
Factorization*, Proc. 36th International Conference on Machine Learning, PMLR 97 (2019),
1993–2001 (https://proceedings.mlr.press/v97/frerix19a.html), read in arXiv:1905.05796v1, §3,
(1), p. 2, specify the coordinate plane and an angle. Here the parameters store the two
coefficients and their unit-circle relation instead of an angle.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5.
-/
structure GivensRotation (n : ℕ) where
  i : Fin n
  j : Fin n
  ne : i ≠ j
  c : ℝ
  s : ℝ
  unit : c ^ 2 + s ^ 2 = 1

namespace GivensRotation

/-- **Matrix of a coordinate-plane rotation.** Let $i\ne j$ be two coordinate indices and let
$c,s$ be real numbers with $c^2+s^2=1$. The $i,j$ coordinates change from $a,b$ to
$ca+sb,-sa+cb$, while all other coordinates are fixed.

Source: T. Frerix and J. Bruna, *Approximating Orthogonal Matrices with Effective Givens
Factorization*, Proc. 36th International Conference on Machine Learning, PMLR 97 (2019),
1993–2001 (https://proceedings.mlr.press/v97/frerix19a.html), read in arXiv:1905.05796v1, §3,
(1), p. 2, give this block for a real angle $\alpha$, with $c=\cos\alpha$ and $s=\sin\alpha$.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5.
-/
def toMatrix (r : GivensRotation n) : Matrix (Fin n) (Fin n) ℝ :=
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  (I.updateRow r.i (r.c • I r.i + r.s • I r.j)).updateRow r.j (-r.s • I r.i + r.c • I r.j)

private def opposite (r : GivensRotation n) : GivensRotation n :=
  { r with s := -r.s, unit := by simpa using r.unit }

private lemma action (r : GivensRotation n) (x : Fin n → ℝ) (k : Fin n) :
    (r.toMatrix *ᵥ x) k = if k = r.i then r.c * x r.i + r.s * x r.j
      else if k = r.j then -r.s * x r.i + r.c * x r.j else x k := by
  have h (k : Fin n) : (1 : Matrix (Fin n) (Fin n) ℝ) k ⬝ᵥ x = x k := congrFun (one_mulVec x) k
  have hij := r.ne
  by_cases hi : k = r.i <;> by_cases hj : k = r.j <;>
    simp_all [toMatrix, updateRow_mulVec, add_dotProduct, smul_dotProduct]

set_option backward.isDefEq.respectTransparency false in
private lemma transpose_eq (r : GivensRotation n) : r.toMatrixᵀ = r.opposite.toMatrix := by
  obtain ⟨i, j, hij, c, s, h⟩ := r
  ext k l
  simp only [toMatrix, opposite, transpose_apply, updateRow_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.one_apply, neg_neg]
  split_ifs <;> grind

private lemma orthogonal (r : GivensRotation n) : r.toMatrixᵀ * r.toMatrix = 1 := by
  rw [transpose_eq, ext_iff_mulVec]
  intro x
  ext k
  rw [← mulVec_mulVec, one_mulVec, action]
  rcases eq_or_ne k r.i with rfl | hi
  · simp only [opposite, action, ite_true, ite_eq_right r.ne.symm]
    linear_combination x r.i * r.unit
  rcases eq_or_ne k r.j with rfl | hj
  · simp only [opposite, action, ite_eq_right r.ne.symm, ite_true, neg_neg]
    linear_combination x r.j * r.unit
  · simp [opposite, action, hi, hj]

private lemma det_rotated (r : GivensRotation n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ((M.updateRow r.i (r.c • M r.i + r.s • M r.j)).updateRow r.j
      (-r.s • M r.i + r.c • M r.j)).det = M.det := by
  have swap : (M.updateRow r.j (M r.i)).updateRow r.i (M r.j) =
      M.submatrix (Equiv.swap r.i r.j) id := by
    ext k l
    by_cases hi : k = r.i <;> by_cases hj : k = r.j <;>
      simp_all [updateRow_apply, Equiv.swap_apply_def, r.ne, r.ne.symm]
  have repeated : ((M.updateRow r.j (M r.i)).updateRow r.i (M r.i)).det = 0 :=
    det_zero_of_row_eq r.ne (by simp [r.ne.symm])
  rw [det_updateRow_add, det_updateRow_smul, det_updateRow_smul,
    updateRow_comm _ r.ne, updateRow_comm _ r.ne, updateRow_eq_self, det_updateRow_add,
    det_updateRow_smul, det_updateRow_smul, repeated, swap, det_permute, det_updateRow_add,
    det_updateRow_smul, det_updateRow_smul, updateRow_eq_self, det_updateRow_eq_zero r.ne.symm]
  simp [Equiv.Perm.sign_swap r.ne]
  linear_combination M.det * r.unit

private lemma det_eq_one (r : GivensRotation n) : r.toMatrix.det = 1 :=
  (det_rotated r 1).trans det_one

private abbrev product (l : List (GivensRotation n)) := (l.map toMatrix).prod

private lemma product_orthogonal (l : List (GivensRotation n)) :
    (product l)ᵀ * product l = 1 := by
  induction l with
  | nil => simp [product]
  | cons r l ih =>
    change (r.toMatrix * product l)ᵀ * (r.toMatrix * product l) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc r.toMatrixᵀ, r.orthogonal,
      Matrix.one_mul, ih]

private lemma product_det (l : List (GivensRotation n)) : (product l).det = 1 := by
  induction l with
  | nil => simp [product]
  | cons r l ih => simpa [product, r.det_eq_one, det_mul] using ih

private lemma exists_coefficients (a b : ℝ) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ -s * a + c * b = 0 ∧ 0 ≤ c * a + s * b := by
  let h := Real.sqrt (a ^ 2 + b ^ 2)
  have hsq : h ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  rcases eq_or_ne h 0 with hz | hz
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact ⟨1, 0, by norm_num, by simp [hb], by simp [ha]⟩
  · refine ⟨a / h, b / h, ?_, ?_, ?_⟩
    · field_simp
      linarith
    · ring
    · have hpos : 0 < h := lt_of_le_of_ne (Real.sqrt_nonneg _) hz.symm
      have heq : a / h * a + b / h * b = h := by field_simp; nlinarith
      rw [heq]
      exact hpos.le

-- Clear a chosen set of coordinates into a pivot. Tracking the planes used lets the same
-- sweep be applied to a matrix without disturbing its previously cleared columns.
private lemma clearCoords (x : Fin n → ℝ) (i : Fin n) (S : Finset (Fin n)) (hi : i ∉ S) :
    ∃ l : List (GivensRotation n), l.length = S.card ∧
      (∀ r ∈ l, r.i = i ∧ r.j ∈ S) ∧ (∀ j ∈ S, (product l *ᵥ x) j = 0) ∧
      (S.Nonempty → 0 ≤ (product l *ᵥ x) i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | @insert j S hj ih =>
    obtain ⟨hij, hiS⟩ : i ≠ j ∧ i ∉ S := by simpa only [Finset.mem_insert, not_or] using hi
    obtain ⟨l, hlen, hplanes, hclear, _⟩ := ih hiS
    let y := product l *ᵥ x
    obtain ⟨c, s, hu, hz, hp⟩ := exists_coefficients (y i) (y j)
    let r : GivensRotation n := ⟨i, j, hij, c, s, hu⟩
    have step : product (r :: l) *ᵥ x = r.toMatrix *ᵥ y := (mulVec_mulVec ..).symm
    refine ⟨r :: l, by simp [hlen, hj], ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact ⟨rfl, Finset.mem_insert_self ..⟩
      · exact ⟨(hplanes t ht).1, Finset.mem_insert_of_mem (hplanes t ht).2⟩
    · intro k hk
      rw [step, action]
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [r, hij.symm] using hz
      · simpa [r, ne_of_mem_of_not_mem hk hiS, ne_of_mem_of_not_mem hk hj] using hclear k hk
    · intro _
      simpa [step, action, r] using hp

private lemma fixes (l : List (GivensRotation n)) (x : Fin n → ℝ)
    (hx : ∀ r ∈ l, x r.i = 0 ∧ x r.j = 0) : product l *ᵥ x = x := by
  induction l with
  | nil => simp [product]
  | cons r l ih =>
    change (r.toMatrix * product l) *ᵥ x = x
    rw [← mulVec_mulVec, ih fun t ht ↦ hx t (List.mem_cons_of_mem _ ht)]
    have h := hx r List.mem_cons_self
    ext k
    rw [action]
    split_ifs with hi hj <;> simp_all

end GivensRotation

open GivensRotation

/-- **Reduction of a vector to the first axis.** For each integer $m\ge2$ and each vector
$x\in\mathbb R^m$, there is a list of exactly $m-1$ coordinate-plane rotations whose product
sends $x$ to the first coordinate vector scaled by $\sqrt{\sum_{j=1}^m x_j^2}$.

Source: The exact count and the nonnegative first coordinate are proved here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5.
-/
theorem exists_givens_prod_mulVec (x : Fin (n + 2) → ℝ) :
    ∃ l : List (GivensRotation (n + 2)), l.length = n + 1 ∧
      (l.map toMatrix).prod *ᵥ x = Pi.single 0 (Real.sqrt (∑ j, x j ^ 2)) := by
  obtain ⟨l, hlen, _, hz, hp⟩ := clearCoords x 0 (Finset.univ.erase 0) (by simp)
  have hlen' : l.length = n + 1 := by simpa using hlen
  refine ⟨l, hlen', ?_⟩
  let y := product l *ᵥ x
  have hy : y = Pi.single 0 (y 0) := by
    ext j
    by_cases hj : j = 0
    · simp [hj]
    · simpa [Pi.single_eq_of_ne hj] using hz j (by simp [hj])
  have hp' : 0 ≤ y 0 := hp ⟨1, by simp⟩
  have hd : y ⬝ᵥ y = x ⬝ᵥ x := by
    change (product l *ᵥ x) ⬝ᵥ (product l *ᵥ x) = _
    rw [← dotProduct_transpose_mulVec, mulVec_mulVec, product_orthogonal, one_mulVec]
  conv_lhs at hd => rw [hy]
  simp only [single_dotProduct, Pi.single_eq_same] at hd
  have hs : y 0 = Real.sqrt (∑ j, x j ^ 2) := by
    rw [← Real.sqrt_sq hp']
    congr 1
    simpa [dotProduct, pow_two] using hd
  exact hy.trans (congrArg (Pi.single 0) hs)

private lemma clearColumns (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) (hk : k ≤ n) :
    ∃ l : List (GivensRotation n), l.length + (n - k).choose 2 = n.choose 2 ∧
      ∀ j : Fin n, j.val < k →
        (∀ a, j < a → (product l * A) a j = 0) ∧
        (j.val + 1 < n → 0 ≤ (product l * A) j j) := by
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
    have hkn : k < n := hk
    let i : Fin n := ⟨k, hkn⟩
    obtain ⟨l, hl, hcols⟩ := ih hkn.le
    let B := product l * A
    obtain ⟨t, ht, hplanes, hz, hp⟩ := clearCoords (B.col i) i (Finset.Ioi i) (by simp)
    have hprod : product (t ++ l) * A = product t * B := by
      simp [product, B, Matrix.mul_assoc]
    have hcol (j : Fin n) : (product t * B).col j = product t *ᵥ B.col j := rfl
    have unchanged (j : Fin n) (hj : j < i) : (product t * B).col j = B.col j := by
      rw [hcol]
      apply fixes
      intro r hr
      obtain ⟨he, hgt⟩ := hplanes r hr
      have hzero := (hcols j hj).1
      exact ⟨he ▸ hzero i hj, hzero r.j (lt_trans hj (Finset.mem_Ioi.mp hgt))⟩
    refine ⟨t ++ l, ?_, ?_⟩
    · rw [List.length_append, ht, Fin.card_Ioi]
      have hrec := Nat.choose_succ_succ (n - (k + 1)) 1
      rw [Nat.choose_one_right, show (n - (k + 1)).succ = n - k by omega] at hrec
      change (n - k).choose 2 = n - (k + 1) + (n - (k + 1)).choose 2 at hrec
      change n - 1 - k + l.length + (n - (k + 1)).choose 2 = n.choose 2
      rw [← hl, hrec]
      omega
    · intro j hj
      rw [hprod]
      by_cases he : j = i
      · subst j
        refine ⟨fun a ha ↦ hz a (Finset.mem_Ioi.mpr ha), fun hlast ↦ hp ?_⟩
        exact ⟨⟨i.val + 1, hlast⟩, Finset.mem_Ioi.mpr (by exact Nat.lt_succ_self _)⟩
      · have hji : j < i := by
          have hne : j.val ≠ k := fun e ↦ he (Fin.ext e)
          exact show j.val < k by omega
        have hsame (a : Fin n) : (product t * B) a j = B a j := congrFun (unchanged j hji) a
        simpa only [hsame, B] using hcols j hji

/-- **Triangularization by coordinate-plane rotations.** For every real $n\times n$ matrix $A$,
there is a product $Q$ of at most $n(n-1)/2$ coordinate-plane rotations such that $QA$ is
upper triangular and each diagonal entry before the last is nonnegative.

Source: Proved here for arbitrary square matrices, including singular matrices and the empty matrix,
with the stated diagonal signs.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5.
-/
theorem exists_givens_prod_mul_isUpperTriangular (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ l : List (GivensRotation n), l.length ≤ n * (n - 1) / 2 ∧
      let B := (l.map toMatrix).prod * A
      B.IsUpperTriangular ∧ ∀ j : Fin n, j.val + 1 < n → 0 ≤ B j j := by
  obtain ⟨l, hl, hcols⟩ := clearColumns A n le_rfl
  refine ⟨l, ?_, fun {i j} hj ↦ (hcols j j.isLt).1 i hj, fun j ↦ (hcols j j.isLt).2⟩
  simpa [Nat.choose_two_right] using hl.le

private lemma eq_one_of_triangular_rotation {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B ∈ specialOrthogonalGroup (Fin n) ℝ) (htri : B.IsUpperTriangular)
    (hnonneg : ∀ j : Fin n, j.val + 1 < n → 0 ≤ B j j) : B = 1 := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp hB
  have horth := (mem_orthogonalGroup_iff' _ _).mp ho
  let _ := invertibleOfLeftInverse _ _ horth
  have ht : Bᵀ.IsUpperTriangular :=
    inv_eq_left_inv horth ▸ blockTriangular_inv_of_blockTriangular htri
  have hdiag : B = diagonal B.diag := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact (ht (i := j) (j := i) hij).trans (diagonal_apply_ne _ hij.ne).symm
    · simp [diag]
    · exact (htri hji).trans (diagonal_apply_ne _ hji.ne').symm
  have hsquare (j : Fin n) : B j j * B j j = 1 := by
    have hh := horth
    conv_lhs at hh => rw [hdiag, diagonal_transpose, diagonal_mul_diagonal]
    simpa [diag] using congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M j j) hh
  have hone (j : Fin n) (hj : j.val + 1 < n) : B j j = 1 := by
    nlinarith [hsquare j, hnonneg j hj]
  have hall (i : Fin n) : B i i = 1 := by
    by_cases hi : i.val + 1 < n
    · exact hone i hi
    · rw [det_of_isUpperTriangular htri, Finset.prod_eq_single i] at hd
      · exact hd
      · intro j _ hji
        have : j.val ≠ i.val := fun e ↦ hji (Fin.ext e)
        exact hone j (by have := j.isLt; have := i.isLt; omega)
      · simp
  exact hdiag.trans (by ext i j; by_cases h : i = j <;> simp [h, diag, hall, Matrix.one_apply])

private lemma product_reverse_opposite (l : List (GivensRotation n)) :
    product (l.reverse.map opposite) = (product l)ᵀ := by
  induction l with
  | nil => simp [product]
  | cons r l ih =>
    simpa [product, transpose_eq, List.prod_append, transpose_mul] using
      congrArg (· * r.opposite.toMatrix) ih

/-- **Factorization of a rotation into coordinate-plane rotations.** Every real orthogonal
$n\times n$ matrix of determinant $1$ is a product of at most $n(n-1)/2$ rotations, each in a
plane spanned by two standard coordinate vectors.

Source: T. Frerix and J. Bruna, *Approximating Orthogonal Matrices with Effective Givens
Factorization*, Proc. 36th International Conference on Machine Learning, PMLR 97 (2019),
1993–2001 (https://proceedings.mlr.press/v97/frerix19a.html), read in arXiv:1905.05796v1, §3,
p. 2, paragraph after equation (1), state the bound for $SO(n)$. The empty product in
dimension zero is included here.

See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §5.
-/
theorem exists_givens_prod_of_mem_specialOrthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ specialOrthogonalGroup (Fin n) ℝ) :
    ∃ l : List (GivensRotation n), l.length ≤ n * (n - 1) / 2 ∧ (l.map toMatrix).prod = A := by
  obtain ⟨l, hlen, htri, hsign⟩ := exists_givens_prod_mul_isUpperTriangular A
  have hl : product l ∈ specialOrthogonalGroup (Fin n) ℝ :=
    mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ _).mpr (product_orthogonal l),
      product_det l⟩
  have h := eq_one_of_triangular_rotation ((specialOrthogonalGroup _ _).mul_mem hl hA) htri hsign
  refine ⟨l.reverse.map opposite, by simpa using hlen, ?_⟩
  change product _ = A
  rw [product_reverse_opposite]
  calc (product l)ᵀ = (product l)ᵀ * (product l * A) := by rw [h, Matrix.mul_one]
       _ = A := by rw [← Matrix.mul_assoc, product_orthogonal, Matrix.one_mul]

end Matrix
