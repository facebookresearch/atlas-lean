/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.Escape
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import MathlibExt.LinearAlgebra.Matrix.PencilDiscriminantDegree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Finding a matrix with distinct eigenvalues

The trace determinant has bounded degree in the entries and detects
separability in every characteristic. In positive dimension over an
algebraically closed field a diagonal with distinct nonzero entries can be
scaled to determinant one. In this setting a family detecting nonvanishing in
the required degree on the special linear group therefore contains a matrix
with an eigenbasis of distinct eigenvalues.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups

variable {E I : Type*} [Field E] [Fintype I] [DecidableEq I] {n : ℕ}

/-- The columns of the invertible matrix `S` are eigenvectors of `x`
with the indicated eigenvalues in order. -/
def Framed (S x : GL I E) (v : I → E) : Prop :=
  x.val * S.val = S.val * diagonal v

/-- The matrix has pairwise distinct eigenvalues in the given frame. -/
def Regular (S x : GL I E) : Prop :=
  ∃ v : I → E, Framed S x v ∧ Function.Injective v

/-- Over an algebraically closed field in positive dimension, rescale any
invertible matrix to determinant one using `IsAlgClosed.exists_pow_nat_eq`. -/
theorem rescale [IsAlgClosed E] [Nonempty I] (g : GL I E) :
    ∃ (a : E) (u : GL I E), a ≠ 0 ∧ u.val.det = 1 ∧ u.val = a • g.val := by
  have ne := (Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit).ne_zero
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (g.val.det)⁻¹
    (Fintype.card_pos (α := I))
  have ax : a ≠ 0 := by
    intro h
    rw [h, zero_pow Fintype.card_pos.ne'] at ha
    exact inv_ne_zero ne ha.symm
  have det : (a • g.val).det = 1 := by rw [Matrix.det_smul, ha, inv_mul_cancel₀ ne]
  exact ⟨a, GeneralLinearGroup.mkOfDetNeZero _ (det ▸ one_ne_zero), ax, det, rfl⟩

private theorem low_power (m : ℕ) :
    MatLow paired m (fun g : GL I E => g.val ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero]
    exact .const _
  | succ m ih =>
    simp only [pow_succ]
    exact ih.mul (A := _) (B := fun g => g.val) (fun i j => Low.coord (false, i, j))

private def gram (x : GL (Fin n) E) :=
  Matrix.of fun i j : Fin n => (x.val ^ (i.val + j.val)).trace

private theorem low_gram :
    Low paired (n * (2 * n)) (fun x : GL (Fin n) E => (gram x).det) := by
  conv => arg 2; lhs; rw [← Fintype.card_fin n]
  apply Low.det
  intro i j
  change Low _ _ (fun x : GL (Fin n) E => ∑ k, (x.val ^ (i.val + j.val)) k k)
  exact Low.sum _ fun k _ => (low_power _ k k).mono (by omega)

private theorem diagonal_test (v : Fin n → E) (hv : Function.Injective v)
    (x : GL (Fin n) E) (eq : x.val = diagonal v) : (gram x).det ≠ 0 := by
  have h : gram x = (vandermonde v)ᵀ * vandermonde v := by
    ext i j
    simp [gram, eq, diagonal_pow, trace_diagonal, Matrix.mul_apply, vandermonde_apply, pow_add]
  rw [h, det_mul, det_transpose]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr hv) (det_vandermonde_ne_zero_iff.mpr hv)

variable [IsAlgClosed E]

private theorem witness (hn : 0 < n) :
    ∃ g : GL (Fin n) E, g.val.det = 1 ∧ (gram g).det ≠ 0 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := Infinite.natEmbedding E
  let v (i : Fin n) : E := e (i.val + 1) - e 0
  have det : (diagonal v).det ≠ 0 := by
    rw [det_diagonal]
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (e.injective.ne (Nat.succ_ne_zero _))
  obtain ⟨a, g, ne, hg, eg⟩ := rescale (GeneralLinearGroup.mkOfDetNeZero _ det)
  refine ⟨g, hg, diagonal_test (fun i => a * v i) ?_ g ?_⟩
  · intro i j h
    exact Fin.ext (Nat.succ.inj (e.injective (sub_left_inj.mp (mul_left_cancel₀ ne h))))
  · rw [eg]
    change a • diagonal v = _
    ext i j
    by_cases eq : i = j <;> simp [eq]

private theorem diagonalize (x : GL (Fin n) E) (ne : (gram x).det ≠ 0) :
    ∃ S, Regular S x := by
  classical
  obtain ⟨eq, sep⟩ := Matrix.charpoly_discr_eq_det_trace_powers x.val
  have simple := sep.mpr (eq.symm ▸ ne)
  have card : Fintype.card (↥x.val.charpoly.roots.toFinset) = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots simple),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  let a := (Fintype.equivFinOfCardEq card).symm
  let v (i : Fin n) : E := a i
  have hv : Function.Injective v := Subtype.val_injective.comp a.injective
  have ev (i : Fin n) : Module.End.HasEigenvalue (Matrix.toLin' x.val) (v i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
      ← Polynomial.mem_roots x.val.charpoly_monic.ne_zero]
    exact Multiset.mem_toFinset.mp (a i).property
  choose w hw using fun i => (ev i).exists_hasEigenvector
  let B := Matrix.of fun i j => w j i
  have inj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff.mpr (Module.End.eigenvectors_linearIndependent' _ v hv w hw)
  have det : B.det ≠ 0 := by
    intro e
    obtain ⟨y, ny, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
    exact ny (inj (hy.trans (Matrix.mulVec_zero B).symm))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero B det, v, ?_, hv⟩
  change x.val * B = B * diagonal v
  ext i j
  rw [Matrix.mul_diagonal, mul_comm]
  exact congrFun (hw j).apply_eq_smul i

/-- A detector on determinant-one matrices over an algebraically closed
field contains a matrix with distinct eigenvalues when `n > 0` and it
covers degree `n * (2 * n)` in paired entries. Use
`Matrix.charpoly_discr_eq_det_trace_powers` and
`Module.End.eigenvectors_linearIndependent'`. -/
theorem regular_element {U : Type*} {u : U → GL (Fin n) E} {d : ℕ}
    (hn : 0 < n) (bound : n * (2 * n) ≤ d)
    (hit : Detects paired d (fun g : GL (Fin n) E => g.val.det = 1) u) :
    ∃ a S, Regular S (u a) := by
  obtain ⟨g, det, ne⟩ := witness (E := E) hn
  obtain ⟨a, ha⟩ := hit _ (low_gram.mono bound) g det ne
  exact ⟨a, diagonalize _ ha⟩

end MetaMathlibExt.SpecialLinearGrowth
