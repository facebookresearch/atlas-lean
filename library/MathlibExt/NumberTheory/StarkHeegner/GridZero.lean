/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Vandermonde

/-!
# A zero estimate on a translated additive and multiplicative grid

Using consecutive horizontal translates makes the leading determinant an ordinary Vandermonde
matrix. The degree of the resulting univariate polynomial bounds the number of bad additive nodes.
-/

namespace MetaMathlibExt.StarkHeegner

open Polynomial Matrix
open scoped Polynomial

variable {F : Type*} [Field F]

private lemma top_det {n : ℕ} (A : Matrix (Fin n) (Fin n) F[X]) (d : Fin n → ℕ)
    (hd : ∀ i j, (A i j).natDegree = d j) (hn : ∀ i j, A i j ≠ 0) :
    A.det.natDegree ≤ ∑ j, d j ∧
      A.det.coeff (∑ j, d j) = (Matrix.of fun i j ↦ (A i j).leadingCoeff).det := by
  have deg (σ : Equiv.Perm (Fin n)) : (∏ j, A (σ j) j).natDegree = ∑ j, d j := by
    rw [natDegree_prod _ _ (fun j _ ↦ hn _ j)]
    simp only [hd]
  constructor
  · rw [Matrix.det_apply]
    exact natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ (natDegree_smul_le _ _).trans (deg σ).le
  · rw [Matrix.det_apply, finsetSum_coeff, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [AddMonoidAlgebra.coeff_smul_apply, ← deg σ, coeff_natDegree, leadingCoeff_prod]
    rfl

/-- **Zero estimate on horizontal translates.** Let $P_j$ be nonzero polynomials over a field
and $z_j$ distinct nonzero scalars for $0\le j<n$, $n>0$. For any finite set of more than
$\sum_j\deg P_j$ distinct nodes $x_a$, any shifts $s_i$, and any nonzero weights
$w_{aj}$, at least one of $\sum_j z_j^i P_j(x_a+s_i)w_{aj}$ is nonzero. This applies in
particular to the active exponents of a bivariate polynomial on an exponential grid.

Source: [OpenMaths, *Two logarithms I: interpolation determinants*
(§3, Lemma 6.2)][openmaths2026twologsi]. -/
public theorem translated_grid_nonzero {n : ℕ} (hn : 0 < n) {ι : Type*} [Fintype ι]
    (p : Fin n → F[X]) (hp : ∀ j, p j ≠ 0) (z : Fin n → F) (hz : Function.Injective z)
    (hz0 : ∀ j, z j ≠ 0) (s : Fin n → F) (x : ι → F) (hx : Function.Injective x)
    (w : ι → Fin n → F) (hw : ∀ a j, w a j ≠ 0)
    (hcard : (∑ j, (p j).natDegree) < Fintype.card ι) :
    ∃ (a : ι) (i : Fin n), (∑ j, (z j) ^ i.val * (p j).eval (x a + s i) * w a j) ≠ 0 := by
  classical
  let A : Matrix (Fin n) (Fin n) F[X] := Matrix.of fun i j ↦
    C ((z j) ^ i.val) * (p j).comp (X + C (s i))
  have hd (i j) : (A i j).natDegree = (p j).natDegree := by
    change (C ((z j) ^ i.val) * _).natDegree = _
    rw [natDegree_C_mul (pow_ne_zero _ (hz0 j)), natDegree_comp, natDegree_X_add_C, mul_one]
  have hc (i j) : (A i j).leadingCoeff = (p j).leadingCoeff * (z j) ^ i.val := by
    simp [A, leadingCoeff_mul, leadingCoeff_comp (q := X + C (s i)) (by simp), mul_comm]
  have ha (i j) : A i j ≠ 0 := leadingCoeff_ne_zero.mp (hc i j ▸
    mul_ne_zero (leadingCoeff_ne_zero.mpr (hp j)) (pow_ne_zero _ (hz0 j)))
  obtain ⟨hdeg, hcoeff⟩ := top_det A _ hd ha
  have htop : (Matrix.of fun i j ↦ (A i j).leadingCoeff) =
      Matrix.of (fun i j ↦ (p j).leadingCoeff * (vandermonde z).transpose i j) := by
    ext i j
    exact hc i j
  rw [htop, Matrix.det_mul_row, Matrix.det_transpose] at hcoeff
  have hdet : A.det ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ leadingCoeff_ne_zero.mpr (hp j))
      (Matrix.det_vandermonde_ne_zero_iff.mpr hz) hcoeff.symm
  by_contra! hall
  apply hdet
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero A.det hx _ (hdeg.trans_lt hcard)
  intro a
  let f := Polynomial.evalRingHom (x a)
  change f A.det = 0
  rw [RingHom.map_det]
  by_contra h
  have hker : (f.mapMatrix A).mulVec (w a) = 0 := by
    funext i
    simpa only [Matrix.mulVec, dotProduct, f, RingHom.mapMatrix_apply, Matrix.map_apply,
      coe_evalRingHom, A, Matrix.of_apply, eval_mul, eval_C, eval_comp, eval_add, eval_X,
      Pi.zero_apply] using hall a i
  have hz' := congrFun (Matrix.eq_zero_of_mulVec_eq_zero h hker) ⟨0, hn⟩
  exact hw a ⟨0, hn⟩ hz'

end MetaMathlibExt.StarkHeegner
