/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.UnitaryGroup
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Polar
import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-!
# Thompson's matrix-valued triangle inequality

A unitary polar factor first makes the sum positive. For each transformed summand the
ordered eigenvalues of its Hermitian part are bounded by those of its modulus. Aligning the
two eigenbases promotes the scalar comparisons to a matrix inequality in the Löwner order.
-/

public section

namespace Matrix

open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexStarModule InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.CourantFischer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace ThompsonTriangle

private abbrev M (ι : Type*) := Matrix ι ι ℂ
private abbrev E (ι : Type*) := EuclideanSpace ℂ ι
private noncomputable abbrev rePart (A : M ι) : M ι := ℜ A
private noncomputable abbrev op (A : M ι) := Matrix.toEuclideanCLM (𝕜 := ℂ) A

-- Polar decomposition with the specified positive square root, even when its kernel is nonzero.
private lemma polar (A : M ι) : ∃ U : unitaryGroup ι ℂ, A = (U : M ι) * CFC.abs A := by
  obtain ⟨U, P, hp, square, eq⟩ := exists_unitaryGroup_posSemidef A
  refine ⟨U, ?_⟩
  rwa [show CFC.abs A = P from CFC.sqrt_unique square hp.nonneg]

private lemma norm_abs_apply (A : M ι) (x : E ι) : ‖op A x‖ = ‖op (CFC.abs A) x‖ := by
  obtain ⟨U, fact⟩ := polar A
  have un : op (U : M ι) ∈ unitary (E ι →L[ℂ] E ι) := by
    constructor
    · simpa only [op, ← map_star, ← map_mul, map_one] using
        congrArg (op (ι := ι)) (Unitary.star_mul_self_of_mem U.2)
    · simpa only [op, ← map_star, ← map_mul, map_one] using
        congrArg (op (ι := ι)) (Unitary.mul_star_self_of_mem U.2)
  conv_lhs => rw [fact]; unfold op; rw [map_mul]
  exact ContinuousLinearMap.norm_map_of_mem_unitary un _

private lemma rayleigh_re (A : M ι) (x : E ι) :
    rayleighForm (rePart A).toEuclideanLin x = (inner ℂ (op A x) x).re := by
  let T := op A
  have eq : op (rePart A) = ((2 : ℂ)⁻¹) • (T + star T) := by
    dsimp only [op, T, rePart]
    rw [realPart_apply_coe, ← Complex.coe_smul, map_smul, map_add, map_star]
    simp only [Complex.ofReal_inv, Complex.ofReal_ofNat]
  change (inner ℂ (op (rePart A) x) x).re = _
  have adj : inner ℂ ((star T) x) x = inner ℂ x (T x) := T.adjoint_inner_left x x
  rw [eq, _root_.smul_apply, _root_.add_apply, inner_smul_left,
    inner_add_left, adj]
  have symm : (inner ℂ x (T x)).re = (inner ℂ (T x) x).re := by
    rw [← inner_conj_symm (T x) x, Complex.conj_re]
  change _ = (inner ℂ (T x) x).re
  simp [Complex.mul_re, symm]; ring

-- On the tail eigenbasis span of P ≥ 0, the operator norm of P is bounded by the first
-- eigenvalue in that tail. This is a norm estimate, not just a Rayleigh quotient estimate.
private lemma tail_norm {P : M ι} (pos : P.PosSemidef) (k : Fin (Fintype.card ι)) :
    let h := isSymmetric_toEuclideanLin_iff.mpr pos.isHermitian
    let hn := finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)
    ∀ x ∈ Submodule.span ℂ (Set.range (tailFamily h hn k.isLt)), ‖x‖ = 1 →
      ‖op P x‖ ≤ h.eigenvalues hn k := by
  intro h hn x hx h1
  let b := h.eigenvectorBasis hn
  let v := h.eigenvalues hn
  have pv (j : Fin (Fintype.card ι)) : 0 ≤ v j := by
    let e := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι)) : Fin (Fintype.card ι) ≃ ι)
    have p := pos.eigenvalues_nonneg (e j)
    change 0 ≤ v (e.symm (e j)) at p; rwa [e.symm_apply_apply] at p
  have drop (j : Fin (Fintype.card ι)) (hj : j < k) : b.repr x j = 0 := by
    rw [OrthonormalBasis.repr_apply_apply]; apply inner_eigenvectorBasis_eq_zero_of_mem_span h hn hx
    intro l; apply b.inner_eq_zero; apply Fin.ne_of_val_ne; change j.val ≠ k.val + l.val; omega
  have coeff (j) : b.repr (op P x) j = (v j : ℂ) * b.repr x j :=
    h.eigenvectorBasis_apply_self_apply hn x j
  apply le_of_sq_le_sq _ (pv k)
  calc
    ‖op P x‖ ^ 2 = ∑ j, ‖b.repr (op P x) j‖ ^ 2 := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (b.sum_sq_norm_inner_right _).symm
    _ ≤ ∑ j, (v k) ^ 2 * ‖b.repr x j‖ ^ 2 := by
      apply Finset.sum_le_sum; intro j _; rw [coeff, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (pv j)]
      by_cases jk : j < k
      · simp [drop j jk]
      · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pv j)
          (h.eigenvalues_antitone hn (le_of_not_gt jk)) 2) (sq_nonneg _)
    _ = (v k) ^ 2 := by
      rw [← Finset.mul_sum]
      simp only [OrthonormalBasis.repr_apply_apply, b.sum_sq_norm_inner_right,
        h1, one_pow, mul_one]

-- Fan–Hoffman eigenvalue comparison and alignment of the two ordered eigenframes.
private lemma real_le_conj_abs (A : M ι) : ∃ U : unitaryGroup ι ℂ,
    rePart A ≤ (U : M ι) * CFC.abs A * star (U : M ι) := by
  let H := rePart A
  let P := CFC.abs A
  have hh : H.IsHermitian := (ℜ A).property
  have hp : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.abs_nonneg A)
  let hn := finrank_euclideanSpace (𝕜 := ℂ) (ι := ι)
  let h := isSymmetric_toEuclideanLin_iff.mpr hp.isHermitian
  have cmp₀ (k : Fin (Fintype.card ι)) : hh.eigenvalues₀ k ≤ hp.1.eigenvalues₀ k := by
    let S := Submodule.span ℂ (Set.range (tailFamily h hn k.isLt))
    obtain ⟨x, hx, h1, le⟩ := exists_unit_ge_of_submodule
      (isSymmetric_toEuclideanLin_iff.mpr hh) hn k.isLt S (finrank_span_tailFamily h hn k.isLt)
    have rt : rayleighForm H.toEuclideanLin x ≤ ‖op A x‖ := by
      rw [rayleigh_re]; exact (Complex.re_le_norm _).trans <| by
        simpa only [h1, mul_one] using (norm_inner_le_norm (𝕜 := ℂ) (op A x) x)
    exact le.trans (rt.trans ((norm_abs_apply A x).le.trans (tail_norm hp k x hx h1)))
  have cmp (i) : hh.eigenvalues i ≤ hp.1.eigenvalues i := cmp₀ _
  let U := hh.eigenvectorUnitary
  let V := hp.1.eigenvectorUnitary
  let DH := diagonal fun i ↦ (hh.eigenvalues i : ℂ)
  let DP := diagonal fun i ↦ (hp.1.eigenvalues i : ℂ)
  have eH : H = (U : M ι) * DH * star (U : M ι) := hh.spectral_theorem
  have eP : P = (V : M ι) * DP * star (V : M ι) := hp.1.spectral_theorem
  have le : (DP - DH).PosSemidef := by
    dsimp only [DP, DH]; rw [diagonal_sub]; apply PosSemidef.diagonal; intro i
    change (0 : ℂ) ≤ (hp.1.eigenvalues i : ℂ) - (hh.eigenvalues i : ℂ)
    rw [← Complex.ofReal_sub]; exact Complex.zero_le_real.mpr (sub_nonneg.mpr (cmp i))
  refine ⟨U * star V, ?_⟩
  let W := U * star V
  have merge : (W : M ι) * P * star (W : M ι) =
      (U : M ι) * DP * star (U : M ι) := by
    rw [eP]
    simp only [W, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, Matrix.mul_assoc,
      ← Matrix.mul_assoc (star (V : M ι)) (V : M ι), Unitary.coe_star_mul_self, Matrix.one_mul]
  change H ≤ _; rw [merge, Matrix.le_iff, eH, ← Matrix.sub_mul, ← Matrix.mul_sub]
  exact le.mul_mul_conjTranspose_same _

end ThompsonTriangle

open ThompsonTriangle in
/-- **Thompson's matrix triangle inequality for the right modulus.** For any same-size complex
square matrices $A,B$ there are unitaries $U,V$ such that
$|A+B|\preceq U|A|U^*+V|B|V^*$ in Löwner order, where $|X|=(X^*X)^{1/2}$.

Source: R. C. Thompson, *Convex and concave functions of singular values of matrix sums*,
Pacific J. Math. 66 (1976), 285–290, [DOI](https://doi.org/10.2140/pjm.1976.66.285),
[publisher PDF](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p30-s.pdf), §3, Theorem 2,
(6), p. 288, proof pp. 288–289. Thompson uses the left modulus $(XX^*)^{1/2}$; applying
his statement to the adjoints gives this convention. The eigenvalue comparison in the proof
is credited there to Fan and Hoffman. The empty-dimensional case is derived here. -/
theorem abs_add_le_unitary_conjugates (A B : Matrix ι ι ℂ) :
    ∃ U V : unitaryGroup ι ℂ, CFC.abs (A + B) ≤
      (U : Matrix ι ι ℂ) * CFC.abs A * (U : Matrix ι ι ℂ)ᴴ +
      (V : Matrix ι ι ℂ) * CFC.abs B * (V : Matrix ι ι ℂ)ᴴ := by
  obtain ⟨W, eq⟩ := polar (A + B)
  let w : M ι := star (W : M ι)
  have split : w * A + w * B = CFC.abs (A + B) := by
    rw [← Matrix.mul_add]; conv_lhs => rw [eq]
    rw [← Matrix.mul_assoc, Unitary.star_mul_self_of_mem W.2, Matrix.one_mul]
  have same (X : M ι) : CFC.abs (w * X) = CFC.abs X := by
    unfold CFC.abs; congr 1; rw [star_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star w) w,
      show star w * w = 1 by simpa only [w, star_star] using Unitary.mul_star_self_of_mem W.2,
      Matrix.one_mul]
  obtain ⟨U, hu⟩ := real_le_conj_abs (w * A)
  obtain ⟨V, hv⟩ := real_le_conj_abs (w * B)
  have realSum : rePart (w * A) + rePart (w * B) = CFC.abs (A + B) := by
    change ((ℜ (w * A) + ℜ (w * B) : selfAdjoint _) : M ι) = _
    rw [← map_add, split]
    exact congrArg Subtype.val
      (selfAdjoint.realPart_coe (x := ⟨_, (CFC.abs_nonneg _).isSelfAdjoint⟩))
  refine ⟨U, V, ?_⟩
  simpa only [← realSum, same, star_eq_conjTranspose] using add_le_add hu hv

/-- **Thompson's matrix triangle inequality for the left modulus.** For complex square matrices
$A,B$, there exist unitaries $U,V$ such that $(CC^*)^{1/2}\preceq U(AA^*)^{1/2}U^*+
V(BB^*)^{1/2}V^*$ with $C=A+B$, in Löwner order.

Source: R. C. Thompson, *Convex and concave functions of singular values of matrix sums*,
Pacific J. Math. 66 (1976), 285–290, [DOI](https://doi.org/10.2140/pjm.1976.66.285),
[publisher PDF](https://msp.org/pjm/1976/66-1/pjm-v66-n1-p30-s.pdf), §3, Theorem 2,
(6), p. 288, proof pp. 288–289. The empty-dimensional case is derived here. -/
theorem sqrt_add_mul_conjTranspose_le_unitary_conjugates (A B : Matrix ι ι ℂ) :
    ∃ U V : unitaryGroup ι ℂ, CFC.sqrt ((A + B) * (A + B)ᴴ) ≤
      (U : Matrix ι ι ℂ) * CFC.sqrt (A * Aᴴ) * (U : Matrix ι ι ℂ)ᴴ +
      (V : Matrix ι ι ℂ) * CFC.sqrt (B * Bᴴ) * (V : Matrix ι ι ℂ)ᴴ := by
  simpa only [CFC.abs, star_eq_conjTranspose, ← conjTranspose_add,
    conjTranspose_conjTranspose] using abs_add_le_unitary_conjugates Aᴴ Bᴴ

end Matrix
