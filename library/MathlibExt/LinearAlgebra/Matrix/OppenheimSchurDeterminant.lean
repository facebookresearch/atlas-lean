/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Matrix.Order
import MathlibExt.LinearAlgebra.Matrix.PosDef.DiagonalComparison
import Mathlib.Tactic.Ring

/-!
# The Oppenheim–Schur bound on the determinant of the entrywise product

For positive semidefinite inputs of positive order, subtract a scalar pivot from each first
diagonal entry so that both remainders are positive semidefinite. Their entrywise product then
differs from the original entrywise product by a single entry. Expanding the determinant reduces
the symmetric bound to the same bound for the complementary principal blocks.
-/

open Matrix Finset
open scoped ComplexOrder

namespace PairedPivots

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
private abbrev tailBlock {n : ℕ} (A : Sq (n + 1)) := A.submatrix Fin.succ Fin.succ
private abbrev spike (n : ℕ) (t : ℂ) : Sq (n + 1) := Matrix.single 0 0 t
private abbrev diagProd {n : ℕ} (A : Sq n) : ℂ := ∏ i, A i i

/- Subtracting the reciprocal inverse diagonal entry leaves a positive semidefinite matrix. -/
private theorem pivot_downdate {n : ℕ} {A : Sq (n + 1)} (hA : A.PosDef) :
    (A - spike n (A⁻¹ 0 0)⁻¹).PosSemidef := by
  let d := A⁻¹ 0 0
  have hd : 0 < d := hA.inv.diag_pos
  have ht : 0 ≤ d⁻¹ := (RCLike.inv_pos_of_pos hd).le
  have hstar : star d = d := hA.inv.isHermitian.apply 0 0
  have hspike : (spike n d⁻¹).IsHermitian := by
    change (single 0 0 d⁻¹)ᴴ = single 0 0 d⁻¹
    rw [conjTranspose_single, star_inv₀, hstar]
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.sub hspike) fun x ↦ ?_
  let u := (A⁻¹).col 0
  have hAu : A *ᵥ u = Pi.single 0 1 := by
    rw [show u = A⁻¹ *ᵥ Pi.single 0 1 from (mulVec_single_one _ _).symm, mulVec_mulVec,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hA.isUnit), one_mulVec]
  have h : star ((A *ᵥ u) ⬝ᵥ star x) * ((A *ᵥ u) ⬝ᵥ star x) ≤
      ((A *ᵥ x) ⬝ᵥ star x) * ((A *ᵥ u) ⬝ᵥ star u) := by
    simpa only [dotProduct_comm (star x), dotProduct_comm (star u)] using
      hA.star_dotProduct_mulVec_mul_le x u
  rw [hAu] at h
  simp only [single_dotProduct, one_mul, Pi.star_apply, star_star] at h
  change x 0 * star (x 0) ≤ ((A *ᵥ x) ⬝ᵥ star x) * star d at h
  rw [hstar] at h
  have hbound := mul_le_mul_of_nonneg_right h ht
  rw [mul_assoc _ d, mul_inv_cancel₀ hd.ne', mul_one] at hbound
  rw [sub_mulVec, dotProduct_sub, sub_nonneg, spike, single_mulVec_eq, dotProduct_smul,
    dotProduct_single, mul_one, Pi.star_apply, smul_eq_mul, dotProduct_comm (star x)]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hbound

/- A first-coordinate PSD downdate whose pivot factors the determinant across the tail. -/
private theorem getPivot {n : ℕ} (A : Sq (n + 1)) (hA : A.PosSemidef) :
    ∃ t : ℂ, 0 ≤ t ∧ t ≤ A 0 0 ∧ (A - spike n t).PosSemidef ∧
      A.det = t * (tailBlock A).det := by
  by_cases hdet : A.det = 0
  · refine ⟨0, le_rfl, hA.diag_nonneg, ?_, by simp [hdet]⟩
    simpa only [spike, single_zero, sub_zero] using hA
  have hpd := hA.posDef_iff_det_ne_zero.2 hdet
  let d := A⁻¹ 0 0
  have hd : 0 < d := hpd.inv.diag_pos
  have hdown := pivot_downdate hpd
  refine ⟨d⁻¹, (RCLike.inv_pos_of_pos hd).le, ?_, hdown, ?_⟩
  · have h := hdown.diag_nonneg (i := 0)
    change 0 ≤ A 0 0 - single 0 0 d⁻¹ 0 0 at h
    rwa [single_apply_same, sub_nonneg] at h
  · have hminor : d * A.det = (tailBlock A).det := (eq_div_iff hdet).mp (by
      simpa only [Fin.succAbove_zero, tailBlock] using inv_apply_self_eq_det_submatrix_div_det A 0)
    rw [← hminor, ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]

private lemma det_sub_spike {n : ℕ} (A : Sq (n + 1)) (c : ℂ) :
    (A - spike n c).det = A.det - c * (tailBlock A).det := by
  have hsucc (i : Fin n) : 0 ≠ i.succ := (Fin.succ_ne_zero i).symm
  have hminor (j : Fin (n + 1)) :
      (A - spike n c).submatrix Fin.succ j.succAbove = A.submatrix Fin.succ j.succAbove := by
    apply Matrix.ext
    intro i k
    simp [spike, Matrix.submatrix_apply, hsucc]
  rw [Matrix.det_succ_row_zero (A - spike n c), Matrix.det_succ_row_zero A,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hzero : (0 : Fin (n + 1)).succAbove = Fin.succ := funext Fin.zero_succAbove
  simp only [hminor]
  simp [spike, hsucc, hzero, tailBlock]
  ring

private lemma hadamard_sub_spikes {n : ℕ} (A B : Sq (n + 1)) (t s : ℂ) :
    (A - spike n t) ⊙ (B - spike n s) =
      A ⊙ B - spike n (t * B 0 0 + s * A 0 0 - t * s) := by
  apply Matrix.ext
  intro i j
  by_cases h : 0 = i ∧ 0 = j
  · obtain ⟨rfl, rfl⟩ := h
    simp [Matrix.hadamard_apply, spike]
    ring
  · simp [Matrix.hadamard_apply, spike, h]

/- Removing both corner spikes gives a lower bound for the Hadamard determinant,
with coefficient equal to the change in the corner product. -/
private lemma paired_step {n : ℕ} (A B : Sq (n + 1)) (t s : ℂ)
    (hA : (A - spike n t).PosSemidef) (hB : (B - spike n s).PosSemidef) :
    (t * B 0 0 + s * A 0 0 - t * s) * ((tailBlock A) ⊙ (tailBlock B)).det ≤ (A ⊙ B).det := by
  have h := (hA.hadamard hB).det_nonneg
  rw [hadamard_sub_spikes, det_sub_spike] at h
  exact sub_nonneg.mp h

private lemma det_le_diag {n : ℕ} (A : Sq n) (hA : A.PosSemidef) : A.det ≤ diagProd A := by
  have real_of_nonneg (z : ℂ) (hz : 0 ≤ z) : (z.re : ℂ) = z :=
    Complex.ext rfl (Complex.nonneg_iff.mp hz).2
  have h := Complex.real_le_real.mpr hA.det_re_le_prod_diag_re
  rw [real_of_nonneg _ hA.det_nonneg, Complex.ofReal_prod] at h
  simpa only [diagProd, fun i ↦ real_of_nonneg _ (hA.diag_nonneg (i := i))] using h

private lemma scalar_step (a b t s x y p q h g : ℂ)
    (ht : 0 ≤ t) (ht' : t ≤ a) (hs : 0 ≤ s) (hs' : s ≤ b)
    (hx : 0 ≤ x) (hxp : x ≤ p) (hy : 0 ≤ y) (hyq : y ≤ q)
    (hind : x * q + y * p ≤ h + x * y) (hcorner : (t * b + s * a - t * s) * h ≤ g) :
    (t * x) * (b * q) + (s * y) * (a * p) ≤ g + (t * x) * (s * y) := by
  let c := t * b + s * a - t * s
  have hc : 0 ≤ c := by
    rw [show c = t * b + s * (a - t) by dsimp [c]; ring]
    exact add_nonneg (mul_nonneg ht (hs.trans hs')) (mul_nonneg hs (sub_nonneg.mpr ht'))
  have h₁ := mul_nonneg (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr ht')) hx)
    (sub_nonneg.mpr hyq)
  have h₂ := mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hs')) hy)
    (sub_nonneg.mpr hxp)
  have hh := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hind) hc
  apply le_trans _ (add_le_add hcorner (le_refl ((t * x) * (s * y))))
  apply le_trans _ (add_le_add hh (le_refl ((t * x) * (s * y))))
  apply sub_nonneg.mp
  -- The two residual terms are nonnegative by the ordinary Hadamard bounds on the tails.
  have hid : c * (x * q + y * p - x * y) + (t * x) * (s * y) -
      ((t * x) * (b * q) + (s * y) * (a * p)) =
      s * (a - t) * x * (q - y) + t * (b - s) * y * (p - x) := by
    dsimp [c]
    ring
  rw [hid]
  exact add_nonneg h₁ h₂

private lemma induction_chain :
    ∀ {n : ℕ} (A B : Sq n), A.PosSemidef → B.PosSemidef →
      A.det * diagProd B + B.det * diagProd A ≤ (A ⊙ B).det + A.det * B.det := by
  intro n
  induction n with
  | zero => intro A B _ _; simp [diagProd]
  | succ n ih =>
    intro A B hA hB
    obtain ⟨t, ht, hta, hu, hdetA⟩ := getPivot A hA
    obtain ⟨s, hs, hsb, hv, hdetB⟩ := getPivot B hB
    have ha := hA.submatrix Fin.succ
    have hb := hB.submatrix Fin.succ
    have hprod (M : Sq (n + 1)) : diagProd M = M 0 0 * diagProd (tailBlock M) :=
      Fin.prod_univ_succ (fun i ↦ M i i)
    rw [hdetA, hdetB, hprod A, hprod B]
    exact scalar_step _ _ _ _ _ _ _ _ _ _ ht hta hs hsb ha.det_nonneg
      (det_le_diag _ ha) hb.det_nonneg (det_le_diag _ hb) (ih _ _ ha hb) (paired_step A B t s hu hv)

end PairedPivots

open PairedPivots in
/-- **The Oppenheim–Schur determinant inequality.** Let $A,B$ be complex Hermitian positive
semidefinite matrices of the same order. If $A\circ B$ denotes their entrywise product, then
$\det(A)\prod_i B_{ii}+\det(B)\prod_i A_{ii}\le\det(A\circ B)+\det(AB)$, where $AB$ is the
ordinary matrix product. Neither input needs to be invertible.

Source: Y. Li and L. Feng, *An Oppenheim type determinantal inequality for the Khatri-Rao
product*, Operators and Matrices 15 (2021), no. 2, 693–701
([DOI](https://doi.org/10.7153/oam-2021-15-47)),
state this as [Eq. (4), p. 2, arXiv:2003.04522v1](https://arxiv.org/pdf/2003.04522v1#page=2)
and refer to Styan [16], Theorem 3.7 (not read; unverified). Arbitrary finite labels and
order zero are derived here. -/
public theorem Matrix.PosSemidef.oppenheim_schur_det_hadamard {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    A.det * (∏ i, B i i) + B.det * (∏ i, A i i) ≤ (A ⊙ B).det + (A * B).det := by
  let e := (Fintype.equivFin ι).symm
  let A' := A.submatrix e e
  let B' := B.submatrix e e
  have h := induction_chain A' B' (hA.submatrix e) (hB.submatrix e)
  have hd (M : Matrix ι ι ℂ) : diagProd (M.submatrix e e) = ∏ i, M i i :=
    e.prod_comp (fun i ↦ M i i)
  have hA' : A'.det = A.det := det_submatrix_equiv_self e A
  have hB' : B'.det = B.det := det_submatrix_equiv_self e B
  have hH : (A' ⊙ B').det = (A ⊙ B).det := det_submatrix_equiv_self e (A ⊙ B)
  rw [hd B, hd A, hA', hB', hH] at h
  simpa only [det_mul] using h
