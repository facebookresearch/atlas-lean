/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.NumericalRange
public import MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorff
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import MathlibExt.LinearAlgebra.Matrix.Factorizations.Schur
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The elliptical range theorem

In a Schur basis, a nonzero vector is proportional either to $(0,1)$ or to $(1,w)$. The
quadratic equation for its numerical value can be solved precisely when the sum of distances
to the two eigenvalues obeys the focal inequality. This gives the whole closed region, not
just its boundary. The matrix and operator definitions place the operator in opposite slots of
the inner product; their foci are correspondingly complex conjugates.
-/

open scoped InnerProductSpace ComplexConjugate Matrix.Norms.Frobenius
open Polynomial

namespace Matrix
namespace EllipticalRange

private abbrev M := Matrix (Fin 2) (Fin 2) ℂ
private abbrev E := EuclideanSpace ℂ (Fin 2)

private lemma focal_identity (u v c : ℂ) (t : ℝ) :
    ‖u + (t : ℂ) * v‖ ^ 2 - t * ‖c‖ ^ 2 = (‖u‖ - t * ‖v‖) ^ 2 +
    t * ((‖u‖ + ‖v‖) ^ 2 - ‖u - v‖ ^ 2 - ‖c‖ ^ 2) := by
  have hn : ‖u + (t : ℂ) * v‖ ^ 2 = ‖u‖ ^ 2 + t ^ 2 * ‖v‖ ^ 2 + 2 * t * (u * conj v).re := by
    rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal,
      map_mul, Complex.conj_ofReal, ← mul_assoc, mul_comm u (t : ℂ), mul_assoc]
    rw [mul_assoc (t : ℂ) u, Complex.re_ofReal_mul, ← Complex.sq_norm, ← Complex.sq_norm]; ring
  have hs : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (u * conj v).re := by
    simp only [Complex.sq_norm, Complex.normSq_sub]
  rw [hn, hs]; ring

private lemma focal_iff (u v c : ℂ) :
    (v = 0 ∨ ∃ w : ℂ, u + (‖w‖ ^ 2 : ℝ) • v = c * w) ↔
    (‖u‖ + ‖v‖) ^ 2 ≤ ‖u - v‖ ^ 2 + ‖c‖ ^ 2 := by
  let F (t : ℝ) := ‖u + (t : ℂ) * v‖ ^ 2 - t * ‖c‖ ^ 2
  constructor
  · rintro (rfl | ⟨w, hw⟩)
    · simp
    · change u + ((‖w‖ ^ 2 : ℝ) : ℂ) * v = _ at hw
      by_cases h : w = 0
      · subst w; simp at hw; simp [hw]
      have he := focal_identity u v c (‖w‖ ^ 2)
      rw [hw, norm_mul, mul_pow] at he
      have hp : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h)
      by_contra! hh
      have hgap : 0 < (‖u‖ + ‖v‖) ^ 2 - ‖u - v‖ ^ 2 - ‖c‖ ^ 2 := by linarith
      nlinarith [sq_nonneg (‖u‖ - ‖w‖ ^ 2 * ‖v‖), mul_pos hp hgap]
  · intro hh; by_cases hv : v = 0
    · exact Or.inl hv
    right
    -- The first square in the focal identity vanishes at this endpoint.
    let s := ‖u‖ / ‖v‖
    have hs : 0 ≤ s := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have hF0 : 0 ≤ F 0 := by simp [F]
    have hFs : F s ≤ 0 := by
      rw [show F s = _ from focal_identity u v c s,
        show s * ‖v‖ = ‖u‖ from div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv), sub_self,
        zero_pow (by decide : 2 ≠ 0), zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos hs (by linarith)
    have hcont : Continuous F := by dsimp [F]; fun_prop
    obtain ⟨t, ht, hroot⟩ := intermediate_value_Icc' hs hcont.continuousOn ⟨hFs, hF0⟩
    have hsq : ‖u + (t : ℂ) * v‖ ^ 2 = t * ‖c‖ ^ 2 := sub_eq_zero.mp hroot
    by_cases hc : c = 0
    · subst c; have hzero : u + (t : ℂ) * v = 0 := by simpa using hsq
      refine ⟨(Real.sqrt t : ℂ), ?_⟩
      simpa [Real.sqrt_nonneg, Real.sq_sqrt ht.1] using hzero
    · let w := (u + (t : ℂ) * v) / c
      have hw : ‖w‖ ^ 2 = t := by
        rw [show ‖w‖ = _ from norm_div _ _, div_pow, hsq,
          mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hc))]
      refine ⟨w, ?_⟩; rw [hw]; change u + (t : ℂ) * v = c * ((u + (t : ℂ) * v) / c); field_simp

private lemma homogeneous_iff (A : M) (z : ℂ) : z ∈ MetaMathlibExt.numericalRange A ↔
    ∃ x : E, x ≠ 0 ∧ inner ℂ x (A.toEuclideanLin x) = z * inner ℂ x x := by
  constructor
  · rintro ⟨x, hx, rfl⟩; refine ⟨x, norm_ne_zero_iff.mp (hx ▸ one_ne_zero), ?_⟩
    simp [inner_self_eq_norm_sq_to_K, hx]
  · rintro ⟨x, hx, h⟩
    let r : ℂ := (‖x‖ : ℂ)⁻¹
    have h1 : ‖r • x‖ = 1 := by simp [r, norm_smul, hx]
    refine ⟨r • x, h1, ?_⟩
    have scale : inner ℂ (r • x) (A.toEuclideanLin (r • x)) = z * inner ℂ (r • x) (r • x) := by
      rw [map_smul, inner_smul_left, inner_smul_right, h, inner_smul_left, inner_smul_right]; ring
    simpa [inner_self_eq_norm_sq_to_K, h1] using scale.symm

private lemma triangular_range (a b c z : ℂ) : z ∈ MetaMathlibExt.numericalRange (!![a, c; 0, b]) ↔
    z - b = 0 ∨ ∃ w : ℂ, z - a + (‖w‖ ^ 2 : ℝ) • (z - b) = c * w := by
  let T : M := !![a, c; 0, b]
  let v (l r : ℂ) : E := WithLp.toLp 2 ![l, r]
  let F (x : E) := inner ℂ x (T.toEuclideanLin x) - z * inner ℂ x x
  have scale (d : ℂ) (x : E) : F (d • x) = (conj d * d) * F x := by
    simp only [F, map_smul, inner_smul_left, inner_smul_right]; ring
  have raw (l r : ℂ) : F (v l r) = (a * l + c * r) * conj l + b * r * conj r -
      z * (l * conj l + r * conj r) := by
    change (T *ᵥ ![l, r]) ⬝ᵥ star (![l, r] : Fin 2 → ℂ) -
      z * (![l, r] ⬝ᵥ star (![l, r] : Fin 2 → ℂ)) = _
    simp [T, dotProduct, mulVec, Fin.sum_univ_two]
  have rhs (w : ℂ) : F (v 1 w) = 0 ↔ z - a + (‖w‖ ^ 2 : ℝ) • (z - b) = c * w := by
    rw [raw]; simp only [map_one, mul_one, Complex.sq_norm, Complex.real_smul,
      Complex.normSq_eq_conj_mul_self]; constructor <;> intro he <;> linear_combination -he
  have first : F (v 0 1) = 0 ↔ z - b = 0 := by rw [raw]; simp [sub_eq_zero, eq_comm]
  change z ∈ MetaMathlibExt.numericalRange T ↔ _
  rw [homogeneous_iff]; constructor
  · rintro ⟨x, hx, he⟩
    have hz : F x = 0 := sub_eq_zero.mpr he
    by_cases h0 : x 0 = 0
    · left; apply first.mp
      have h1 : x 1 ≠ 0 := fun h1 => hx (by ext i; fin_cases i <;> assumption)
      have hv : x = x 1 • v 0 1 := by ext i; fin_cases i <;> simp [v, h0]
      rw [hv, scale] at hz
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by simpa using h1) h1)
    · right; refine ⟨x 1 / x 0, (rhs _).mp ?_⟩
      have hv : x = x 0 • v 1 (x 1 / x 0) := by ext i; fin_cases i <;> simp [v]; field_simp
      conv at hz => lhs; rw [hv, scale]
      exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by simpa using h0) h0)
  · rintro (h | ⟨w, h⟩)
    · refine ⟨v 0 1, ?_, sub_eq_zero.mp (first.mpr h)⟩
      intro hh; have he := congrArg (fun x : E => x 1) hh; simp [v] at he
    · refine ⟨v 1 w, ?_, sub_eq_zero.mp ((rhs _).mpr h)⟩
      intro hh; have he := congrArg (fun x : E => x 0) hh; simp [v] at he

private lemma rotate_range (A T : M) (U : unitaryGroup (Fin 2) ℂ) (h : A = U.val * T * star U.val) :
    MetaMathlibExt.numericalRange A = MetaMathlibExt.numericalRange T := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)
  have hU := mem_unitaryGroup_iff'.mp U.2
  have hU' := mem_unitaryGroup_iff.mp U.2
  let u : unitary (E →L[ℂ] E) := ⟨L U.val, by
    constructor
    · rw [← map_star, ← map_mul, hU, map_one]
    · rw [← map_star, ← map_mul, hU', map_one]⟩
  let e := Unitary.linearIsometryEquiv u
  have trans (x : E) : L A (e x) = e (L T x) := by
    change L A (L U.val x) = L U.val (L T x)
    have hh : A * U.val = U.val * T := by rw [h, mul_assoc, hU, mul_one]
    exact DFunLike.congr_fun ((map_mul L A U.val).symm.trans
      ((congrArg L hh).trans (map_mul L U.val T))) x
  ext z
  change (∃ x : E, ‖x‖ = 1 ∧ z = inner ℂ x (L A x)) ↔ ∃ x : E, ‖x‖ = 1 ∧ z = inner ℂ x (L T x)
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := e.surjective x
    exact ⟨y, (e.norm_map y).symm.trans hx, by rw [trans, e.inner_map_map]⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨e y, (e.norm_map y).trans hy, by rw [trans, e.inner_map_map]⟩

private lemma frob_trace (A : M) : (star A * A).trace = ↑(‖A‖ ^ 2) := by
  have hg (i : Fin 2) : (star A * A) i i = ↑(∑ j, Complex.normSq (A j i)) := by
    simp [Matrix.mul_apply, Matrix.star_apply, Complex.normSq_eq_conj_mul_self]
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Complex.sq_norm, Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)), trace, diag_apply, hg,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]

private lemma data_of_schur (A T : M) (U : unitaryGroup (Fin 2) ℂ)
    (ht : T.IsUpperTriangular) (h : A = U.val * T * star U.val) :
    A.charpoly = (X - C (T 0 0)) * (X - C (T 1 1)) ∧
    ‖A‖ ^ 2 = ‖T 0 0‖ ^ 2 + ‖T 1 1‖ ^ 2 + ‖T 0 1‖ ^ 2 := by
  have hU := mem_unitaryGroup_iff'.mp U.2
  constructor
  · rw [h, charpoly_mul_comm, ← mul_assoc (star U.val) U.val, hU, one_mul,
      T.charpoly_of_isUpperTriangular ht, Fin.prod_univ_two]
  · have he : ‖A‖ ^ 2 = ‖T‖ ^ 2 := by
      apply Complex.ofReal_injective; rw [← frob_trace, ← frob_trace, h]
      have hG : star (U.val * T * star U.val) * (U.val * T * star U.val) =
          U.val * (star T * T) * star U.val := by
        simp only [star_mul, star_star, mul_assoc]
        rw [← mul_assoc (star U.val) U.val, hU, one_mul]
      rw [hG, trace_mul_cycle, hU, one_mul]
    rw [he, frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [Real.rpow_ofNat, Fin.sum_univ_two, ht (show (0 : Fin 2) < 1 by decide), norm_zero,
      zero_pow (by decide : 2 ≠ 0), zero_add]
    rw [Real.sq_sqrt (by positivity)]; ring

private lemma roots_two (a b u v : ℂ) (h : (X - C a) * (X - C b) = (X - C u) * (X - C v)) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  have ha := congrArg (Polynomial.eval a) h
  simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, eq_comm (a := (0 : ℂ)),
    mul_eq_zero, sub_eq_zero] at ha
  rcases ha with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    have hb := congrArg (Polynomial.eval b) (mul_left_cancel₀ (X_sub_C_ne_zero _) h)
    simpa [sub_eq_zero, eq_comm] using hb
  · right; refine ⟨?_, rfl⟩
    rw [mul_comm (X - C u)] at h
    have hb := congrArg (Polynomial.eval b) (mul_left_cancel₀ (X_sub_C_ne_zero _) h)
    simpa [sub_eq_zero, eq_comm] using hb

end EllipticalRange

open EllipticalRange in
/-- **Elliptical range theorem for a complex two-by-two matrix.** Write $a,b$ for the eigenvalues
of $A$, with multiplicity, and put $m=\sqrt{\|A\|_F^2-|a|^2-|b|^2}$. With numerical values
$x^*Ax$ for unit vectors $x$, the numerical range is the entire closed ellipse with foci $a,b$
and full minor-axis length $m$. Its focal inequality also describes the segment when $m=0$ and
the closed disk of radius $m/2$ when the foci coincide.

Source: P. Paparella, L. J. Ramirez and Y.-F. Wang, *A Proof of the Elliptical Range Theorem via
Kippenhahn's Theorem*, Missouri J. Math. Sci. 33 (2021), 181–185
(https://doi.org/10.35834/2021/3302181), read in arXiv:1807.04268v3, Theorem 1.1, p. 1, with
the degenerate cases on p. 3 (https://arxiv.org/pdf/1807.04268v3). The squared focal inequality
is derived here from that geometric formulation. -/
public theorem numericalRange_fin_two_eq_ellipse (A : Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ)
    (h : A.charpoly = (X - C a) * (X - C b)) :
    let m := Real.sqrt (‖A‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2)
    MetaMathlibExt.numericalRange A = {z : ℂ | (‖z - a‖ + ‖z - b‖) ^ 2 ≤ ‖a - b‖ ^ 2 + m ^ 2} := by
  intro m
  obtain ⟨U, T, ht, he⟩ := A.exists_unitaryGroup_isUpperTriangular
  obtain ⟨hp, hn⟩ := data_of_schur A T U ht he
  rw [rotate_range A T U he]; ext z
  have mat : T = !![T 0 0, T 0 1; 0, T 1 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ht (show (0 : Fin 2) < 1 by decide)]
  conv_lhs => rw [mat, triangular_range, focal_iff]
  rw [show (z - T 0 0) - (z - T 1 1) = T 1 1 - T 0 0 by abel]
  simp only [Set.mem_ofPred_eq]
  rcases roots_two a b (T 0 0) (T 1 1) (h.symm.trans hp) with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hm : m ^ 2 = ‖T 0 1‖ ^ 2 := by
      dsimp [m]; rw [hn, hu, hv, Real.sq_sqrt (by nlinarith [sq_nonneg ‖T 0 1‖])]; ring
    rw [hm, hu, hv, norm_sub_rev b a]
  · have hm : m ^ 2 = ‖T 0 1‖ ^ 2 := by
      dsimp [m]; rw [hn, hu, hv, Real.sq_sqrt (by nlinarith [sq_nonneg ‖T 0 1‖])]; ring
    rw [hm, hu, hv, add_comm ‖z-b‖ ‖z-a‖]

open MathlibExt.Analysis.InnerProductSpace.ToeplitzHausdorffWanted in
/-- **Elliptical range theorem with the operator inner-product convention.** For a complex
$2\times2$ matrix $A$ with eigenvalues $a,b$, the values $\langle Ax,x\rangle$ on unit vectors,
with the inner product conjugate-linear in the first slot, fill the closed ellipse with foci
$\bar a,\bar b$ and full minor-axis length $\sqrt{\|A\|_F^2-|a|^2-|b|^2}$.

Source: P. Paparella, L. J. Ramirez and Y.-F. Wang, *A Proof of the Elliptical Range Theorem via
Kippenhahn's Theorem*, Missouri J. Math. Sci. 33 (2021), 181–185
(https://doi.org/10.35834/2021/3302181), read in arXiv:1807.04268v3, Theorem 1.1, p. 1
(https://arxiv.org/pdf/1807.04268v3), for the convention $x^*Ax$. The conjugated foci for
$\langle Ax,x\rangle$ are derived here. -/
public theorem numericalRange_toEuclideanCLM_fin_two_eq_ellipse (A : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ℂ) (h : A.charpoly = (X - C a) * (X - C b)) :
    let m := Real.sqrt (‖A‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2)
    numericalRange (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) A) =
      {z : ℂ | (‖z - conj a‖ + ‖z - conj b‖) ^ 2 ≤ ‖a - b‖ ^ 2 + m ^ 2} := by
  intro m; ext z
  have bridge : z ∈ numericalRange (toEuclideanCLM (𝕜 := ℂ) (n := Fin 2) A) ↔
      conj z ∈ MetaMathlibExt.numericalRange A := by
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, inner_conj_symm _ _⟩
    · rintro ⟨x, hx, he⟩; refine ⟨x, hx, ?_⟩
      have hh := congrArg conj he
      change inner ℂ (A.toEuclideanLin x) x = z
      simpa only [inner_conj_symm, starRingEnd_self_apply] using hh.symm
  have hn (v : ℂ) : ‖conj z - v‖ = ‖z - conj v‖ := by
    rw [← Complex.norm_conj (z - conj v), map_sub, starRingEnd_self_apply]
  rw [bridge, numericalRange_fin_two_eq_ellipse A a b h]
  simp only [Set.mem_ofPred_eq, hn, m]

end Matrix
