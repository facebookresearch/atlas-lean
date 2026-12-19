/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.InnerProductSpace.FiniteFrame
public import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Order

/-!
# Tight duals with a prescribed frame bound

The excess of a finite frame is the dimension of the kernel of its synthesis map. It limits the
rank of the positive correction to the canonical dual frame operator.

## Main results

* `MathlibExt.Analysis.InnerProductSpace.FiniteFrame.exists_tight_dual_iff`: existence of a dual
  with a given tight bound in terms of positivity and rank.
-/

public section

open Module LinearMap
open scoped InnerProductSpace ComplexOrder MatrixOrder

namespace MathlibExt.Analysis.InnerProductSpace.FiniteFrame

variable {K E H : Type*} [RCLike K] [NormedAddCommGroup E] [InnerProductSpace K E]
  [NormedAddCommGroup H] [InnerProductSpace K H] [FiniteDimensional K E] [FiniteDimensional K H]

-- A positive defect factors through any Hilbert space large enough for its range.
private theorem factor_defect (D : E →ₗ[K] E) (hp : D.IsPositive)
    (hr : finrank K D.range ≤ finrank K H) : ∃ V : E →ₗ[K] H, D = V.adjoint ∘ₗ V := by
  classical
  let b := stdOrthonormalBasis K E
  let M := LinearMap.toMatrixOrthonormal b
  have hh : (M D).PosSemidef := (LinearMap.posSemidef_toMatrix_iff b).mpr hp
  obtain ⟨u, hu⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh.nonneg
  let U := M.symm u
  have hU : D = U.adjoint ∘ₗ U := by
    apply M.injective
    change M D = M (star U * U)
    simpa only [U, map_mul, map_star, M.apply_symm_apply] using hu
  rw [hU, LinearMap.range_adjoint_comp_self, LinearMap.finrank_range_adjoint] at hr
  let v := LinearIsometry.piLpExtendByZero 2 K K (Fin.castLEEmb hr)
  let L := (stdOrthonormalBasis K H).repr.symm.toLinearIsometry.comp
    (v.comp (stdOrthonormalBasis K U.range).repr.toLinearIsometry)
  refine ⟨L.toLinearMap ∘ₗ U.rangeRestrict, ?_⟩
  ext x
  apply ext_inner_right K; intro y
  simp only [hU, LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearIsometry.coe_toLinearMap,
    L.inner_map_map]; rfl

-- The right inverses of the synthesis map differ from its canonical right inverse by a map
-- into its kernel. The two parts have orthogonal ranges, so their Gram operators add.
private theorem right_inverse_gram (T : H →ₗ[K] E) (Q C : E →ₗ[K] E) (hQ : Q.adjoint = Q)
    (hinv : T ∘ₗ (T.adjoint ∘ₗ Q) = LinearMap.id) :
    (∃ R : E →ₗ[K] H, T ∘ₗ R = LinearMap.id ∧ R.adjoint ∘ₗ R = C) ↔
    (C - Q).IsPositive ∧ finrank K (C - Q).range ≤ finrank K T.ker := by
  let L := T.adjoint ∘ₗ Q
  have hL : L.adjoint = Q ∘ₗ T := by simp [L, hQ]
  have hgram (Y : E →ₗ[K] H) (hy : T ∘ₗ Y = 0) :
      (L + Y).adjoint ∘ₗ (L + Y) = Q + Y.adjoint ∘ₗ Y := by
    have hly : L.adjoint ∘ₗ Y = 0 := by rw [hL, comp_assoc, hy, comp_zero]
    have hyl : Y.adjoint ∘ₗ L = 0 := by simpa using congrArg LinearMap.adjoint hly
    have hll : L.adjoint ∘ₗ L = Q := by rw [hL, comp_assoc, hinv, comp_id]
    simp only [map_add, add_comp, comp_add, hll, hly, hyl, zero_add, add_zero]
  constructor
  · rintro ⟨R, hR, hC⟩
    let Y := R - L
    have hy : T ∘ₗ Y = 0 := by rw [show T ∘ₗ Y = _ from comp_sub _ _ _, hR, hinv, sub_self]
    have h := hgram Y hy
    rw [show L + Y = R from add_sub_cancel _ _, hC] at h
    have he : C - Q = Y.adjoint ∘ₗ Y := by rw [h, add_sub_cancel_left]
    rw [he, range_adjoint_comp_self, finrank_range_adjoint]
    exact ⟨Y.isPositive_adjoint_comp_self, Submodule.finrank_mono (range_le_ker_iff.mpr hy)⟩
  · rintro ⟨hp, hr⟩
    obtain ⟨Z, hz⟩ := factor_defect (H := T.ker) _ hp hr
    let Y := T.ker.subtype ∘ₗ Z
    have hy : T ∘ₗ Y = 0 := by ext x; exact (Z x).property
    have hYY : Y.adjoint ∘ₗ Y = Z.adjoint ∘ₗ Z := by
      ext x; apply ext_inner_right K; intro y
      simp only [comp_apply, adjoint_inner_left]; rfl
    refine ⟨L + Y, by rw [comp_add, hinv, hy, add_zero], ?_⟩
    rw [hgram Y hy, hYY, ← hz]; abel

/-- **Tight dual frames with prescribed bound.** A finite frame of $m$ vectors in a real or
complex Hilbert space of dimension $d$, with frame operator $S$, has a dual frame with prescribed
tight bound $c>0$ if and only if $cI-S^{-1}$ is positive semidefinite and has rank at most $m-d$.

Source: P. G. Massey, M. A. Ruiz and D. Stojanoff, *Optimal dual frames and frame completions for
majorization*, Appl. Comput. Harmon. Anal. 34 (2013), 201–223,
[DOI](https://doi.org/10.1016/j.acha.2012.03.011), Proposition 3.5, (7), p. 206, and Remark 4.13,
p. 213; read in [arXiv:1108.4412v2](https://arxiv.org/pdf/1108.4412v2), Proposition 3.5, (7),
p. 8, and Remark 4.13, p. 17. The proposition describes all dual frame operators on $\mathbb C^d$;
the remark discusses tight duals. The prescribed scalar criterion is the specialization to $cI$.
The real and zero-dimensional cases are derived here. -/
theorem exists_tight_dual_iff {ι : Type*} [Fintype ι] [CompleteSpace E] {f : ι → E}
    {A B c : ℝ} (hf : IsFrame (𝕜 := K) f A B) (hc : 0 < c) :
    (∃ g : ι → E, IsFrame (𝕜 := K) g c c ∧ ∀ x, ∑ i, inner K (g i) x • f i = x) ↔
    let D := (c : K) • (LinearMap.id : E →ₗ[K] E) - (frameOperatorInv hf).toLinearMap
    D.IsPositive ∧ finrank K D.range ≤ Fintype.card ι - finrank K E := by
  classical
  let b := EuclideanSpace.basisFun ι K
  let syn := b.toBasis.constr K (M' := E)
  have hcol (g : ι → E) (i) : syn g (b i) = g i := b.toBasis.constr_basis K g i
  have hs (g : ι → E) (v : EuclideanSpace K ι) : syn g v = ∑ i, v i • g i := by
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, hcol, EuclideanSpace.basisFun_repr, b]
  have ha (g : ι → E) (x : E) (i) : (syn g).adjoint x i = inner K (g i) x := by
    rw [← EuclideanSpace.basisFun_inner, adjoint_inner_right, ← hcol g i]
  have hS (g : ι → E) : syn g ∘ₗ (syn g).adjoint = (frameOperator (𝕜 := K) g).toLinearMap := by
    ext x; rw [comp_apply, hs, ContinuousLinearMap.coe_coe, frameOperator_apply]; simp only [ha]
  let Q := (frameOperatorInv hf).toLinearMap
  let C := (c : K) • (LinearMap.id : E →ₗ[K] E)
  have hQ : Q.adjoint = Q := by
    dsimp only [Q]
    rw [ContinuousLinearMap.adjoint_toLinearMap, ← ContinuousLinearMap.star_eq_adjoint,
      (isSelfAdjoint_frameOperatorInv hf).star_eq]
  have hi : syn f ∘ₗ ((syn f).adjoint ∘ₗ Q) = LinearMap.id := by
    rw [← comp_assoc, hS]; exact congrArg ContinuousLinearMap.toLinearMap
      (frameOperator_comp_frameOperatorInv hf)
  have hrange : (syn f).range = ⊤ := range_eq_top.mpr fun x ↦
    ⟨((syn f).adjoint ∘ₗ Q) x, LinearMap.congr_fun hi x⟩
  have hdim := (syn f).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, finrank_euclideanSpace] at hdim
  have hk : finrank K (syn f).ker = Fintype.card ι - finrank K E := by omega
  rw [← hk, ← right_inverse_gram (syn f) Q C hQ hi]
  constructor
  · rintro ⟨g, hg, hgf⟩
    refine ⟨(syn g).adjoint, ?_, ?_⟩
    · ext x
      change syn f ((syn g).adjoint x) = x
      simpa only [hs, ha] using hgf x
    · rw [adjoint_adjoint, hS, frameOperator_eq_smul_one_of_isTightFrame hg]; rfl
  · rintro ⟨R, hR, hC⟩
    let g := syn.symm R.adjoint
    have hsg : syn g = R.adjoint := syn.apply_symm_apply _
    have hsg' : (syn g).adjoint = R := by rw [hsg, adjoint_adjoint]
    refine ⟨g, ⟨hc, hc, fun x ↦ ?_⟩, fun x ↦ ?_⟩
    · have e := re_inner_frameOperator_apply_self (𝕜 := K) g x
      have hOp := hS g
      rw [hsg', hsg, hC] at hOp
      have he : frameOperator (𝕜 := K) g x = (c : K) • x := (LinearMap.congr_fun hOp x).symm
      rw [he, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq] at e
      exact ⟨e.le, e.ge⟩
    · have h : syn f (R x) = x := LinearMap.congr_fun hR x
      simpa only [← ha, hsg', ← hs] using h

end MathlibExt.Analysis.InnerProductSpace.FiniteFrame
