/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Fin.Rev

/-!
# Ordered singular values of an inverse matrix
-/

@[expose] public section

open Module Polynomial

namespace Matrix

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

-- A full eigenbasis, not necessarily orthonormal, accounts for every algebraic multiplicity.
private theorem eigenvalues_eq_of_antitone_basis {n : ℕ} {H : E →ₗ[𝕜] E} (hH : H.IsSymmetric)
    (hn : finrank 𝕜 E = n) (b : Basis (Fin n) 𝕜 E) (d : Fin n → ℝ) (hd : Antitone d)
    (hb : ∀ i, H (b i) = (d i : 𝕜) • b i) : hH.eigenvalues hn = d := by
  have hm : H.toMatrix b b = diagonal (fun i => (d i : 𝕜)) := by
    ext i j
    by_cases h : i = j <;> simp [LinearMap.toMatrix_apply, hb, h, RCLike.real_smul_eq_coe_mul]
  have hr : H.charpoly.roots = Multiset.map (fun i => (d i : 𝕜)) Finset.univ.val := by
    rw [← H.charpoly_toMatrix b, hm, charpoly_diagonal, Polynomial.roots_prod _ _
      (by simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have heq := congrArg (Multiset.map RCLike.re)
    ((hH.roots_charpoly_eq_eigenvalues hn).symm.trans hr)
  simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
    RCLike.ofReal_re] at heq
  exact List.ofFn_inj.mp ((Multiset.coe_eq_coe.mp heq).eq_of_sortedGE
    (hH.eigenvalues_antitone hn).sortedGE_ofFn hd.sortedGE_ofFn)

private theorem inverse_singularValues {n : ℕ} (e : E ≃ₗ[𝕜] E) (hn : finrank 𝕜 E = n) (i : Fin n) :
    e.symm.toLinearMap.singularValues i = (e.toLinearMap.singularValues i.rev)⁻¹ := by
  let T := e.toLinearMap
  let S := e.symm.toLinearMap
  let hG := T.isSymmetric_adjoint_comp_self
  let hH := S.isSymmetric_adjoint_comp_self
  let μ := hG.eigenvalues hn
  have hpos (k : Fin n) : 0 < μ k := by
    rw [show μ k = T.singularValues k ^ 2 from (T.sq_singularValues_fin hn k).symm]
    exact sq_pos_of_pos ((T.injective_iff_forall_lt_finrank_singularValues_pos.mp e.injective)
      k (hn ▸ k.isLt))
  -- For an original Gram eigenvector v, e(v) is an eigenvector of the inverse Gram operator.
  -- Order these transported vectors backwards so their reciprocal eigenvalues decrease.
  let b := (hG.eigenvectorBasis hn).toBasis
  let c := (b.map e).reindex Fin.revPerm
  let d (k : Fin n) := (μ k.rev)⁻¹
  have hc (k : Fin n) : c k = e (b k.rev) := by simp [c]
  have hTS : T ∘ₗ S = LinearMap.id := LinearMap.ext e.apply_symm_apply
  have had : S.adjoint ∘ₗ T.adjoint = LinearMap.id := by rw [← LinearMap.adjoint_comp, hTS]; simp
  have heig (k : Fin n) : (S.adjoint ∘ₗ S) (c k) = (d k : 𝕜) • c k := by
    let j := k.rev
    have ha := hG.apply_eigenvectorBasis hn j
    change T.adjoint (e (b j)) = (μ j : 𝕜) • b j at ha
    have h := congrArg S.adjoint ha
    have hcancel : S.adjoint (T.adjoint (e (b j))) = e (b j) := DFunLike.congr_fun had _
    rw [hcancel, map_smul] at h
    have hne : (μ j : 𝕜) ≠ 0 := by exact_mod_cast (hpos j).ne'
    rw [hc]
    change S.adjoint (e.symm (e (b j))) = (↑(μ j)⁻¹ : 𝕜) • e (b j)
    rw [e.symm_apply_apply, h, RCLike.ofReal_inv, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hanti : Antitone d := fun k l hkl => (inv_le_inv₀ (hpos l.rev) (hpos k.rev)).mpr
    (hG.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hkl))
  have hμ := congrFun (eigenvalues_eq_of_antitone_basis hH hn c d hanti heig) i
  rw [S.singularValues_fin hn, T.singularValues_fin hn, hμ]
  exact Real.sqrt_inv _

/-- **Singular values of the inverse in decreasing order.** For an invertible real or complex
square matrix $A$ of size $n$, the singular value of $A^{-1}$ at zero-based index $i<n$ is
$1/s_{n-1-i}(A)$, where $s_k(A)$ is the singular value of $A$ at zero-based index $k$
in nonincreasing order, counting multiplicity.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer (2024),
§7E, Exercise 10, p. 279 (https://linear.axler.net/LADR4e.pdf#page=293), for the reversed
reciprocal list of singular values of an invertible linear map. The zero-based index and
arbitrary finite matrix labels are derived here.
See also S. Treil, *Linear Algebra Done Wrong* (2017), Chapter 6, §3. -/
theorem singularValues_inv_fin {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜)
    (h : IsUnit A.det) (i : Fin (Fintype.card n)) :
    A⁻¹.toEuclideanLin.singularValues i = (A.toEuclideanLin.singularValues i.rev)⁻¹ := by
  let b := (EuclideanSpace.basisFun n 𝕜).toBasis
  let e := Matrix.toLinOfInv b b (A.mul_nonsing_inv h) (A.nonsing_inv_mul h)
  exact inverse_singularValues e finrank_euclideanSpace i

end Matrix
