/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.Interval.Set.Infinite
import MathlibExt.LinearAlgebra.Triangularization

/-! # Approximation in operator norm by operators with simple spectrum -/

open Module Matrix LinearMap Polynomial Set
open MathlibExt.LinearAlgebra.TriangularizationWanted

namespace Module.End

-- Distinct slopes give at most one forbidden parameter for each pair of diagonal entries.
private theorem exists_separating_parameter {ι : Type*} [Finite ι] (a c : ι → ℂ)
    (hc : Function.Injective c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Ioo 0 δ, Function.Injective (fun i => a i + (t : ℂ) * c i) := by
  let bad (ij : ι × ι) : ℝ := ((a ij.2 - a ij.1) / (c ij.1 - c ij.2)).re
  obtain ⟨t, ht, hfree⟩ := (Ioo_infinite hδ).exists_notMem_finite (finite_range bad)
  refine ⟨t, ht, fun i j hij => ?_⟩
  by_contra hne
  apply hfree
  refine ⟨(i, j), ?_⟩
  have he : (t : ℂ) = (a j - a i) / (c i - c j) := by
    apply (eq_div_iff (sub_ne_zero.mpr (hc.ne hne))).mpr
    linear_combination hij
  exact (congrArg Complex.re he).symm

/-- **Complex operators with an eigenbasis of distinct eigenvalues are arbitrarily close.**
Given an endomorphism $T$ of a nonzero finite-dimensional complex normed space and $\varepsilon>0$,
there is an endomorphism $S$ with $0<\|T-S\|_{\mathrm{op}}<\varepsilon$ and a basis of
$S$-eigenvectors whose eigenvalues are pairwise distinct.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7F, Exercise 11, p. 294](https://linear.axler.net/LADR4e.pdf#page=308), for a diagonalizable
approximant on a nonzero complex inner product space (chapter assumptions, p. 227). The extension
to arbitrary norms and the distinct-eigenvalue conclusion are derived here. -/
public theorem exists_simple_spectrum_approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : End ℂ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : End ℂ E, 0 < ‖LinearMap.toContinuousLinearMap (T - S)‖ ∧
      ‖LinearMap.toContinuousLinearMap (T - S)‖ < ε ∧
      ∃ (v : Basis (Fin (finrank ℂ E)) ℂ E) (μ : Fin (finrank ℂ E) → ℂ),
        Function.Injective μ ∧ ∀ i, S.HasEigenvector (μ i) (v i) := by
  classical
  let n := finrank ℂ E
  obtain ⟨b, hb⟩ := exists_basis_upperTriangular_toMatrix (ι := Fin n) T
    (IsAlgClosed.splits _) (by simp [n])
  let A := toMatrix b b T
  let c (i : Fin n) : ℂ := (i.val : ℂ) + 1
  have hc : Function.Injective c := by
    intro i j he; apply Fin.ext
    exact_mod_cast add_right_cancel (show (i.val : ℂ) + 1 = j.val + 1 from he)
  let D := (diagonal c).toLin b b
  have hD : toMatrix b b D = diagonal c := toMatrix_toLin _ _ _
  have hpos : 0 < ‖LinearMap.toContinuousLinearMap D‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have hzero : D = 0 := LinearMap.toContinuousLinearMap.injective (hz.trans (map_zero _).symm)
    rw [hzero, map_zero] at hD
    let i : Fin n := ⟨0, finrank_pos⟩
    have entry := congrFun (congrFun hD i) i
    simp [c, i] at entry
  obtain ⟨t, ht, hdistinct⟩ := exists_separating_parameter (fun i => A i i) c hc (div_pos hε hpos)
  let S : End ℂ E := T + (t : ℂ) • D
  have hnorm : ‖LinearMap.toContinuousLinearMap (T - S)‖ =
      t * ‖LinearMap.toContinuousLinearMap D‖ := by
    rw [show T - S = -((t : ℂ) • D) by simp [S], map_neg, norm_neg, map_smul, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  refine ⟨S, hnorm.symm ▸ mul_pos ht.1 hpos, hnorm.symm ▸ (lt_div_iff₀ hpos).mp ht.2, ?_⟩
  let μ (i : Fin n) := A i i + (t : ℂ) * c i
  have hmat : toMatrix b b S = A + (t : ℂ) • diagonal c := by
    simp only [S, map_add, map_smul, hD, A]
  have htri : (toMatrix b b S).IsUpperTriangular := by
    intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    rw [hmat, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ hne, smul_zero,
      add_zero]
    exact hb hij
  have hdiag (i : Fin n) : toMatrix b b S i i = μ i := by simp [hmat, μ]
  have he (i : Fin n) : S.HasEigenvalue (μ i) := by
    rw [S.hasEigenvalue_iff_isRoot_charpoly, ← charpoly_toMatrix S b,
      Matrix.charpoly_of_isUpperTriangular _ htri, Polynomial.isRoot_prod]
    exact ⟨i, Finset.mem_univ i, by simp [Polynomial.IsRoot, hdiag]⟩
  choose v hv using fun i => (he i).exists_hasEigenvector
  have hlin := S.eigenvectors_linearIndependent' μ hdistinct v hv
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' v hlin (by simp), μ, hdistinct, ?_⟩
  simpa only [coe_basisOfLinearIndependentOfCardEqFinrank'] using hv

end Module.End
