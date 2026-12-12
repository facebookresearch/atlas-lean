/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Group.Conj
import MathlibExt.Analysis.Convex.BrouwerFixedPoint

/-!
# Matrices with bounded two-sided powers

The congruence $H\mapsto A^*HA$ preserves the closed convex hull of the orbit $(A^j)^*(C^2I)A^j$,
$j\in\mathbb Z$, where $C$ is a common bound for the norms of all positive and negative powers of
$A$. Bounds on inverse powers keep the entire hull above the identity. A fixed point is therefore a
positive definite invariant metric.
-/

namespace Matrix
namespace BoundedPowers

open Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

private abbrev M (ι : Type*) := Matrix ι ι ℂ

private lemma metric {ι : Type*} [Fintype ι] [DecidableEq ι] (A : (M ι)ˣ) (C : ℝ)
    (bound : ∀ j : ℤ, ‖((A ^ j).val : M ι)‖ ≤ C) :
    ∃ H : M ι, IsStrictlyPositive H ∧ star A.val * H * A.val = H := by
  classical
  let D := algebraMap ℝ (M ι) (C ^ 2)
  let g (j : ℤ) := star (A ^ j).val * D * (A ^ j).val
  let K := closedConvexHull ℝ (range g)
  have lower (j : ℤ) : 1 ≤ g j := by
    let V := A ^ j
    have b : ‖V⁻¹.val‖ ≤ C := by simpa [V, zpow_neg] using bound (-j)
    have h : star V⁻¹.val * V⁻¹.val ≤ D := by
      refine (CStarAlgebra.star_mul_le_algebraMap_norm_sq _).trans ?_
      simp only [D, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right
        ((sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans b)).mpr b) zero_le_one
    have eq : star V.val * (star V⁻¹.val * V⁻¹.val) * V.val = 1 := by
      rw [← mul_assoc, ← star_mul, V.inv_mul, star_one, one_mul, V.inv_mul]
    exact eq ▸ star_left_conjugate_le_conjugate h V.val
  have above : K ⊆ Ici 1 :=
    closedConvexHull_min (range_subset_iff.mpr lower) (convex_Ici _) isClosed_Ici
  have upper : K ⊆ Metric.closedBall 0 (C * ‖D‖ * C) := by
    apply closedConvexHull_min _ (convex_closedBall ..) Metric.isClosed_closedBall
    apply range_subset_iff.mpr; intro j; apply mem_closedBall_zero_iff.mpr
    have hC : 0 ≤ C := (norm_nonneg _).trans (bound j)
    dsimp only [g]
    calc _ ≤ ‖star (A ^ j).val‖ * ‖D‖ * ‖(A ^ j).val‖ :=
             (norm_mul_le _ _).trans
               (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
         _ ≤ _ := by rw [norm_star]; gcongr <;> exact bound j
  have compact : IsCompact K :=
    (isCompact_closedBall (0 : M ι) _).of_isClosed_subset isClosed_closedConvexHull upper
  let F (H : M ι) := star A.val * H * A.val
  have cont : Continuous F := by dsimp [F]; fun_prop
  have maps : MapsTo F K K := by
    change K ⊆ F ⁻¹' K
    apply closedConvexHull_min _ _ (isClosed_closedConvexHull.preimage cont)
    · apply range_subset_iff.mpr; intro j; apply subset_closedConvexHull
      refine ⟨j + 1, ?_⟩
      have step : (A ^ (j + 1)).val = (A ^ j).val * A.val :=
        congrArg Units.val (_root_.zpow_add_one A j)
      simp only [F, g, step, star_mul, mul_assoc]
    · intro x hx y hy a b ha hb hab
      change star A.val * (a • x + b • y) * A.val ∈ K
      simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]
      exact convex_closedConvexHull hx hy ha hb hab
  obtain ⟨H, hK, hH⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    compact convex_closedConvexHull ⟨_, subset_closedConvexHull (mem_range_self (0 : ℤ))⟩
    cont.continuousOn maps
  exact ⟨H, isStrictlyPositive_one.of_le (above hK), hH⟩

end BoundedPowers

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder in
/-- **Finite-dimensional Sz.-Nagy similarity criterion.** An invertible complex square matrix
$A$ is similar to a unitary matrix if and only if there is one finite bound for the Euclidean
operator norms of all its integer powers, including the powers of its inverse.

Source: G. P. Gehér, *Asymptotic limits of operators similar to normal operators*, Proc. Amer.
Math. Soc. 143 (2015), 4823–4834, [DOI](https://doi.org/10.1090/proc/12632),
[arXiv:1407.0525v2, §1, p. 3](https://arxiv.org/pdf/1407.0525v2#page=3). The unnumbered
reformulation of Sz.-Nagy's theorem, (i) ⇔ (iii), states the Hilbert-space result, citing
Sz.-Nagy [29] or C. S. Kubrusly [13, Proposition 3.8] (neither read). The matrix specialization
is proved here. -/
public theorem similar_unitary_iff_bounded_zpow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : (Matrix ι ι ℂ)ˣ) :
    (∃ S : (Matrix ι ι ℂ)ˣ, S.val * A.val * S⁻¹.val ∈ unitaryGroup ι ℂ) ↔
      ∃ C : ℝ, ∀ j : ℤ, ‖(A ^ j).val‖ ≤ C := by
  constructor
  · rintro ⟨S, hu⟩
    let U : unitaryGroup ι ℂ := ⟨_, hu⟩
    have eq : Unitary.toUnits U = S * A * S⁻¹ := Units.ext rfl
    refine ⟨‖S⁻¹.val‖ * ‖S.val‖, fun j ↦ ?_⟩
    have powers : A ^ j = S⁻¹ * Unitary.toUnits (U ^ j) * S := by
      rw [map_zpow, eq, conj_zpow]; simp [mul_assoc]
    rw [powers]; change ‖S⁻¹.val * (U ^ j).val * S.val‖ ≤ _
    simpa only [CStarRing.norm_mul_coe_unitary] using norm_mul_le (S⁻¹.val * (U ^ j).val) S.val
  · rintro ⟨C, bound⟩
    obtain ⟨H, pos, eq⟩ := BoundedPowers.metric A C bound
    obtain ⟨s, hs, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp pos
    obtain ⟨S, rfl⟩ := hs
    refine ⟨S, mem_unitaryGroup_iff'.mpr ?_⟩
    rw [star_mul, star_mul]
    calc _ = star S⁻¹.val * (star A.val * (star S.val * S.val) * A.val) * S⁻¹.val := by
              simp only [mul_assoc]
         _ = star S⁻¹.val * (star S.val * S.val) * S⁻¹.val := by rw [eq]
         _ = _ := by rw [← mul_assoc, ← star_mul, S.mul_inv, star_one, one_mul, S.mul_inv]

end Matrix
