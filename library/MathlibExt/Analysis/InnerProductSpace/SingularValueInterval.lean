/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.RCLike.Lemmas
import MathlibExt.Analysis.InnerProductSpace.CourantFischer

/-! # Singular values and the norms attained on the unit sphere -/

open Module Metric Set
open scoped InnerProductSpace
open MathlibExt.Analysis.InnerProductSpace.CourantFischer

namespace LinearMap

/-- **The norms attained on the unit sphere form the singular-value interval.**
Let $T:V\to W$ be a linear map of finite-dimensional real or complex inner product spaces,
where $n=\dim V>0$. List the $n$ singular values in descending order, including zeros, as
$s_1,\ldots,s_n$. Then $\{\|Tv\|:\|v\|=1\}=[s_n,s_1]$. In particular the lower endpoint is
zero if $T$ has a nontrivial kernel, even when $\dim W<n$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7E, Exercise 4, p. 278](https://linear.axler.net/LADR4e.pdf#page=292), for nonzero real or
complex inner product spaces, with the domain-length singular-value list of pp. 271–272. The
case of a zero codomain is derived here. -/
public theorem image_norm_unitSphere_eq_Icc_singularValues {K E F : Type*} [RCLike K]
    [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K F]
    (T : E →ₗ[K] F) (hn : 0 < finrank K E) :
    (fun x => ‖T x‖) '' sphere 0 1 =
      Icc (T.singularValues (finrank K E - 1)) (T.singularValues 0) := by
  classical
  let n := finrank K E
  let a : Fin n := ⟨n - 1, by dsimp [n]; omega⟩
  let b : Fin n := ⟨0, hn⟩
  let e := T.isSymmetric_adjoint_comp_self.eigenvectorBasis (n := n) rfl
  let s := T.singularValues
  -- In the right singular basis the squared output norm is a weighted sum of squares.
  have energy (x : E) : ‖T x‖ ^ 2 = ∑ i : Fin n, s i ^ 2 * ‖⟪e i, x⟫_K‖ ^ 2 := by
    have h := rayleighForm_eq_expansion T.isSymmetric_adjoint_comp_self (n := n) rfl x
    simpa only [rayleighForm, comp_apply, adjoint_inner_left, inner_self_eq_norm_sq_to_K,
      ← RCLike.ofReal_pow, RCLike.ofReal_re, ← T.sq_singularValues_fin, s, e] using h
  have attained (i : Fin n) : ‖T (e i)‖ = s i := by
    have h := energy (e i)
    rw [Finset.sum_eq_single i] at h
    · apply (sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _)).mp
      simpa using h
    · intro j _ hji; simp [hji]
    · simp
  change (fun x => ‖T x‖) '' sphere 0 1 = Icc (s a) (s b)
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have hsum : ∑ i : Fin n, ‖⟪e i, x⟫_K‖ ^ 2 = 1 := by
      rw [e.sum_sq_norm_inner_right, mem_sphere_zero_iff_norm.mp hx, one_pow]
    have bounds (i : Fin n) : s a ≤ s i ∧ s i ≤ s b :=
      ⟨T.singularValues_antitone (by change i.val ≤ n - 1; have := i.isLt; omega),
        T.singularValues_antitone (Nat.zero_le _)⟩
    constructor
    · apply le_of_sq_le_sq _ (norm_nonneg _); rw [energy]
      calc s a ^ 2 = ∑ i : Fin n, s a ^ 2 * ‖⟪e i, x⟫_K‖ ^ 2 := by
             rw [← Finset.mul_sum, hsum, mul_one]
           _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
             (pow_le_pow_left₀ (T.singularValues_nonneg _) (bounds i).1 2) (sq_nonneg _)
    · apply le_of_sq_le_sq _ (T.singularValues_nonneg _); rw [energy]
      calc _ ≤ ∑ i : Fin n, s b ^ 2 * ‖⟪e i, x⟫_K‖ ^ 2 := Finset.sum_le_sum fun i _ =>
             mul_le_mul_of_nonneg_right
               (pow_le_pow_left₀ (T.singularValues_nonneg _) (bounds i).2 2) (sq_nonneg _)
           _ = s b ^ 2 := by rw [← Finset.mul_sum, hsum, mul_one]
  · have he (i : Fin n) : e i ∈ sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr (e.norm_eq_one i)
    -- If the interval collapses, no connectedness assumption on the sphere is needed.
    by_cases hab : s a = s b
    · rw [hab, Icc_self]; exact singleton_subset_iff.mpr ⟨e b, he b, attained b⟩
    · have hd : 1 < n := by
        by_contra! h
        have h₀ : n - 1 = 0 := by omega
        exact hab (congrArg s h₀)
      let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ K E
      let : IsScalarTower ℝ K E := IsScalarTower.restrictScalars ..
      have hreal : 1 < finrank ℝ E := by
        rw [← finrank_mul_finrank ℝ K E]
        have hK : 0 < finrank ℝ K := finrank_pos
        change 1 < finrank ℝ K * n; nlinarith
      have hconn := isPreconnected_sphere (one_lt_rank_of_one_lt_finrank hreal) (0 : E) 1
      simpa only [attained] using hconn.intermediate_value (he a) (he b)
        (f := fun x => ‖T x‖) T.toContinuousLinearMap.continuous.norm.continuousOn

end LinearMap
