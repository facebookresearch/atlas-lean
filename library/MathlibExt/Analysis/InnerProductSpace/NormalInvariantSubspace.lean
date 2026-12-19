/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.Analysis.InnerProductSpace.Adjoint.Restrict

/-! # Finite-dimensional invariant subspaces of a normal operator -/

open Module Submodule
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- **Every finite-dimensional invariant subspace of a normal operator is reducing.**
Let $T$ be a bounded normal operator on a real or complex Hilbert space. If a finite-dimensional
subspace $U$ is invariant under $T$, then $U$ is invariant under $T^*$ and $U^\perp$ is invariant
under $T$. The adjoint of the restriction to $U$ is the restriction of $T^*$, and the restrictions
of $T$ to $U$ and to $U^\perp$ are both normal.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7B, Exercise 20(a–d), p. 249](https://linear.axler.net/LADR4e.pdf#page=263), for a nonzero
finite-dimensional ambient space
([chapter assumptions, p. 227](https://linear.axler.net/LADR4e.pdf#page=241)).
The extension to an arbitrary Hilbert space with finite-dimensional $U$ is derived here. -/
public theorem IsStarNormal.reduces_of_finiteDimensional_invariant {K E : Type*} [RCLike K]
    [NormedAddCommGroup E] [InnerProductSpace K E] [CompleteSpace E] {T : E →L[K] E}
    (hT : IsStarNormal T) (U : Submodule K E) [FiniteDimensional K U]
    (hU : ∀ x ∈ U, T x ∈ U) :
    letI := FiniteDimensional.completeSpace K U
    ∃ (ha : ∀ x ∈ U, T.adjoint x ∈ U) (hp : ∀ x ∈ Uᗮ, T x ∈ Uᗮ),
      (T.restrict hU).adjoint = T.adjoint.restrict ha ∧ IsStarNormal (T.restrict hU) ∧
        IsStarNormal (T.restrict hp) := by
  classical
  let := FiniteDimensional.completeSpace K U
  let A := T.restrict hU
  let b := stdOrthonormalBasis K U
  -- Compression of the ambient adjoint always gives the adjoint of the restriction.
  have compress (x : U) : A.adjoint x = U.orthogonalProjectionOnto (T.adjoint x) := by
    apply ext_inner_left K; intro y
    rw [adjoint_inner_right, U.inner_orthogonalProjectionOnto_eq_of_mem_left, adjoint_inner_right]
    rfl
  have norms (x : U) : ‖A x‖ = ‖T.adjoint x‖ := isStarNormal_iff_norm_eq_adjoint.mp hT x
  have le (i) : ‖A.adjoint (b i)‖ ^ 2 ≤ ‖A (b i)‖ ^ 2 := by
    rw [compress, norms]
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le _) 2
  -- Transposing the finite sum of squared matrix coefficients preserves the total.
  have total : ∑ i, ‖A.adjoint (b i)‖ ^ 2 = ∑ i, ‖A (b i)‖ ^ 2 := by
    calc
      _ = ∑ i, ∑ j, ‖⟪b i, A (b j)⟫_K‖ ^ 2 := by
        apply Finset.sum_congr rfl; intro i _
        rw [← b.sum_sq_norm_inner_left (A.adjoint (b i))]; simp only [adjoint_inner_left]
      _ = _ := by rw [Finset.sum_comm]; simp_rw [b.sum_sq_norm_inner_right]
  have eq (i) := (Finset.sum_eq_sum_iff_of_le (fun j _ => le j)).mp total i (Finset.mem_univ i)
  have basis_mem (i) : T.adjoint (b i : E) ∈ U := by
    apply (U.mem_iff_norm_starProjection _).mpr
    change ‖U.orthogonalProjectionOnto (T.adjoint (b i : E))‖ = ‖T.adjoint (b i : E)‖
    rw [← compress, ← norms]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (eq i)
  have ha : ∀ x ∈ U, T.adjoint x ∈ U := by
    intro x hx
    let y : U := ⟨x, hx⟩
    change (T.adjoint ∘L U.subtypeL) y ∈ U
    rw [← b.sum_repr y, map_sum]
    exact U.sum_mem fun i _ => by rw [map_smul]; exact U.smul_mem _ (basis_mem i)
  have hp : ∀ x ∈ Uᗮ, T x ∈ Uᗮ := orthogonal_mem_invtSubmodule (T := T) (U := U) ha
  have hap : ∀ x ∈ Uᗮ, T.adjoint x ∈ Uᗮ := by
    apply orthogonal_mem_invtSubmodule (T := T.adjoint) (U := U)
    rw [adjoint_adjoint]
    exact hU
  exact ⟨ha, hp, adjoint_restrict T hU ha, IsStarNormal.restrict hT hU ha,
    IsStarNormal.restrict hT hp hap⟩

end ContinuousLinearMap
