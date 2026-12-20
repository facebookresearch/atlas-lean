/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.NormalInvariantSubspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open ContinuousLinearMap Submodule InnerProductSpace
open scoped InnerProductSpace

noncomputable section

-- Multiplication by i is normal but not self-adjoint on a nonzero complex Hilbert space.
-- Even without a dimension bound on that space, restriction to any finite-dimensional U
-- has adjoint multiplication by -i, and both restrictions are normal.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : Submodule ℂ E) [FiniteDimensional ℂ U] :
    letI := FiniteDimensional.completeSpace ℂ U
    let T : E →L[ℂ] E := Complex.I • 1
    let hU : ∀ x ∈ U, T x ∈ U := fun _ hx => U.smul_mem _ hx
    ∃ hp : ∀ x ∈ Uᗮ, T x ∈ Uᗮ,
      (T.restrict hU).adjoint = -Complex.I • (1 : U →L[ℂ] U) ∧
        IsStarNormal (T.restrict hU) ∧ IsStarNormal (T.restrict hp) := by
  let := FiniteDimensional.completeSpace ℂ U
  intro T hU
  have hadj : T.adjoint = -Complex.I • (1 : E →L[ℂ] E) := by
    change adjoint (Complex.I • (1 : E →L[ℂ] E)) = _
    rw [map_smulₛₗ, adjoint_one, Complex.conj_I]
  have hT : IsStarNormal T := by
    apply isStarNormal_iff_norm_eq_adjoint.mpr; intro x
    rw [hadj]; simp [T, norm_smul]
  obtain ⟨ha, hp, hres, hn, hperp⟩ := IsStarNormal.reduces_of_finiteDimensional_invariant hT U hU
  refine ⟨hp, hres.trans ?_, hn, hperp⟩
  ext x
  change T.adjoint (x : E) = -Complex.I • (x : E)
  rw [hadj]; rfl

-- E₀₁ preserves the first coordinate line, but its adjoint sends e₀ to e₁, outside that line.
private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev b := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev N := rankOne ℝ (b 0) (b 1)
private abbrev L := ℝ ∙ b 0

example : (∀ x ∈ L, N x ∈ L) ∧ ¬ (∀ x ∈ L, N.adjoint x ∈ L) := by
  constructor
  · intro x _; exact L.smul_mem _ (mem_span_singleton_self _)
  · intro ha
    have h := ha (b 0) (mem_span_singleton_self _)
    have hN : N.adjoint (b 0) = b 1 := by
      rw [adjoint_rankOne, rankOne_apply, b.inner_eq_one, one_smul]
    rw [hN, mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    have hcoord := congrArg (fun x : E => x 1) hc
    simp [b, EuclideanSpace.basisFun_apply] at hcoord
