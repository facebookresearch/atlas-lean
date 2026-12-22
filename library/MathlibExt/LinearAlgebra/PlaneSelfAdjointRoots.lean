/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! # Self-adjoint square roots of the identity on the coordinate plane -/

open Module Submodule

namespace LinearMap

/-- **The identity on the real or complex plane has infinitely many self-adjoint square roots.**
Infinitely many self-adjoint operators $S$ on the plane satisfy $S^2=I$.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7C, Exercise 19, p. 256](https://linear.axler.net/LADR4e.pdf#page=270), under the
[chapter assumptions, p. 227](https://linear.axler.net/LADR4e.pdf#page=241). -/
public theorem infinite_selfAdjoint_sq_eq_one_plane (K : Type*) [RCLike K] :
    {S : End K (EuclideanSpace K (Fin 2)) | IsSelfAdjoint S ∧ S ^ 2 = 1}.Infinite := by
  let v (t : ℝ) : EuclideanSpace K (Fin 2) := WithLp.toLp 2 ![1, (t : K)]
  let L (t : ℝ) := K ∙ v t
  let R (t : ℝ) := (L t).reflection.toLinearMap
  apply Set.infinite_of_injective_forall_mem (f := R)
  · intro s t h
    -- Equal reflections fix the same line, so (1,s) must be a multiple of (1,t).
    have hfix : (L t).reflection (v s) = v s := by
      change R t (v s) = v s
      rw [← h]
      exact (L s).reflection_mem_subspace_eq_self (mem_span_singleton_self _)
    obtain ⟨c, hc⟩ := mem_span_singleton.mp ((L t).reflection_eq_self_iff (v s) |>.mp hfix)
    have hc₀ := congrArg (fun z : EuclideanSpace K (Fin 2) => z 0) hc
    have hc₁ := congrArg (fun z : EuclideanSpace K (Fin 2) => z 1) hc
    have hc1 : c = 1 := by simpa [v, PiLp.smul_apply] using hc₀
    exact RCLike.ofReal_injective (by simpa [hc1, v] using hc₁.symm : (s : K) = (t : K))
  · intro t
    constructor
    · change adjoint (L t).reflection.toLinearMap = _
      rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm, reflection_symm]
    · apply LinearMap.ext; intro x
      exact (L t).reflection_reflection x

end LinearMap
