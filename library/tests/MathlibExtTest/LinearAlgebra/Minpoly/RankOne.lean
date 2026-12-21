/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Minpoly.RankOne
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Module.LinearMap.DivisionRing

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Minpoly.RankOne

-- The all-ones matrix sends x to the constant tuple whose value is the sum of x's entries.
example {K : Type*} [Field K] {n : ℕ} (hn : 2 ≤ n) :
    let f : (Fin n → K) →ₗ[K] K := ∑ i, LinearMap.proj i
    minpoly K (f.smulRight (fun _ : Fin n ↦ (1 : K))) = X * (X - C (n : K)) := by
  classical
  dsimp only
  let f : (Fin n → K) →ₗ[K] K := ∑ i, LinearMap.proj i
  let v : Fin n → K := fun _ ↦ 1
  let i : Fin n := ⟨0, by omega⟩
  have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun h i)
  have hf : f ≠ 0 := by
    intro h
    have h₀ := LinearMap.congr_fun h (Pi.single i 1)
    simp [f, LinearMap.sum_apply] at h₀
  change minpoly K (f.smulRight v) = _
  have hr : finrank K (f.smulRight v).range = 1 := by
    rw [LinearMap.range_smulRight_apply hf, finrank_span_singleton hv]
  rw [End.minpoly_eq_X_mul_X_sub_C_trace_of_finrank_range_one _ hr (by simpa using hn),
    LinearMap.trace_smulRight]
  simp [f, v, LinearMap.sum_apply]

-- No division by the trace: a trace-zero rank-one map has minimal polynomial X², not X.
example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : End K V) (hr : finrank K (LinearMap.range T) = 1) (hd : 2 ≤ finrank K V)
    (ht : LinearMap.trace K V T = 0) : minpoly K T = X ^ 2 := by
  simpa only [ht, map_zero, sub_zero, pow_two] using
    T.minpoly_eq_X_mul_X_sub_C_trace_of_finrank_range_one hr hd

end MathlibExtTest.LinearAlgebra.Minpoly.RankOne
