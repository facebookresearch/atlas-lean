/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.FPureMultiplicityBound
import MathlibExt.RingTheory.HilbertSamuel.Reduction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.KrullDimension.Field

open MathlibExt.AlgebraicGeometry.FPureMultiplicityBoundAIMAlgebraicGeometryProblem295Wanted
open IsLocalRing TensorProduct

-- Dimension zero, with no infinitude or perfectness assumption on the field.
private theorem field_bound (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ((maximalIdeal K).hilbertSamuelFunction K n : ℝ) ≤ 1 + ε := by
  have h : IsFPure K p := by
    intro M _ _
    let e : FrobeniusPushforward K p := (1 : K)
    have he : e ≠ 0 := (one_ne_zero : (1 : K) ≠ 0)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K he
    intro a b hab
    change a ⊗ₜ[K] e = b ⊗ₜ[K] e at hab
    simpa [hf] using congrArg (fun z => TensorProduct.rid K M ((f.lTensor M) z)) hab
  have hd : ringKrullDim K = (↑(0 : ℕ) : WithBot ℕ∞) := by simp
  simpa using fPureMultiplicityBound_holds K p h 0 hd ε hε

-- For a principal ideal, the linear growth estimate does not require regularity of x.
private theorem principal_bound {R : Type*} [CommRing R] [IsNoetherianRing R] (x : R)
    [IsArtinianRing (R ⧸ Ideal.span {x})] (n : ℕ) :
    ((Ideal.span {x}).hilbertSamuelFunction R (n + 1) : ℕ∞) ≤
      (n + 1 : ℕ) * Module.length R (R ⧸ Ideal.span {x}) := by
  have h := Ideal.coheight_sup_pow_le_choose (fun _ : Fin 1 => x) ⊥ n
  rw [Ideal.hilbertSamuelFunction_cast_eq_length_quotient, Ideal.smul_eq_mul, Ideal.mul_top,
    Module.length_quotient, Module.length_quotient]
  simpa using h
