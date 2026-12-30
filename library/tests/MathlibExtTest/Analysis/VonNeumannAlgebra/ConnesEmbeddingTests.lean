/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.VonNeumannAlgebra.ConnesEmbedding

/-!
# Tests for tracial reduced powers and the Connes embedding conjecture

The identity is a tracial state of `ℂ`, and an algebra with a faithful tracial state embeds, by
constant sequences, in its own reduced power along any proper filter, so in its own ultrapower along
any ultrafilter.
-/

noncomputable section

open Filter Topology
open scoped ENNReal ComplexOrder NonUnitalStarSubalgebra.Quotient

namespace ConnesEmbeddingTests

open MathlibExt.Analysis.VonNeumannAlgebra

variable {A : Type*} [CStarAlgebra A]

-- The identity of `ℂ` is a tracial state.
example : IsTracialState (LinearMap.id : ℂ →ₗ[ℂ] ℂ) where
  map_star_mul_self_nonneg x := star_mul_self_nonneg x
  map_one := rfl
  map_mul_comm x y := mul_comm x y

/-- The constant sequences in an algebra. -/
def constSeq (A : Type*) [CStarAlgebra A] : A →⋆ₙₐ[ℂ] lp (fun _ : ℕ => A) ∞ where
  toFun a := ⟨fun _ => a, memℓp_infty ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

-- An algebra with a faithful tracial state embeds in its own reduced power along a proper filter.
example {τ : A →ₗ[ℂ] ℂ} (hτ : IsTracialState τ) (hf : ∀ x, τ (star x * x) = 0 → x = 0)
    (ω : Filter ℕ) [ω.NeBot] : EmbedsInUltrapower τ hτ ω := by
  let π := NonUnitalStarSubalgebra.Quotient.mk (hτ.nullSequences ω)
  refine ⟨π.comp (constSeq A), ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro a ha
    have h : constSeq A a ∈ hτ.nullSequences ω :=
      (NonUnitalStarSubalgebra.Quotient.mk_eq_zero _ _).1 ha
    exact hf a (tendsto_nhds_unique tendsto_const_nhds h)
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hl : constSeq A 1 * y = y := lp.ext (funext fun n => one_mul (y n))
    have hr : y * constSeq A 1 = y := lp.ext (funext fun n => mul_one (y n))
    have hl' := congrArg π hl
    have hr' := congrArg π hr
    rw [map_mul] at hl' hr'
    exact ⟨hl', hr'⟩
  · intro a x hx
    have h : x - constSeq A a ∈ hτ.nullSequences ω := (Submodule.Quotient.eq _).1 hx
    have h1 : Tendsto (fun n => τ (x n - a)) ω (𝓝 0) := hτ.tendsto_map_zero h
    have h2 := h1.add_const (τ a)
    rw [zero_add] at h2
    refine h2.congr fun n => ?_
    rw [map_sub, sub_add_cancel]

end ConnesEmbeddingTests
