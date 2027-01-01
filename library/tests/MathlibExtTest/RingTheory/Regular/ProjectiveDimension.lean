/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Regular.ProjectiveDimension

/-!
# Tests: projective dimension modulo a nonzerodivisor
-/

open CategoryTheory IsLocalRing

universe v u

namespace MathlibExtTest.RingTheory.Regular.ProjectiveDimension

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}

section

variable [Small.{v} R] (hx : x ∈ maximalIdeal R) (hR : IsSMulRegular R x) (M : ModuleCat.{v} R)
  [Module.Finite R M] (hM : IsSMulRegular M x)

include hx hR hM

/-- Let `x` be an element of the maximal ideal of a Noetherian local ring `R` that is a
nonzerodivisor on `R` and on a finitely generated `R`-module `M`. Then `M / x M` has finite
projective dimension over `R / (x)` if and only if `M` has finite projective dimension over `R`. -/
example : projectiveDimension (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) ≠ ⊤ ↔
    projectiveDimension M ≠ ⊤ := by
  rw [M.projectiveDimension_quotSMulTop_eq_of_isSMulRegular hx hR hM]

/-- For the same `R`, `x` and `M`, the module `M / x M` is projective over `R / (x)` if and only if
`M` is projective over `R`. -/
example : Projective (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x M)) ↔ Projective M := by
  simp only [projective_iff_hasProjectiveDimensionLE_zero, ← projectiveDimension_le_iff,
    M.projectiveDimension_quotSMulTop_eq_of_isSMulRegular hx hR hM]

end

/-- A module with a basis of one element is projective. -/
private lemma projective_of_linearEquiv {S : Type u} [Ring S] {N : ModuleCat.{u} S}
    (e : S ≃ₗ[S] N) : Projective N where
  factors {E X} f g _ := by
    obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective g).1 inferInstance (f (e 1))
    refine ⟨ModuleCat.ofHom ((LinearMap.toSpanSingleton S E y).comp e.symm.toLinearMap), ?_⟩
    ext n
    obtain ⟨s, rfl⟩ := e.surjective n
    have h : e s = s • e 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    simp [h, hy]

open scoped Pointwise in
/-- A nonzerodivisor `x` on `R` in the maximal ideal must be one on `M` as well. For
`M = R / (x)`, on which `x` is zero, `M / x M` is projective over `R / (x)`, while `M` is not
projective over `R`. -/
example (hx : x ∈ maximalIdeal R) (hR : IsSMulRegular R x) :
    projectiveDimension (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x (R ⧸ Ideal.span {x}))) ≠
      projectiveDimension (ModuleCat.of R (R ⧸ Ideal.span {x})) := by
  intro h
  have hx₀ (y : R ⧸ Ideal.span {x}) : x • y = 0 := by
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self x)
  have h₀ : (x • ⊤ : Submodule R (R ⧸ Ideal.span {x})) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun _ ⟨y, _, hy⟩ ↦ hy ▸ hx₀ y
  let e : QuotSMulTop x (R ⧸ Ideal.span {x}) ≃ₗ[R ⧸ Ideal.span {x}] R ⧸ Ideal.span {x} :=
    { Submodule.quotEquivOfEqBot _ h₀ with
      map_smul' := fun s m ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective s
        exact (Submodule.quotEquivOfEqBot _ h₀).map_smul r m }
  have h₁ := projective_of_linearEquiv (N := .of _ (QuotSMulTop x (R ⧸ Ideal.span {x}))) e.symm
  have h₂ : Projective (ModuleCat.of R (R ⧸ Ideal.span {x})) := by
    rwa [projective_iff_hasProjectiveDimensionLE_zero, ← projectiveDimension_le_iff, ← h,
      projectiveDimension_le_iff, ← projective_iff_hasProjectiveDimensionLE_zero]
  -- A section of `R → R / (x)` maps `1` to an element killed by `x`, which is zero.
  let π : ModuleCat.of R R ⟶ ModuleCat.of R (R ⧸ Ideal.span {x}) :=
    ModuleCat.ofHom (Ideal.span {x}).mkQ
  have : Epi π := (ModuleCat.epi_iff_surjective π).2 (Submodule.mkQ_surjective _)
  let s := Projective.factorThru (𝟙 (ModuleCat.of R (R ⧸ Ideal.span {x}))) π
  have h₃ : s (1 : R ⧸ Ideal.span {x}) = 0 := hR <| by
    change x • s (1 : R ⧸ Ideal.span {x}) = x • 0
    exact (s.hom.map_smul x 1).symm.trans ((congrArg s.hom (hx₀ 1)).trans (by simp))
  have h₄ : π (s (1 : R ⧸ Ideal.span {x})) = (1 : R ⧸ Ideal.span {x}) :=
    congr($(Projective.factorThru_comp (𝟙 (ModuleCat.of R (R ⧸ Ideal.span {x}))) π) 1)
  rw [h₃, map_zero] at h₄
  exact hx (Ideal.span_singleton_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (Ideal.Quotient.eq_zero_iff_mem.1 h₄.symm)))

end MathlibExtTest.RingTheory.Regular.ProjectiveDimension
