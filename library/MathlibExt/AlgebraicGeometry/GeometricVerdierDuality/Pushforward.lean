/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricVerdierDuality.ConstantCohomology

/-!
# Pushforward of classes with compact supports along closed embeddings

For a closed embedding `f` and subsets `A`, `B` such that `f(A) ∩ B` is open in `B` and closed in
`f(A)`, `hcPush` is the map `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_B)` induced by `f`.

## Main results

* `hcPush_bijective`: pushforward to the image is bijective.
* `hcPush_comp`: pushforward is compatible with composition.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology

namespace MathlibExt.AlgebraicGeometry.GeometricVerdierDuality

open MathlibExt.AlgebraicGeometry.PerverseSheaves
open MathlibExt.AlgebraicGeometry.CompactSupportBetti
open MathlibExt.Topology.Sheaves

variable {Y Y' Y'' : TopCat.{0}}

/-- Let `f` be a closed embedding such that `f(A) ∩ B` is open in `B` and closed in `f(A)`. This is
the map from the cohomology with compact supports of `ℚ_A` to that of `ℚ_B` induced by `f` and by
the morphism `f_* ℚ_A ≅ ℚ_{f(A)} ⟶ ℚ_B`, where `ℚ_A` is the constant sheaf on `A` extended by zero.
-/
def hcPush (n : ℕ) {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {A : Set Y} {B : Set Y'}
    (h : Compat (f '' A) B) : HcOn n A →ₗ[ℚ] HcOn n B :=
  (hcDirect hf n (constOn A) ≫
    (Hc Y' n).map ((constOnPushforwardIso f hf A).hom ≫ constOnMap h)).hom

private theorem hcPush_apply (n : ℕ) {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {A : Set Y}
    {B : Set Y'} (h : Compat (f '' A) B) (α : HcOn n A) :
    hcPush n hf h α = (Hc Y' n).map ((constOnPushforwardIso f hf A).hom ≫ constOnMap h)
      (hcDirect hf n (constOn A) α) := rfl

/-- Pushforward along a closed embedding `f` from `A` to `f(A)` is bijective on the cohomology with
compact supports of the constant sheaf `ℚ` extended by zero. -/
theorem hcPush_bijective (n : ℕ) {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {A : Set Y}
    (h : Compat (f '' A) (f '' A)) : Function.Bijective (hcPush n hf h) := by
  have h₁ : IsIso ((constOnPushforwardIso f hf A).hom ≫ constOnMap h) := by
    rw [constOnMap_id h]
    infer_instance
  have h₂ := hcDirect_isIso hf n (constOn A)
  exact (ConcreteCategory.isIso_iff_bijective (hcDirect hf n (constOn A) ≫
    (Hc Y' n).map ((constOnPushforwardIso f hf A).hom ≫ constOnMap h))).1 inferInstance

/-- Let `f` be a closed embedding, let `Compat` hold for the pairs `(f(A), B)`, `(B, C)` and
`(f(A), C)`, and let `f(A) ∩ C ⊆ B`. The pushforward `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_B)` along `f` followed by
the map `H_cⁿ(ℚ_B) ⟶ H_cⁿ(ℚ_C)` given by `hcOnMap` is the pushforward `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_C)` along
`f`, where `ℚ_A` is the constant sheaf on `A` extended by zero. -/
theorem hcOnMap_hcPush (n : ℕ) {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {A : Set Y} {B C : Set Y'}
    (h₁ : Compat (f '' A) B) (h₂ : Compat B C) (h₃ : Compat (f '' A) C) (h : f '' A ∩ C ⊆ B)
    (α : HcOn n A) : hcOnMap n h₂ (hcPush n hf h₁ α) = hcPush n hf h₃ α := by
  rw [hcPush_apply, hcPush_apply, ← constOnMap_comp h₁ h₂ h₃ h, ← Category.assoc]
  exact (ConcreteCategory.congr_hom ((Hc Y' n).map_comp _ _) _).symm

/-- For closed embeddings `f` and `g` and subsets `A`, `B`, `C`, the pushforward along `f` from `A`
to `B` followed by the pushforward along `g` from `B` to `C`, on the cohomology with compact
supports of constant sheaves extended by zero, is the pushforward along `g ∘ f` from `A` to `C`, if
`g(f(A)) ∩ C` lies in `g(B)`. -/
theorem hcPush_comp (n : ℕ) {f : Y ⟶ Y'} (hf : IsClosedEmbedding f) {g : Y' ⟶ Y''}
    (hg : IsClosedEmbedding g) (hfg : IsClosedEmbedding (f ≫ g)) {A : Set Y} {B : Set Y'}
    {C : Set Y''} (h₁ : Compat (f '' A) B) (h₂ : Compat (g '' B) C)
    (h₃ : Compat ((f ≫ g) '' A) C) (h : (f ≫ g) '' A ∩ C ⊆ g '' B) (α : HcOn n A) :
    hcPush n hg h₂ (hcPush n hf h₁ α) = hcPush n hfg h₃ α := by
  have e₁ : hcDirect hg n (constOn B) (hcPush n hf h₁ α) =
      (Hc Y'' n).map ((directImage g).map ((constOnPushforwardIso f hf A).hom ≫ constOnMap h₁))
        (hcDirect hg n ((directImage f).obj (constOn A)) (hcDirect hf n (constOn A) α)) :=
    ConcreteCategory.congr_hom (hcDirect_naturality hg n
      ((constOnPushforwardIso f hf A).hom ≫ constOnMap h₁)) (hcDirect hf n (constOn A) α)
  have e₂ : hcDirect hfg n (constOn A) α =
      hcDirect hg n ((directImage f).obj (constOn A)) (hcDirect hf n (constOn A) α) :=
    ConcreteCategory.congr_hom (hcDirect_comp hf hg hfg n (constOn A)) α
  have e₃ := pushforwardIso_comp_map f hf hg hfg h₁ h₂ h₃ h
  rw [hcPush_apply n hg, e₁, hcPush_apply n hfg, e₂]
  refine (ConcreteCategory.congr_hom ((Hc Y'' n).map_comp _ _) _).symm.trans ?_
  exact congrArg (fun k => (Hc Y'' n).map k (hcDirect hg n ((directImage f).obj (constOn A))
    (hcDirect hf n (constOn A) α))) e₃

/-- Two equal closed embeddings induce the same pushforward `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_B)`, where `ℚ_A` is
the constant sheaf on `A` extended by zero. -/
theorem hcPush_congr (n : ℕ) {f f' : Y ⟶ Y'} (e : f = f') (hf : IsClosedEmbedding f)
    (hf' : IsClosedEmbedding f') {A : Set Y} {B : Set Y'} (h : Compat (f '' A) B)
    (h' : Compat (f' '' A) B) (α : HcOn n A) : hcPush n hf h α = hcPush n hf' h' α := by
  subst e
  rfl

/-- The pushforward `H_cⁿ(ℚ_A) ⟶ H_cⁿ(ℚ_A)` along the identity map is the identity, where `ℚ_A` is
the constant sheaf on `A` extended by zero. -/
theorem hcPush_id (n : ℕ) (hf : IsClosedEmbedding (𝟙 Y)) {A : Set Y}
    (h : Compat ((𝟙 Y : Y ⟶ Y) '' A) A) (α : HcOn n A) : hcPush n hf h α = α := by
  have e : (𝟙 Y : Y ⟶ Y) '' A = A := Set.image_id A
  have hb : Function.Bijective (hcPush n hf h) := by
    have key : ∀ B : Set Y, B = (𝟙 Y : Y ⟶ Y) '' A → ∀ h : Compat ((𝟙 Y : Y ⟶ Y) '' A) B,
        Function.Bijective (hcPush n hf h) := by
      rintro B rfl h
      exact hcPush_bijective n hf h
    exact key A e.symm h
  apply hb.1
  have h₃ : Compat ((𝟙 Y ≫ 𝟙 Y : Y ⟶ Y) '' A) A := h
  rw [hcPush_comp n hf hf (by simpa using hf) h h h₃ (fun x hx => hx.1)]
  exact hcPush_congr n (Category.comp_id _) _ hf _ h α

end MathlibExt.AlgebraicGeometry.GeometricVerdierDuality
