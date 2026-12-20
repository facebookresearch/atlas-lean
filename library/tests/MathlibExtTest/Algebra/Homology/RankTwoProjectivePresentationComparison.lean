/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PresentationQuotientComparison
public import MathlibExtTest.Algebra.Homology.IntegerFourPresentationLiftObstruction

/-!
# Distinct integer projective presentations with the same quotient

The rank-two presentation has inclusion `(x,y) ↦ (4x,y)` and quotient the
mod-four class of the first coordinate. The rank-one presentation embeds by
the first coordinate and receives the first-coordinate projection. Their
composite on rank two is not the identity, but the canonical correction-cokernel
maps are inverse because their quotient maps are identities.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.RankTwoPresentation

open CategoryTheory Limits ShortComplex
open MathlibExtTest.IntegerFourPresentation

/-- The larger projective middle and first object is the original integer pair. -/
abbrev integerPair : ModuleCat ℤ := ModuleCat.of ℤ (ℤ × ℤ)

/-- The larger inclusion multiplies only the first original coordinate by four. -/
def pairInclusion : integerPair ⟶ integerPair :=
  ModuleCat.ofHom (((4 : ℤ) • LinearMap.fst ℤ ℤ ℤ).prod (LinearMap.snd ℤ ℤ ℤ))

/-- The larger quotient retains the mod-four class of the first original coordinate. -/
def pairQuotient : integerPair ⟶ ModuleCat.of ℤ (ZMod 4) :=
  ModuleCat.ofHom (fourQuotient.hom.comp (LinearMap.fst ℤ ℤ ℤ))

/-- The two original integer coordinates give the larger test presentation. -/
def pairPresentation : ShortComplex (ModuleCat ℤ) :=
  ShortComplex.mk pairInclusion pairQuotient (by
    apply ModuleCat.hom_ext
    ext x
    change (((4 : ℤ) * x.1 : ℤ) : ZMod 4) = 0
    norm_num)

/-- The larger first map is injective on both integer coordinates. -/
theorem pairInclusion_injective : Function.Injective pairInclusion := by
  intro x y h
  apply Prod.ext
  · have hf := congrArg Prod.fst h
    change (4 : ℤ) * x.1 = 4 * y.1 at hf
    exact mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0) hf
  · exact congrArg Prod.snd h

/-- The larger quotient is surjective through the first integer coordinate. -/
theorem pairQuotient_surjective : Function.Surjective pairQuotient := by
  intro x
  obtain ⟨n, hn⟩ := fourQuotient_surjective x
  exact ⟨(n, 0), hn⟩

/-- The larger original maps are functionally exact. -/
theorem pairPresentation_function_exact : Function.Exact pairInclusion pairQuotient := by
  rintro ⟨x, y⟩
  change (x : ZMod 4) = 0 ↔ ∃ z : ℤ × ℤ, ((4 : ℤ) * z.1, z.2) = (x, y)
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (fourPresentation_function_exact x).1 h
    exact ⟨(n, y), Prod.ext hn rfl⟩
  · rintro ⟨⟨n, m⟩, h⟩
    apply (fourPresentation_function_exact x).2
    exact ⟨n, congrArg Prod.fst h⟩

/-- The larger test presentation is short exact with its original two coordinate maps. -/
theorem pairPresentation_shortExact : pairPresentation.ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
    pairPresentation_function_exact
  mono_f := (ModuleCat.mono_iff_injective _).2 pairInclusion_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 pairQuotient_surjective

/-- The rank-two middle object is projective as a finite free integer module. -/
instance pairPresentation_middle_projective : Projective pairPresentation.X₂ := by
  change Projective (ModuleCat.of ℤ (ℤ × ℤ))
  infer_instance

/-- The rank-one presentation enters the rank-two presentation by the first coordinate. -/
def intoPairPresentation : fourPresentation ⟶ pairPresentation where
  τ₁ := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod (0 : ℤ →ₗ[ℤ] ℤ))
  τ₂ := ModuleCat.ofHom ((LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod (0 : ℤ →ₗ[ℤ] ℤ))
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- First-coordinate projection returns to the rank-one presentation. -/
def outOfPairPresentation : pairPresentation ⟶ fourPresentation where
  τ₁ := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  τ₂ := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  τ₃ := 𝟙 _
  comm₁₂ := by
    apply ModuleCat.hom_ext
    ext x
    rfl
  comm₂₃ := by
    apply ModuleCat.hom_ext
    ext x
    rfl

/-- The two original strict maps preserve the same identity quotient map. -/
theorem strictMaps_quotient_identity :
    intoPairPresentation.τ₃ = 𝟙 _ ∧ outOfPairPresentation.τ₃ = 𝟙 _ := ⟨rfl, rfl⟩

/-- The rank-two composite is not the identity: its middle map kills the second coordinate. -/
theorem pairComposite_not_identity : outOfPairPresentation ≫ intoPairPresentation ≠ 𝟙 _ := by
  intro h
  have hm := congrArg (fun f => f.τ₂.hom (0, 1)) h
  change (0, 0 : ℤ × ℤ) = (0, 1) at hm
  norm_num at hm

/-- The canonical correction cokernels are isomorphic through their actual common quotient. -/
def rankTwoCorrectionCokernelIso :
    cokernel (pairPresentation.presentationCorrectionMap eightToFour) ≅
      cokernel (fourPresentation.presentationCorrectionMap eightToFour) :=
  projectivePresentationQuotientIso eightToFour fourPresentation_shortExact
    pairPresentation_shortExact (Iso.refl _)

/-- The canonical comparison uses the actual first-coordinate embedding on all classes. -/
theorem rankTwoCorrectionCokernelIso_hom :
    rankTwoCorrectionCokernelIso.hom = presentationObstructionPullback eightToFour
      intoPairPresentation := by
  exact projectivePresentationQuotientPullback_eq eightToFour pairPresentation_shortExact
    (𝟙 _) intoPairPresentation rfl

/-- The canonical inverse uses the actual first-coordinate projection on all classes. -/
theorem rankTwoCorrectionCokernelIso_inv :
    rankTwoCorrectionCokernelIso.inv = presentationObstructionPullback eightToFour
      outOfPairPresentation := by
  exact projectivePresentationQuotientPullback_eq eightToFour fourPresentation_shortExact
    (𝟙 _) outOfPairPresentation rfl

end MathlibExtTest.RankTwoPresentation
