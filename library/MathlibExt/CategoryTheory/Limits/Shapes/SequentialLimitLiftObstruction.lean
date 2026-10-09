/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneExact
public import Mathlib.CategoryTheory.Abelian.Exact

/-!
# The obstruction to lifting through a sequential inverse limit

For a short exact row of inverse towers whose product map is epic, the
connecting map identifies the cokernel of the limit map with the kernel of
the first sequential `lim¹` map. A map from a projective object into the
third limit therefore lifts precisely when its connecting class vanishes.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCountableProducts C]
variable (S : ShortComplex (ℕᵒᵖ ⥤ C)) (hS : S.ShortExact)
  (hPg : Epi (sequentialProductMap S.g))
  [HasLimit S.X₁] [HasLimit S.X₂] [HasLimit S.X₃]

private abbrev limitConnectingPair : ShortComplex C :=
  (sequentialLimOneExactSequenceOfProductEpi S hS hPg).sc'
    (sequentialLimOneExactSequenceOfProductEpi_exact S hS hPg).toIsComplex 1 2 3

private theorem limitConnectingPair_exact : (limitConnectingPair S hS hPg).Exact :=
  (sequentialLimOneExactSequenceOfProductEpi_exact S hS hPg).exact' 1 2 3

private abbrev connectingLimOnePair : ShortComplex C :=
  (sequentialLimOneExactSequenceOfProductEpi S hS hPg).sc'
    (sequentialLimOneExactSequenceOfProductEpi_exact S hS hPg).toIsComplex 2 3 4

private theorem connectingLimOnePair_exact : (connectingLimOnePair S hS hPg).Exact :=
  (sequentialLimOneExactSequenceOfProductEpi_exact S hS hPg).exact' 2 3 4

/-- The image of the successive-limit connecting map identifies the cokernel
of the final limit map with the kernel of the first sequential `lim¹` map. -/
def sequentialLimitLiftObstructionIsoOfProductEpi :
    cokernel (limMap S.g) ≅ kernel (sequentialLimOneMap S.f) := by
  let T := limitConnectingPair S hS hPg
  let U := connectingLimOnePair S hS hPg
  let a : cokernel T.f ≅ image T.g :=
    (cokernelIsCokernel T.f).coconePointUniqueUpToIso
      (limitConnectingPair_exact S hS hPg).isColimitImage
  let b : image T.g ≅ kernel U.g :=
    (connectingLimOnePair_exact S hS hPg).isLimitImage'.conePointUniqueUpToIso
      (limit.isLimit (parallelPair U.g (0 : U.X₂ ⟶ U.X₃)))
  exact a ≪≫ b

/-- The obstruction isomorphism reads the original connecting morphism. -/
theorem sequentialLimitLiftObstructionIsoOfProductEpi_fac :
    cokernel.π (limMap S.g) ≫
        (sequentialLimitLiftObstructionIsoOfProductEpi S hS hPg).hom ≫
        kernel.ι (sequentialLimOneMap S.f) =
      sequentialLimOneConnectingOfProductEpi S hS hPg := by
  let T := limitConnectingPair S hS hPg
  let U := connectingLimOnePair S hS hPg
  let c := (limitConnectingPair_exact S hS hPg).isColimitImage
  let k := (connectingLimOnePair_exact S hS hPg).isLimitImage'
  let a : cokernel T.f ≅ image T.g := (cokernelIsCokernel T.f).coconePointUniqueUpToIso c
  let l := limit.isLimit (parallelPair U.g (0 : U.X₂ ⟶ U.X₃))
  let b : image T.g ≅ kernel U.g := k.conePointUniqueUpToIso l
  let p := cokernel.π T.f
  let j := kernel.ι U.g
  have hp : p ≫ a.hom = factorThruImage T.g :=
    (cokernelIsCokernel T.f).comp_coconePointUniqueUpToIso_hom c WalkingParallelPair.one
  have hj : b.hom ≫ j = image.ι T.g := by
    have h := k.conePointUniqueUpToIso_hom_comp l WalkingParallelPair.zero
    change b.hom ≫ j = image.ι T.g at h
    exact h
  have ht : (a.hom ≫ b.hom) ≫ j = a.hom ≫ image.ι T.g :=
    Eq.trans (Category.assoc a.hom b.hom j)
      (congrArg (fun f : image T.g ⟶ T.X₃ => a.hom ≫ f) hj)
  rewrite [sequentialLimitLiftObstructionIsoOfProductEpi]
  change p ≫ (a.hom ≫ b.hom) ≫ j = T.g
  exact Eq.trans (congrArg (fun f : cokernel T.f ⟶ T.X₃ => p ≫ f) ht)
    (Eq.trans (Category.assoc p a.hom (image.ι T.g)).symm
      (Eq.trans (congrArg (fun f : T.X₂ ⟶ image T.g => f ≫ image.ι T.g) hp) (image.fac T.g)))

omit [HasLimit S.X₁] in
include hS hPg in
/-- The final limit map is epic precisely when the first sequential `lim¹`
map is monic. -/
theorem epi_limMap_g_iff_mono_sequentialLimOneMap_f_of_product_epi :
    Epi (limMap S.g) ↔ Mono (sequentialLimOneMap S.f) := by
  let : HasLimit S.X₁ := hasLimit_of_sequential_product_and_kernel S.X₁
  exact Iff.trans (limitConnectingPair_exact S hS hPg).epi_f_iff
    (connectingLimOnePair_exact S hS hPg).mono_g_iff.symm

/-- A map into the third limit from a projective object lifts to the second
limit exactly when its composite with the connecting map is zero. -/
theorem sequentialLimit_lift_iff_connecting_eq_zero_of_product_epi
    {P : C} [Projective P] (x : P ⟶ limit S.X₃) :
    (∃ y : P ⟶ limit S.X₂, y ≫ limMap S.g = x) ↔
      x ≫ sequentialLimOneConnectingOfProductEpi S hS hPg = 0 := by
  let T := limitConnectingPair S hS hPg
  have hT : T.Exact := limitConnectingPair_exact S hS hPg
  change (∃ y : P ⟶ T.X₁, y ≫ T.f = x) ↔ x ≫ T.g = 0
  constructor
  · rintro ⟨y, hy⟩
    exact Eq.trans (congrArg (fun f : P ⟶ T.X₂ => f ≫ T.g) hy.symm)
      (Eq.trans (Category.assoc y T.f T.g)
        (Eq.trans (congrArg (fun f : T.X₁ ⟶ T.X₃ => y ≫ f) T.zero) (comp_zero)))
  · intro hx
    exact ⟨hT.liftFromProjective x hx, hT.liftFromProjective_comp x hx⟩

end CategoryTheory.Limits
