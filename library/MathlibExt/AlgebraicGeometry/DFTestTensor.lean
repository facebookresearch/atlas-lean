/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFTensorFrames

/-!
# Tensor products on test schemes

Normalize by the native tensor comparison. Compatibility under further pullback
follows by testing the two comparisons on sections over opens of the base.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open GeometricHiggsFamilies NativeTensorComparisons ModuleTensorPullbackSections
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules.TestSection

universe u

variable {X Y Z : Scheme.{u}} {L M N L' M' : X.Modules} {U : X.Opens}
  {p : Y ⟶ X} {q : Z ⟶ X}

/-- The map on test sections induced by `φ ≫ ψ` applies the map induced by `φ` and then that
induced by `ψ`. -/
theorem map_comp (p : Y ⟶ X) (φ : L ⟶ M) (ψ : M ⟶ N) (s : TestSection L p) :
    map p (φ ≫ ψ) s = map p ψ (map p φ s) := by
  unfold map
  rw [Functor.map_comp]
  rfl

/-- The identity morphism of a module fixes every test section. -/
theorem map_id (p : Y ⟶ X) (s : TestSection L p) : map p (𝟙 L) s = s := by
  rw [map, (pullback p).map_id]
  rfl

/-- Tensor sections in the pullback of the tensor, using the inverse comparison. -/
def pair (s : TestSection L p) (t : TestSection M p) : TestSection (moduleTensor X L M) p :=
  ((nativePullbackTensor p).comparison L M).inv.app ⊤ (localTensor _ _ ⊤ s t)

/-- For a test landing in `U`, pairing the evaluations of two sections on `U` gives the
evaluation of their local tensor. -/
theorem pair_eval (p : Y ⟶ X) (h : ⊤ ≤ p ⁻¹ᵁ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    pair (eval p h s) (eval p h t) = eval p h (localTensor L M U s t) := by
  apply (ConcreteCategory.bijective_of_isIso
    (((nativePullbackTensor p).comparison L M).hom.app ⊤)).1
  unfold pair
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id, Hom.id_app,
    ConcreteCategory.id_apply]
  exact ((nativePullbackTensor p).local_normalization L M U ⊤ h s t).symm

/-- The tensor pair of two test sections that frame their pulled-back modules on the whole test
scheme is a frame there. -/
theorem frame_pair {s : TestSection L p} {t : TestSection M p} (hs : IsFrameOn s ⊤)
    (ht : IsFrameOn t ⊤) : IsFrameOn (pair s t) ⊤ :=
  isFrameOn_iso_app _ (frame_tensor hs ht)

/-- Multiplying the first test section by a global function on the test scheme multiplies the
tensor pair by that function. -/
theorem pair_smul_left (r : Γ(Y, ⊤)) (s : TestSection L p) (t : TestSection M p) :
    pair (r • s) t = r • pair s t := by
  unfold pair
  rw [← Hom.app_smul]
  exact congrArg _ (SheafTensorSections.tensorSection_smul_left Y _ _ ⊤ r s t)

/-- Multiplying the second test section by a global function on the test scheme multiplies the
tensor pair by that function. -/
theorem pair_smul_right (r : Γ(Y, ⊤)) (s : TestSection L p) (t : TestSection M p) :
    pair s (r • t) = r • pair s t := by
  unfold pair
  rw [← Hom.app_smul]
  exact congrArg _ (SheafTensorSections.tensorSection_smul_right Y _ _ ⊤ r s t)

/-- The tensor of two module morphisms sends a pair of test sections to the pair of their
images. -/
theorem map_pair (φ : L ⟶ L') (ψ : M ⟶ M') (s : TestSection L p) (t : TestSection M p) :
    map p (tensorMap φ ψ) (pair s t) = pair (map p φ s) (map p ψ t) := by
  let P := nativePullbackTensor p
  have e : (P.comparison L M).inv ≫ (pullback p).map (tensorMap φ ψ) =
      tensorMap ((pullback p).map φ) ((pullback p).map ψ) ≫ (P.comparison L' M').inv := by
    rw [Iso.eq_comp_inv, Category.assoc, P.naturality, Iso.inv_hom_id_assoc]
  unfold map pair
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, e, Hom.comp_app,
    ConcreteCategory.comp_apply, localTensor_map]

/-- The formula `PullbackTensorData.local_normalization` on a subopen of a preimage,
expressed with `Hom.app`. -/
theorem comparison_apply (P : PullbackTensorData p)
    {W : Y.Opens} (k : W ≤ p ⁻¹ᵁ U) (s : Γ(L, U)) (t : Γ(M, U)) :
    (P.comparison L M).hom.app W (localPullbackOn p _ U W k (localTensor L M U s t)) =
      localTensor _ _ W (localPullbackOn p L U W k s) (localPullbackOn p M U W k t) :=
  P.local_normalization L M U W k s t

private theorem comparison_comp (P : PullbackTensorData p) (a : Z ⟶ Y) (L M : X.Modules) :
    (pullbackComp a p).inv.app (moduleTensor X L M) ≫
        (pullback a).map (P.comparison L M).hom ≫
        ((nativePullbackTensor a).comparison _ _).hom =
      ((nativePullbackTensor (a ≫ p)).comparison L M).hom ≫
        tensorMap ((pullbackComp a p).inv.app L) ((pullbackComp a p).inv.app M) := by
  apply ((pullbackPushforwardAdjunction (a ≫ p)).homEquiv _ _).injective
  apply SheafTensorSections.tensor_hom_ext X L M
  intro U s t
  let W := (a ≫ p) ⁻¹ᵁ U
  have h : W ≤ a ⁻¹ᵁ p ⁻¹ᵁ U := le_rfl
  have k := comp_inv_localPullbackOn p (U := U) le_rfl a h (localTensor L M U s t)
  change ((nativePullbackTensor a).comparison _ _).hom.app W
    (((pullback a).map (P.comparison L M).hom).app W
      (((pullbackComp a p).inv.app _).app W
        (localPullback (a ≫ p) _ U (localTensor L M U s t)))) =
    (tensorMap _ _).app W (((nativePullbackTensor (a ≫ p)).comparison L M).hom.app W
      (localPullback (a ≫ p) _ U (localTensor L M U s t)))
  rw [← localPullbackOn_self, k, map_localPullbackOn, comparison_apply,
    comparison_apply, comparison_apply, localTensor_map]
  exact congrArg₂ (localTensor _ _ W) (comp_inv_localPullbackOn p le_rfl a h s).symm
    (comp_inv_localPullbackOn p le_rfl a h t).symm

/-- View an evaluation on the composite as a test section of the intermediate pullback. -/
def factor (p : Y ⟶ X) (a : Z ⟶ Y) (e : a ≫ p = q) (s : TestSection L q) :
    TestSection ((pullback p).obj L) a := (compare L a e).inv.app ⊤ s

/-- Factoring along a composite test is injective by
`ConcreteCategory.bijective_of_isIso` on the inverse comparison. -/
theorem factor_injective (L : X.Modules) (p : Y ⟶ X) (a : Z ⟶ Y) (e : a ≫ p = q) :
    Function.Injective (factor (L := L) p a e) :=
  (ConcreteCategory.bijective_of_isIso ((compare L a e).inv.app ⊤)).1

/-- For `a ≫ p = q`, factoring the restriction of a test section along `a` through `p` gives its
evaluation along `a`. -/
theorem factor_res (a : Z ⟶ Y) (e : a ≫ p = q) (s : TestSection L p) :
    factor p a e (res a e s) = eval a le_rfl s := by
  unfold factor res
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id]
  rfl

private theorem comparison_pair (s : TestSection L p) (t : TestSection M p) :
    ((nativePullbackTensor p).comparison L M).hom.app ⊤ (pair s t) =
      localTensor _ _ ⊤ s t := by
  unfold pair
  rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id]
  rfl

/-- For `a ≫ p = q` and tensor comparison data on `p`, the comparison on the test `a` sends a
pair factored through `p` to the pair of the factored sections. -/
theorem factor_pair (P : PullbackTensorData p) (a : Z ⟶ Y) (e : a ≫ p = q)
    (s : TestSection L q) (t : TestSection M q) :
    map a (P.comparison L M).hom (factor p a e (pair s t)) =
      pair (factor p a e s) (factor p a e t) := by
  subst q
  apply (ConcreteCategory.bijective_of_isIso
    (((nativePullbackTensor a).comparison ((pullback p).obj L) ((pullback p).obj M)).hom.app ⊤)).1
  change ((pullbackComp a p).inv.app (moduleTensor X L M) ≫
    (pullback a).map (P.comparison L M).hom ≫
    ((nativePullbackTensor a).comparison _ _).hom).app ⊤ (pair s t) = _
  rw [comparison_comp, Hom.comp_app, ConcreteCategory.comp_apply,
    comparison_pair, comparison_pair]
  exact localTensor_map ((pullbackComp a p).inv.app L) ((pullbackComp a p).inv.app M) s t

/-- Restricting a tensor pair along a map of tests gives the pair of the restricted sections. -/
theorem res_pair (a : Z ⟶ Y) (e : a ≫ p = q) (s : TestSection L p) (t : TestSection M p) :
    res a e (pair s t) = pair (res a e s) (res a e t) := by
  apply factor_injective _ p a e
  let P := nativePullbackTensor p
  apply (ConcreteCategory.bijective_of_isIso (((pullback a).map
    (P.comparison L M).hom).app ⊤)).1
  change map a _ _ = map a _ _
  rw [factor_pair P, factor_res, factor_res, factor_res,
    map_eval, comparison_pair, pair_eval]

end AlgebraicGeometry.Scheme.Modules.TestSection
