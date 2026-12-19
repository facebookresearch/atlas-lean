/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Functor.Derived.TwoStageResolutionCoefficients
public import MathlibExt.CategoryTheory.Functor.Derived.FunctorialResolutionComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.Data.ZMod.Basic

/-!
# Native composition models with a genuinely nonflat integral coefficient

Use $C=\operatorname{Module}(\mathbb Z)$ and the native tensor functor
$T(A)=A\otimes\mathbb Z/8$. Its coefficient module is proved nonflat.
The identity localization and its actual self-replacement structure give
canonical native right derived functors and two-stage model comparisons.
This client explicitly uses self-replacements; it makes no injectivity claim
about the chosen integral modules.

The original native comparison has identity readout in these models. Inner
source scalar $n$ gives the actual two-stage coefficient map, read as
$T(n1_{\mathbb Z})$. A nonzero tensor element four is killed by the actual
scalar-two model coefficient, while scalar five gives a nonidentity model
isomorphism with the same map as its inverse. No tensor exactness or model
comparison outcome is an input.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open CategoryTheory.MonoidalCategory

namespace MathlibExtTest.NonflatIntegralCompositionModels

/-- **The original integral module category.**
The category is $C=\operatorname{Module}_{\mathbb Z}$ with carrier universe zero.

Source: derived here. -/
abbrev C := ModuleCat.{0} ℤ

/-- **The actual identity localization.**
The functor $I:C\to C$ is the native identity functor.

Source: derived here. -/
abbrev I : C ⥤ C := 𝟭 C

/-- **The original weak-equivalence class for this client.**
The class $W$ consists of native module isomorphisms, so $I$ is its native localization.

Source: derived here. -/
abbrev W : MorphismProperty C := MorphismProperty.isomorphisms C

/-- **The original integral coefficient module.**
The object $M=\mathbb Z/8$ carries the canonical integer module action.

Source: derived here. -/
abbrev M : C := ModuleCat.of ℤ (ZMod 8)

/-- **The actual native tensor coefficient functor.**
The functor $T$ is $A\mapsto A\otimes_{\mathbb Z}M$ with the original nonflat coefficient.

Source: derived here. -/
abbrev T : C ⥤ C := (tensoringRight C).obj M

/-- **The original regular source module.**
The object is $U=\mathbb Z$ with its native integer module structure.

Source: derived here. -/
abbrev regular : C := ModuleCat.of ℤ ℤ

/-- **The actual self-replacement localizer morphism.**
The morphism $\Phi:W\to W$ is the native identity localizer morphism.
Its model objects are the original modules, without an injectivity assertion.

Source: derived here. -/
abbrev Φ : LocalizerMorphism W W := LocalizerMorphism.id W

private theorem hasRF_identity (F : C ⥤ C) : F.HasRightDerivedFunctor W := by
  letI : F.IsRightDerivedFunctor (Functor.leftUnitor F).inv W := by
    constructor
    infer_instance
  exact Functor.HasRightDerivedFunctor.mk' (RF := F) (α := (Functor.leftUnitor F).inv)
    (L := I) (W := W)

private theorem self_structure : Φ.IsRightDerivabilityStructure := by
  apply rightDerivability_of_actualFunctorialResolutions Φ I (Functor.leftUnitor I).inv
  · intro X
    change IsIso ((Functor.leftUnitor I).inv.app X)
    infer_instance
  · ext X Y f
    rfl

private theorem self_derives (F : C ⥤ C) : Φ.Derives F := by
  intro X Y f hf
  letI : IsIso f := hf
  change IsIso (F.map f)
  infer_instance

private theorem self_model_map :
    totalRightDerivedCompositionModelMap I (Functor.leftUnitor T) (𝟙 regular) =
      𝟙 (T.obj regular) := by
  change (𝟙 (T.obj regular)) ≫ T.map (𝟙 regular) = 𝟙 (T.obj regular)
  rw [T.map_id, Category.id_comp]

/-- **The integral coefficient is genuinely nonflat.**
The module $\mathbb Z/8$ is not flat over $\mathbb Z$: its original nonzero
element one is killed by the nonzero integer eight. Native flatness would
make it torsion-free and force that element to vanish.

Source: derived here. -/
theorem coefficient_not_flat : ¬ Module.Flat ℤ (ZMod 8) := by
  intro h
  letI : Module.Flat ℤ (ZMod 8) := h
  letI : Module.IsTorsionFree ℤ (ZMod 8) := inferInstance
  have hz : (8 : ℤ) • (1 : ZMod 8) = 0 := by decide
  have h1 : (1 : ZMod 8) = 0 :=
    (smul_eq_zero_iff_right (by decide : (8 : ℤ) ≠ 0)).mp hz
  exact (by decide : (1 : ZMod 8) ≠ 0) h1

/-- **The actual native comparison has its original two-stage model readout.**
The map is $d^{-1}\circ\kappa_U\circ c_{13}(1_U)$ on the original tensor module.
The comparisons and inverse are earned from the actual self-replacement structure.

Source: derived here. -/
def nativeModelCompositionArrow : T.obj regular ⟶ T.obj regular := by
  letI : (I ⋙ I).HasRightDerivedFunctor W := hasRF_identity (I ⋙ I)
  letI : (T ⋙ I).HasRightDerivedFunctor W := hasRF_identity (T ⋙ I)
  letI : Φ.IsRightDerivabilityStructure := self_structure
  let d := totalRightDerivedTwoStageResolutionComparison I I I W W
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison I I I W W Φ Φ
    (self_derives (I ⋙ I)) (self_derives (T ⋙ I)) regular regular
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
  exact (totalRightDerivedResolutionComparison (T ⋙ I) I W
    (𝟙 regular) (by infer_instance) ≫
      (natTransOfIsRightDerivedFunctorComp (Functor.leftUnitor T) I I I W
        ((I ⋙ I).totalRightDerivedUnit I W)
        ((T ⋙ I).totalRightDerivedUnit I W)
        ((T ⋙ I).totalRightDerivedUnit I W)).app regular) ≫ inv d

/-- **The native comparison readout is the actual identity model map.**
The equation is $d^{-1}\kappa_Uc_{13}(1_U)=1_{T(U)}$.
It follows from the original model equation and its earned inverse, rather
than an assumed comparison isomorphism.

Source: derived here. -/
theorem nativeModelCompositionArrow_eq_identity : nativeModelCompositionArrow = 𝟙 _ := by
  letI : (I ⋙ I).HasRightDerivedFunctor W := hasRF_identity (I ⋙ I)
  letI : (T ⋙ I).HasRightDerivedFunctor W := hasRF_identity (T ⋙ I)
  letI : Φ.IsRightDerivabilityStructure := self_structure
  let d := totalRightDerivedTwoStageResolutionComparison I I I W W
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
  letI : IsIso d := isIso_totalRightDerivedTwoStageResolutionComparison I I I W W Φ Φ
    (self_derives (I ⋙ I)) (self_derives (T ⋙ I)) regular regular
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
  have h := totalRightDerivedCompositionModelMap_comparison
    I (Functor.leftUnitor T) I I W W (𝟙 regular) (by infer_instance)
    (𝟙 regular) (by infer_instance)
  change (totalRightDerivedResolutionComparison (T ⋙ I) I W (𝟙 regular) (by infer_instance) ≫
    (natTransOfIsRightDerivedFunctorComp (Functor.leftUnitor T) I I I W
      ((I ⋙ I).totalRightDerivedUnit I W) ((T ⋙ I).totalRightDerivedUnit I W)
      ((T ⋙ I).totalRightDerivedUnit I W)).app regular) ≫ inv d = 𝟙 _
  rw [h, self_model_map, Category.id_comp, IsIso.hom_inv_id]

/-- **Original inner scalar coefficients give the actual native two-stage model map.**
For $n\in\mathbb N$, the source coefficients are $n1_I$ and $1_T$.
Their native derived horizontal composite induces the actual model coefficient
on $T(U)$ through the original self-replacement maps.

Source: derived here. -/
def nativeModelCoefficient (n : ℕ) : T.obj regular ⟶ T.obj regular := by
  letI : (I ⋙ I).HasRightDerivedFunctor W := hasRF_identity (I ⋙ I)
  letI : (T ⋙ I).HasRightDerivedFunctor W := hasRF_identity (T ⋙ I)
  letI : Φ.IsRightDerivabilityStructure := self_structure
  let r₁₂ := rightDerivedNatTrans ((I ⋙ I).totalRightDerived I W)
    ((I ⋙ I).totalRightDerived I W) ((I ⋙ I).totalRightDerivedUnit I W)
    ((I ⋙ I).totalRightDerivedUnit I W) W (whiskerRight (n • 𝟙 I) I)
  let r₂₃ := rightDerivedNatTrans ((T ⋙ I).totalRightDerived I W)
    ((T ⋙ I).totalRightDerived I W) ((T ⋙ I).totalRightDerivedUnit I W)
    ((T ⋙ I).totalRightDerivedUnit I W) W (whiskerRight (𝟙 T) I)
  exact totalRightDerivedTwoStageCoefficientTransport I I I W W Φ Φ
    (self_derives (I ⋙ I)) (self_derives (I ⋙ I))
    (self_derives (T ⋙ I)) (self_derives (T ⋙ I)) (r₁₂ ◫ r₂₃)
    regular regular regular regular (𝟙 regular) (by infer_instance)
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
    (𝟙 regular) (by infer_instance)

/-- **The original model coefficient is read by the actual tensor source map.**
For every $n$, the native model coefficient equals $T(n1_U)$.
The canonical coefficient/model square and the proved identity model readout
give this equality without exactness of $T$.

Source: derived here. -/
theorem nativeModelCoefficient_eq_map (n : ℕ) :
    nativeModelCoefficient n = T.map (n • 𝟙 regular) := by
  letI : (I ⋙ I).HasRightDerivedFunctor W := hasRF_identity (I ⋙ I)
  letI : (T ⋙ I).HasRightDerivedFunctor W := hasRF_identity (T ⋙ I)
  letI : Φ.IsRightDerivabilityStructure := self_structure
  have hp : ((Functor.leftUnitor T).inv ≫ ((n • 𝟙 I) ◫ (𝟙 T)) ≫
      (Functor.leftUnitor T).hom).app regular = T.map (n • 𝟙 regular) := by
    change 𝟙 (T.obj regular) ≫
      ((T.map (n • 𝟙 regular) ≫ 𝟙 (T.obj regular)) ≫ 𝟙 (T.obj regular)) = _
    simp only [Category.id_comp, Category.comp_id]
  have hs := totalRightDerivedCompositionModelMap_coefficient_naturality
    I I I W W Φ Φ (self_derives (I ⋙ I)) (self_derives (I ⋙ I))
    (self_derives (T ⋙ I)) (self_derives (T ⋙ I))
    (self_derives (T ⋙ I)) (self_derives (T ⋙ I))
    (Functor.leftUnitor T) (Functor.leftUnitor T) (n • 𝟙 I) (𝟙 T)
    regular regular regular (𝟙 regular) (by infer_instance)
    (𝟙 regular) (by infer_instance) (𝟙 regular) (by infer_instance)
  change ((Functor.leftUnitor T).inv ≫ ((n • 𝟙 I) ◫ (𝟙 T)) ≫
      (Functor.leftUnitor T).hom).app regular ≫
    totalRightDerivedCompositionModelMap I (Functor.leftUnitor T) (𝟙 regular) =
    totalRightDerivedCompositionModelMap I (Functor.leftUnitor T) (𝟙 regular) ≫
      nativeModelCoefficient n at hs
  rw [hp, self_model_map, Category.comp_id, Category.id_comp] at hs
  exact hs.symm

/-- **The actual model coefficient has its original scalar value.**
For every $x\in T(U)$, $\mathcal C(n)(x)=nx$.
Native tensor functor additivity and the original coefficient equation prove the readout.

Source: derived here. -/
theorem nativeModelCoefficient_apply (n : ℕ) (x : T.obj regular) :
    (nativeModelCoefficient n).hom x = n • x := by
  rw [nativeModelCoefficient_eq_map, Functor.map_nsmul, Functor.map_id]
  simp only [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]

/-- **The original nonzero four-torsion tensor element.**
The element $z=4(1\otimes1)$ lies in the actual native tensor module $\mathbb Z\otimes\mathbb Z/8$.

Source: derived here. -/
def fourTensor : ℤ ⊗[ℤ] ZMod 8 := (4 : ℕ) • ((1 : ℤ) ⊗ₜ[ℤ] (1 : ZMod 8))

/-- **The actual four-torsion tensor element is nonzero.**
The native tensor unitor reads $z$ as four in $\mathbb Z/8$, which is nonzero.

Source: derived here. -/
theorem fourTensor_nonzero : fourTensor ≠ 0 := by
  intro h
  have hv := congrArg (TensorProduct.lid ℤ (ZMod 8)) h
  have h4 : (4 : ZMod 8) = 0 := by
    simpa only [fourTensor, map_nsmul, TensorProduct.lid_tmul, one_smul,
      map_zero, nsmul_eq_mul, mul_one] using hv
  exact (by decide : (4 : ZMod 8) ≠ 0) h4

/-- **Actual doubling kills the original nonzero tensor element.**
The native tensor unitor proves $2z=0$ from the original scalar equation
$2\cdot4=0$ in $\mathbb Z/8$.

Source: derived here. -/
theorem fourTensor_double_zero : (2 : ℕ) • fourTensor = 0 := by
  apply (TensorProduct.lid ℤ (ZMod 8)).injective
  simpa only [map_nsmul, fourTensor, TensorProduct.lid_tmul, one_smul, map_zero] using
    (by decide : (2 : ℕ) • ((4 : ℕ) • (1 : ZMod 8)) = 0)

/-- **The native model coefficient kills the original nonzero tensor element.**
The actual coefficient map satisfies $\mathcal C(2)(z)=0$.
This is an earned native-model readout over a proved nonflat integral coefficient.

Source: derived here. -/
theorem nativeModelCoefficient_two_four_zero : (nativeModelCoefficient 2).hom fourTensor = 0 := by
  rw [nativeModelCoefficient_apply]
  exact fourTensor_double_zero

/-- **The actual native model coefficient is nonmonic.**
The map $\mathcal C(2)$ is not a mono, because its actual readout kills $z\ne0$.

Source: derived here. -/
theorem nativeModelCoefficient_two_not_mono : ¬ Mono (nativeModelCoefficient 2) := by
  intro h
  have hi := (ModuleCat.mono_iff_injective _).mp h
  have hz : fourTensor = 0 := hi (by rw [nativeModelCoefficient_two_four_zero, map_zero])
  exact fourTensor_nonzero hz

private theorem scalar_five_twice_tensor (x : ℤ ⊗[ℤ] ZMod 8) :
    (5 : ℕ) • ((5 : ℕ) • x) = x := by
  apply (TensorProduct.lid ℤ (ZMod 8)).injective
  simpa only [map_nsmul] using
    (by decide : ∀ y : ZMod 8, (5 : ℕ) • ((5 : ℕ) • y) = y)
      ((TensorProduct.lid ℤ (ZMod 8)) x)

/-- **The actual scalar-five native model coefficient is an isomorphism.**
The isomorphism has hom and inverse both equal to $\mathcal C(5)$.
The original scalar equation $5^2=1$ on the tensor module proves both inverse laws.

Source: derived here. -/
def nativeModelCoefficientFiveIso : T.obj regular ≅ T.obj regular where
  hom := nativeModelCoefficient 5
  inv := nativeModelCoefficient 5
  hom_inv_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (nativeModelCoefficient 5).hom ((nativeModelCoefficient 5).hom x) = x
    simp only [nativeModelCoefficient_apply]
    exact scalar_five_twice_tensor x
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (nativeModelCoefficient 5).hom ((nativeModelCoefficient 5).hom x) = x
    simp only [nativeModelCoefficient_apply]
    exact scalar_five_twice_tensor x

end MathlibExtTest.NonflatIntegralCompositionModels
