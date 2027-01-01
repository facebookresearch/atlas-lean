/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Tensor coordinates in a holomorphic frame

On every open in a kernel frame, sections of the sheaf tensor product with holomorphic
`p`-forms are tuples of `p`-forms. A pure tensor has components given by multiplication
by the corresponding kernel coordinates.
-/

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open scoped Manifold ContDiff TensorProduct

noncomputable section

-- On a domain where the presheaf is already a product of sheaves, the unit is bijective.
private theorem bijectiveOnFrame {M : Type} [TopologicalSpace M] {ι : Type}
    {J : GrothendieckTopology (Opens M)} [HasSheafify J AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}] (P Q : (Opens M)ᵒᵖ ⥤ AddCommGrpCat.{0})
    (hQ : Presheaf.IsSheaf J Q) (D : Opens M)
    (e : ∀ U : Opens M, U ≤ D → P.obj (op U) ≃ (ι → Q.obj (op U)))
    (res : ∀ {U V : Opens M} (a : U ≤ D) (f : V ⟶ U) (t : P.obj (op U)) (i : ι),
      e V (f.le.trans a) (P.map f.op t) i = Q.map f.op (e U a t i))
    (U : Opens M) (a : U ≤ D) : Function.Bijective ((toSheafify J P).app (op U)) := by
  let η := toSheafify J P
  rw [Presheaf.isSheaf_iff_isSheaf_forget J Q (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at hQ
  have inj (V : Opens M) (b : V ≤ D) : Function.Injective (η.app (op V)) := by
    intro s t h
    apply (e V b).injective
    funext i
    apply (hQ _ (Presheaf.equalizerSieve_mem J η s t h)).isSeparatedFor.ext
    intro W f hf
    exact (res b f s i).symm.trans ((congrArg (fun z => e W (f.le.trans b) z i) hf).trans
      (res b f t i))
  refine ⟨inj U a, ?_⟩
  intro s
  let S := Presheaf.imageSieve η s
  have hS : S ∈ J U := Presheaf.imageSieve_mem J η s
  let x (i : ι) : Presieve.FamilyOfElements (Q ⋙ forget AddCommGrpCat) S.arrows :=
    fun V f hf => e V (f.le.trans a) (Presheaf.localPreimage η s f hf) i
  have hx (i : ι) : (x i).Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V W f g hf
    refine Eq.trans ?_ (res (f.le.trans a) g (Presheaf.localPreimage η s f hf) i)
    apply congrArg (fun z => e W (g.le.trans (f.le.trans a)) z i)
    apply inj W (g.le.trans (f.le.trans a))
    rw [Presheaf.app_localPreimage, NatTrans.naturality_apply, Presheaf.app_localPreimage,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  let t := (e U a).symm (fun i => (hQ S hS).amalgamate (x i) (hx i))
  refine ⟨t, ?_⟩
  have h := ((presheafToSheaf J AddCommGrpCat).obj P).property
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat),
    isSheaf_iff_isSheaf_of_type] at h
  apply (h S hS).isSeparatedFor.ext
  intro V f hf
  have ht : P.map f.op t = Presheaf.localPreimage η s f hf := by
    apply (e V (f.le.trans a)).injective
    funext i
    rw [res a, show e U a t = _ from (e U a).apply_symm_apply _]
    exact (hQ S hS).valid_glue (hx i) f hf
  exact (η.naturality_apply f.op t).symm.trans
    ((congrArg (η.app (op V)) ht).trans (Presheaf.app_localPreimage η s f hf))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [KernelSheafCondition B h A]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

section

variable {x : M} {F : LocalHolomorphicFrame B h A x} (C : KernelFrameModel B h A F) (p : ℕ)

private def tensorCoordinates (U : Opens M) (a : U ≤ F.domain) :
    holomorphicKernel B h A U ⊗[HolomorphicScalars (n := n) U]
      holomorphicFormModule (n := n) U p ≃ₗ[HolomorphicScalars (n := n) U]
        (Fin r → holomorphicFormModule (n := n) U p) :=
  TensorProduct.congr (C.coordinates U a) (LinearEquiv.refl _ _) ≪≫ₗ
    TensorProduct.piLeft _ _ (fun _ : Fin r => HolomorphicScalars (n := n) U) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ => TensorProduct.lid _ _

omit [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}] in
private theorem tensorCoordinates_res {U V : Opens M} (a : U ≤ F.domain) (f : V ⟶ U)
    (t : holomorphicKernel B h A U ⊗[HolomorphicScalars (n := n) U]
      holomorphicFormModule (n := n) U p) (j : Fin r) :
    tensorCoordinates B h A C p V (f.le.trans a)
      ((holomorphicPresheafTensor (holomorphicModule B h A)
        (holomorphicOmega (n := n) (M := M) p)).presheaf.map f.op t) j =
      formRestriction f.le p (tensorCoordinates B h A C p U a t j) := by
  induction t using TensorProduct.inductionOn with
  | tmul s α =>
    apply Subtype.ext
    funext y
    change (C.coordinates V (f.le.trans a) (holomorphicRestriction B h A f.le s) j).val y •
      α.val ⟨y.val, f.le y.property⟩ =
      (C.coordinates U a s j).val ⟨y.val, f.le y.property⟩ • α.val ⟨y.val, f.le y.property⟩
    rw [C.restriction U V a (f.le.trans a) f.le s y j]
  | add u v hu hv => simp only [map_add, Pi.add_apply, hu, hv]

private def tensorUnitEquiv (U : Opens M) (a : U ≤ F.domain) :
    (holomorphicKernel B h A U ⊗[HolomorphicScalars (n := n) U]
      holomorphicFormModule (n := n) U p) ≃ₗ[HolomorphicScalars (n := n) U]
        (holomorphicTensor (holomorphicModule B h A)
          (holomorphicOmega (n := n) (M := M) p)).val.obj (op U) :=
  let P := holomorphicPresheafTensor (holomorphicModule B h A)
    (holomorphicOmega (n := n) (M := M) p)
  let η := (PresheafOfModules.sheafificationAdjunction
    (𝟙 (holomorphicStructureRing (n := n) (M := M)).obj)).unit.app P
  LinearEquiv.ofBijective (η.app (op U)).hom
    (bijectiveOnFrame P.presheaf (formModulePresheaf (n := n) (M := M) p).presheaf
      (CotangentSheafCondition.isSheaf (n := n) (M := M) p) F.domain
      (fun V b => (tensorCoordinates B h A C p V b).toEquiv)
      (tensorCoordinates_res B h A C p) U a)

end

/-- Native tensor/sheafification realizes these same finite free holomorphic frame coordinates. -/
public def harmonic_holomorphic_tensor_frame (x : M) (F : LocalHolomorphicFrame B h A x)
    (C : KernelFrameModel B h A F) (p : ℕ) : TensorFrameModel B h A C p where
  coordinates U a := (tensorUnitEquiv B h A C p U a).symm ≪≫ₗ tensorCoordinates B h A C p U a
  formula U a s α j := by
    change tensorCoordinates B h A C p U a ((tensorUnitEquiv B h A C p U a).symm
      (tensorUnitEquiv B h A C p U a (s ⊗ₜ[HolomorphicScalars (n := n) U] α))) j = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
