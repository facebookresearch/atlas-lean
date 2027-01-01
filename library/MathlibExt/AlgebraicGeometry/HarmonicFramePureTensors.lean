/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
public import MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels

/-!
# Pure tensors in a holomorphic frame of the harmonic kernel

On a frame domain the normalized tensor coordinates recover the coefficients
of a sum of pure sections, even after sheafification.
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry

open CategoryTheory Opposite TopologicalSpace
open KahlerClassGeometry SmoothHarmonicBundleGeometry HarmonicHorizontalSheaves
open HarmonicHolomorphicModuleModels HolomorphicCotangentModuleModels
open scoped Manifold ContDiff TensorProduct

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

namespace HolomorphicSheafHiggsModels

/-- For two morphisms of holomorphic module sheaves, the tensor map acts on a pure
section over any open by applying the two morphisms separately. This is
`NatTrans.naturality` for the unit of the module sheafification adjunction. -/
public theorem tensorMap_holomorphicTensorSection
    {E E' F F' : HolomorphicModules (n := n) (M := M)} (a : E ⟶ E') (b : F ⟶ F')
    (U : Opens M) (e : E.val.obj (op U)) (f : F.val.obj (op U)) :
    ((tensorMap a b).val.app (op U)).hom (holomorphicTensorSection E F U e f) =
      holomorphicTensorSection E' F' U ((a.val.app (op U)).hom e) ((b.val.app (op U)).hom f) := by
  let K := PresheafOfModules.sheafificationAdjunction
    (𝟙 (holomorphicStructureRing (n := n) (M := M)).obj)
  let m : holomorphicPresheafTensor E F ⟶ holomorphicPresheafTensor E' F' :=
    PresheafOfModulesOfCommRing.Monoidal.tensorHom
      (R := holomorphicCommutativePresheaf (n := n) (M := M)) a.val b.val
  exact (congrArg (fun z ↦ (PresheafOfModules.Hom.app z (op U)).hom
    (e ⊗ₜ[HolomorphicScalars (n := n) U] f))
    (K.unit.naturality m)).symm

end HolomorphicSheafHiggsModels

namespace HarmonicHolomorphicFrameModels

variable [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  {r : ℕ} {B : SmoothComplexBundle n M r} {h : HermitianMetric B} {A : SmoothConnection B}
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A]

/-- On any open inside a kernel frame, the tensor coordinates of the sum of the
frame sections tensored with holomorphic `p`-forms are those forms, in every
rank and degree. This follows from `TensorFrameModel.formula` on pure sections. -/
public theorem TensorFrameModel.coordinates_sum {x : M} {F : LocalHolomorphicFrame B h A x}
    {C : KernelFrameModel B h A F} {p : ℕ} (L : TensorFrameModel B h A C p)
    (U : Opens M) (b : U ≤ F.domain)
    (γ : Fin r → holomorphicFormModule (n := n) (M := M) U p) :
    L.coordinates U b (∑ i : Fin r, holomorphicTensorSection (holomorphicModule B h A)
      (holomorphicOmega p) U ((C.coordinates U b).symm (Pi.single i 1)) (γ i)) = γ := by
  rw [map_sum]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [L.formula, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
    exact one_smul (HolomorphicScalars (n := n) U) (γ j)
  · intro i _ hij
    rw [L.formula, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hij)]
    exact zero_smul (HolomorphicScalars (n := n) U) (γ i)

end HarmonicHolomorphicFrameModels

end MathlibExt.AlgebraicGeometry
