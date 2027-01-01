/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.KernelThetaCompatibility
public import MathlibExt.AlgebraicGeometry.KernelRealizationLocalIso
import MathlibExt.AlgebraicGeometry.HiggsReconstructionIsomorphisms
import MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels

/-!
# The inverse Higgs kernel comparison

The physical realization identifies the original module with the bar kernel
of the reconstructed connection. Extending the inverse isomorphism to smooth
scalars gives the required comparison on every smooth section.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory TopologicalSpace
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.CoordinateFormIntegrals
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicReconstructionInterfaces
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicSheafHiggsModels
open MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels
open MathlibExt.AlgebraicGeometry.CoherentKahlerHiggsStability
open MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
open MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
open MathlibExt.AlgebraicGeometry.HiggsReconstructionIsomorphisms
open MathlibExt.AlgebraicGeometry.HarmonicChernWeilFormulas
open MathlibExt.AlgebraicGeometry.SmoothManifoldSingularModels
open MathlibExt.AlgebraicGeometry.RealDeRhamSingularModels
open MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels
open scoped Manifold ContDiff

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

namespace MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels

open Opposite

omit [IsManifold 𝓘(ℝ, Coordinates n) ∞ M] [CotangentSectionCalculus (n := n) (M := M)]
    [CotangentSheafCondition (n := n) (M := M)] in
/-- For the smooth scalar inclusion `S`, extending a morphism of holomorphic modules takes the
scalar-extension unit of any section over any open to the unit of its image, by
`NatTrans.naturality` for the unit of the composite adjunction. -/
public theorem smoothExtensionSection_naturality
    (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
    {F G : HolomorphicModules (n := n) (M := M)} (f : F ⟶ G) (U : Opens M)
    (s : F.val.obj (op U)) :
    (((smoothScalarExtension S).map f).val.app (op U)).hom (smoothExtensionSection S F U s) =
    smoothExtensionSection S G U ((f.val.app (op U)).hom s) := by
  let P := PresheafOfModules.pullbackPushforwardAdjunction (scalarPresheafMap S)
  let Q := PresheafOfModules.sheafificationAdjunction
    (𝟙 (smoothStructureRing (n := n) (M := M)).obj)
  have he := (P.comp Q).unit.naturality f.val
  exact (congrArg (fun z ↦ (PresheafOfModules.Hom.app z (op U)).hom s) he).symm

end MathlibExt.AlgebraicGeometry.HolomorphicSmoothScalarModels

open Opposite in
/-- The inverse comparison preserves the actual theta and the entire same smooth scalar realization. -/
@[expose] public noncomputable def native_inverse_higgs_kernel_comparison
    (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
    (T : TensorAssociatorSource (n := n) (M := M)) (W : CotangentWedgeSource (n := n) (M := M))
    (E : HiggsModule T W) (R : HiggsRealization S E) (h : HermitianMetric R.physical.bundle)
    (C : ConnectionRealization R.physical.bundle
      (reconstructedConnection R.physical.bundle h R.geometry.value))
    [SectionCalculus R.physical.bundle (unitaryPart R.physical.bundle h C.connection)]
    [BarMultiplicationCalculus R.physical.bundle h C.connection]
    [KernelSheafCondition R.physical.bundle h C.connection]
    (H : HarmonicHiggsModel R.physical.bundle h C.connection) :
    HiggsKernelComparison S E R h C H := by
  letI := R.physical.calculus
  letI := R.physical.multiplication
  letI := R.physical.gluing
  let K := holomorphicModule R.physical.bundle h C.connection
  let b := comparisonToKernel S T W E R h C
  have hb : IsIso b := isIso_of_kernel_coordinates S T W E R h C H b
    (comparisonToKernel_coordinates S T W E R h C H)
  let e : E.module ≅ K := asIso b
  let j := (smoothScalarExtension S).mapIso e.symm ≪≫ R.physical.comparison
  have hj : ∀ (U : Opens M) (s : holomorphicKernel R.physical.bundle h C.connection U),
      ((j.hom.val.app (op U)).hom (smoothExtensionSection S K U s)).val = s.val := by
    intro U s
    change ((R.physical.comparison.hom.val.app (op U)).hom
      ((((smoothScalarExtension S).map e.inv).val.app (op U)).hom
        (smoothExtensionSection S K U s))).val = _
    rw [smoothExtensionSection_naturality, ← comparisonToKernel_apply S T W E R h C]
    exact congrArg (fun z : K ⟶ K ↦ ((z.val.app (op U)).hom s).val) e.inv_hom_id
  refine ⟨⟨j, hj⟩, e, comparisonToKernel_theta S T W E R h C H, ?_⟩
  change (smoothScalarExtension S).map e.hom ≫
    (smoothScalarExtension S).map e.inv ≫ R.physical.comparison.hom = _
  exact ((smoothScalarExtension S).mapIso e).hom_inv_id_assoc R.physical.comparison.hom
