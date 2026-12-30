/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
import Mathlib.CategoryTheory.Sites.LocalProperties

/-!
# Local invertibility of the comparison with the harmonic kernel

In the harmonic frame the coordinate matrix of the comparison evaluates
to the inverse gauge. Its determinant is a unit over the whole frame open.
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry HarmonicHorizontalSheaves
open HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels HolomorphicCoefficientSheaves
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

private lemma isUnit_of_nonzero {U : Opens M} (f : HolomorphicScalars (n := n) U)
    (h : ∀ y : U, f.val y ≠ 0) : IsUnit f := by
  have hi : IsHolomorphic (Coordinates n) M (fun y : U ↦ (f.val y)⁻¹) := by
    intro a
    refine ((f.property a).inv ?_).congr ?_
    · intro z hz
      rw [chartFunction, dite_eq_left hz]
      exact h _
    · intro z hz
      simp only [chartFunction, hz, dite_eq_left, Pi.inv_apply]
  refine IsUnit.of_mul_eq_one (⟨_, hi⟩ : HolomorphicScalars (n := n) U) ?_
  exact Subtype.ext (funext fun y ↦ mul_inv_cancel₀ (h y))

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (S : HolomorphicSmoothInclusionSource (n := n) (M := M))
  (T : TensorAssociatorSource (n := n) (M := M)) (W : CotangentWedgeSource (n := n) (M := M))
  (E : HiggsModule T W) (R : HiggsRealization S E) (h : HermitianMetric R.physical.bundle)
  (C : ConnectionRealization R.physical.bundle
    (reconstructedConnection R.physical.bundle h R.geometry.value))
  [SectionCalculus R.physical.bundle (unitaryPart R.physical.bundle h C.connection)]
  [BarMultiplicationCalculus R.physical.bundle h C.connection]
  [KernelSheafCondition R.physical.bundle h C.connection]
  (H : HarmonicHiggsModel R.physical.bundle h C.connection)
  (b : E.module ⟶ holomorphicModule R.physical.bundle h C.connection)
  (hb : ∀ (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (s : E.module.val.obj (op U))
    (y : U) (j : Fin E.rank),
    ((H.kernelFrames x).coordinates U a ((b.val.app (op U)).hom s) j).val y =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ fun k ↦
        (R.coordinates (H.frames x).originalFrame U (a.trans (H.frames x).inFrame) s k).val y) j)

include hb in
private lemma bijective_on_frame (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) :
    Function.Bijective (b.val.app (op U)).hom := by
  let e := R.coordinates (H.frames x).originalFrame U (a.trans (H.frames x).inFrame)
  let k := (H.kernelFrames x).coordinates U a
  let f : E.module.val.obj (op U) →ₗ[HolomorphicScalars (n := n) U]
      holomorphicKernel R.physical.bundle h C.connection U := (b.val.app (op U)).hom
  let L := k.toLinearMap.comp (f.comp e.symm.toLinearMap)
  let P := LinearMap.toMatrix' L
  have hdet : IsUnit P.det := by
    apply isUnit_of_nonzero
    intro y
    let ev : HolomorphicScalars (n := n) U →+* ℂ :=
      (Pi.evalRingHom (fun _ : U ↦ ℂ) y).comp (holomorphicAlgebra (Coordinates n) M U).val.toRingHom
    have hP : ev.mapMatrix P = ((H.frames x).gauge y.val)⁻¹ := by
      ext i j
      change (L (Pi.single j 1) i).val y = _
      refine (hb x U a (e.symm (Pi.single j 1)) y i).trans ?_
      have hc : (fun l ↦ (e (e.symm (Pi.single j 1)) l).val y) =
          (Pi.single j 1 : Fin E.rank → ℂ) := by
        funext l
        rw [LinearEquiv.apply_symm_apply]
        simp only [Pi.single_apply]
        split <;> rfl
      change (((H.frames x).gauge y.val)⁻¹ *ᵥ
        fun l ↦ (e (e.symm (Pi.single j 1)) l).val y) i = _
      rw [hc, Matrix.mulVec_single_one]
      rfl
    change ev P.det ≠ 0
    rw [ev.map_det, hP]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr
      ((H.frames x).invertible ⟨y.val, a y.property⟩))).ne_zero
  have hL : Function.Bijective L := by
    have hmul : Function.Bijective P.mulVec := by
      refine ⟨Matrix.mulVec_injective_of_isUnit ((P.isUnit_iff_isUnit_det).mpr hdet), ?_⟩
      intro v
      exact ⟨P⁻¹ *ᵥ v, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet,
        Matrix.one_mulVec]⟩
    have heq : P.mulVec = fun v ↦ L v := funext (LinearMap.toMatrix'_mulVec L)
    rw [heq] at hmul
    exact hmul
  apply (Function.Bijective.of_comp_iff _ e.symm.bijective).mp
  exact (Function.Bijective.of_comp_iff' k.bijective _).mp hL

include hb in
/-- Let a morphism from a realized Higgs module to the bar kernel of the reconstructed
connection have the following coordinates on every open inside each harmonic frame.
For every section, its kernel coordinates at each point are the inverse gauge applied
to its physical frame coordinates. Then the morphism is an isomorphism, by
`Sheaf.isIso_of_coversTop` on the underlying sheaves of additive groups. -/
public theorem isIso_of_kernel_coordinates : IsIso b := by
  rw [← isIso_iff_of_reflects_iso b (SheafOfModules.toSheaf _)]
  have cover : (Opens.grothendieckTopology M).CoversTop (fun x ↦ (H.frames x).domain) := by
    intro U
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    exact ⟨U ⊓ (H.frames x).domain, homOfLE inf_le_left, ⟨x, ⟨homOfLE inf_le_right⟩⟩,
      hx, (H.frames x).contains⟩
  apply Sheaf.isIso_of_coversTop cover
  intro x
  rw [← ObjectProperty.isIso_hom_iff, NatTrans.isIso_iff_isIso_app]
  intro V
  rw [ConcreteCategory.isIso_iff_bijective]
  exact bijective_on_frame S T W E R h C H b hb x V.unop.left V.unop.hom.le

end MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
