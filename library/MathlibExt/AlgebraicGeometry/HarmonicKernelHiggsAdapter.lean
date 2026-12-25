/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicFramePureTensors
public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModulesPluriharmonicHiggsIntegrable
public import MathlibExt.AlgebraicGeometry.HiggsSmoothRealizationModels
import MathlibExt.AlgebraicGeometry.HiggsReconstructionIsomorphisms
import MathlibExt.AlgebraicGeometry.ManifoldRationalChernModels

/-!
# The native Higgs object of the harmonic kernel

Expand both applications of theta in the holomorphic frame. The intervening
gauges cancel, giving the commutator in the original smooth frame.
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
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  [HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

namespace MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels

open Opposite
open scoped Matrix

variable {r : ℕ} {B : SmoothComplexBundle n M r} {h : HermitianMetric B} {A : SmoothConnection B}
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A] (T : TensorAssociatorSource (n := n) (M := M))
  (W : CotangentWedgeSource (n := n) (M := M)) (H : HarmonicHiggsModel B h A)
  (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain)

-- Reassociate a tensor with a one-form and wedge in each frame coordinate.
private theorem coordinates_wedge
    (t : (holomorphicTensor (holomorphicModule B h A) (holomorphicOmega 1)).val.obj (op U))
    (α : holomorphicFormModule (n := n) (M := M) U 1) (j : Fin r) :
    (H.tensorFrames x 2).coordinates U a
      (((tensorMap (𝟙 (holomorphicModule B h A)) W.map).val.app (op U)).hom
        (((T.iso (holomorphicModule B h A) (holomorphicOmega 1) (holomorphicOmega 1)).hom.val.app
          (op U)).hom (holomorphicTensorSection _ _ U t α))) j =
    (W.map.val.app (op U)).hom (holomorphicTensorSection _ _ U
      ((H.tensorFrames x 1).coordinates U a t j) α) := by
  let E := holomorphicModule B h A
  let Ω := holomorphicOmega (n := n) (M := M) 1
  let e := fun i : Fin r ↦ ((H.kernelFrames x).coordinates U a).symm (Pi.single i 1)
  let β := (H.tensorFrames x 1).coordinates U a t
  have ht : (∑ i, holomorphicTensorSection E Ω U (e i) (β i)) = t :=
    ((H.tensorFrames x 1).coordinates U a).injective
      ((H.tensorFrames x 1).coordinates_sum U a β)
  have hexpand : holomorphicTensorSection (holomorphicTensor E Ω) Ω U t α =
      ∑ i, holomorphicTensorSection (holomorphicTensor E Ω) Ω U
        (holomorphicTensorSection E Ω U (e i) (β i)) α := by
    rw [← ht]
    unfold holomorphicTensorSection
    rw [TensorProduct.sum_tmul, map_sum]
  rw [hexpand, map_sum, map_sum]
  refine Eq.trans ?_ (congrFun ((H.tensorFrames x 2).coordinates_sum U a fun i ↦
    (W.map.val.app (op U)).hom (holomorphicTensorSection Ω Ω U (β i) α)) j)
  apply congrArg (fun q ↦ (H.tensorFrames x 2).coordinates U a q j)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [T.normalized E Ω Ω U (e i) (β i) α, tensorMap_holomorphicTensorSection]
  rfl

-- The frame columns give G⁻¹D(u)G. The last G cancels against G⁻¹ in theta(s).
private theorem theta_product (s : holomorphicKernel B h A U) (y : U)
    (u v : Coordinates n) (j : Fin r) :
    let e := fun i : Fin r ↦ ((H.kernelFrames x).coordinates U a).symm (Pi.single i 1)
    let θ := fun z : holomorphicKernel B h A U ↦
      (H.tensorFrames x 1).coordinates U a ((H.theta.val.app (op U)).hom z)
    let D := extractedTheta B h A (H.frames x).originalFrame y.val
    ∑ i, ((θ (e i) j).val y) ![u] * ((θ s i).val y) ![v] =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ ((D u * D v) *ᵥ
        coordinateSection B (H.frames x).originalFrame U s.val y.val)) j := by
  intro e θ D
  let G := (H.frames x).gauge y.val
  let z := fun t : holomorphicKernel B h A U ↦
    coordinateSection B (H.frames x).originalFrame U t.val y.val
  have hG : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp
    ((H.frames x).invertible ⟨y.val, a y.property⟩)
  have he (i : Fin r) : z (e i) = G *ᵥ Pi.single i 1 := by
    have hi : G⁻¹ *ᵥ z (e i) = Pi.single i 1 := by
      funext k
      rw [← (H.kernelFrames x).formula U a (e i) y k]
      unfold e
      rw [LinearEquiv.apply_symm_apply]
      simp only [Pi.single_apply]
      split <;> rfl
    rw [← hi, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
  have hcol (i : Fin r) : ((θ (e i) j).val y) ![u] = (G⁻¹ * D u * G) j i := by
    rw [show ((θ (e i) j).val y) ![u] = (G⁻¹ *ᵥ (D u *ᵥ z (e i))) j from
      H.theta_formula x U a (e i) y u j, he, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one]
    rfl
  have hs (i : Fin r) : ((θ s i).val y) ![v] = (G⁻¹ *ᵥ (D v *ᵥ z s)) i :=
    H.theta_formula x U a s y v i
  simp_rw [hcol, hs]
  change ((G⁻¹ * D u * G) *ᵥ (G⁻¹ *ᵥ (D v *ᵥ z s))) j = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_right G _ hG,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec (z s)]

/-- For a harmonic Higgs model, a normalized tensor associator, and a normalized
cotangent wedge, the native square on every kernel section over an open inside
a model frame acts by the commutator of the two extracted theta matrices in
the original frame, followed by the inverse gauge. The formula holds at every
point, in every coordinate and for every pair of tangent vectors. -/
public theorem HarmonicHiggsModel.higgsSquare_formula (s : holomorphicKernel B h A U)
    (y : U) (u v : Coordinates n) (j : Fin r) :
    let D := extractedTheta B h A (H.frames x).originalFrame y.val
    (((H.tensorFrames x 2).coordinates U a
      (((higgsSquare T W H.theta).val.app (op U)).hom s) j).val y) ![u, v] =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ ((D u * D v - D v * D u) *ᵥ
        coordinateSection B (H.frames x).originalFrame U s.val y.val)) j := by
  intro D
  let E := holomorphicModule B h A
  let Ω := holomorphicOmega (n := n) (M := M) 1
  let e := fun i : Fin r ↦ ((H.kernelFrames x).coordinates U a).symm (Pi.single i 1)
  let t := (H.theta.val.app (op U)).hom s
  let α := (H.tensorFrames x 1).coordinates U a t
  have ht : (∑ i, holomorphicTensorSection E Ω U (e i) (α i)) = t :=
    ((H.tensorFrames x 1).coordinates U a).injective
      ((H.tensorFrames x 1).coordinates_sum U a α)
  change (((H.tensorFrames x 2).coordinates U a
    (((tensorMap (𝟙 E) W.map).val.app (op U)).hom
      (((T.iso E Ω Ω).hom.val.app (op U)).hom
        (((tensorMap H.theta (𝟙 Ω)).val.app (op U)).hom t))) j).val y) ![u, v] = _
  rw [← ht, map_sum, map_sum, map_sum, map_sum, Finset.sum_apply, Submodule.coe_sum,
    Finset.sum_apply, ContinuousAlternatingMap.sum_apply]
  rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Pi.sub_apply,
    ← theta_product H x U a s y u v j, ← theta_product H x U a s y v u j,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tensorMap_holomorphicTensorSection]
  let q := (H.theta.val.app (op U)).hom (e i)
  exact (congrArg (fun (β : holomorphicFormModule (n := n) (M := M) U 2) ↦ β.val y ![u, v])
    (coordinates_wedge T W H x U a q (α i) j)).trans
      (W.normalized U ((H.tensorFrames x 1).coordinates U a q j) (α i) y u v)

end MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels

@[expose] public noncomputable section

variable [IsManifold 𝓘(ℝ, Coordinates n) ∞ M]
  [ExteriorTheory ℝ (Coordinates n) M] [WedgeTheory n M]

/-- The exact harmonic theta and bar-kernel sheaf form the general native Higgs object. -/
def native_harmonic_kernel_higgs_adapter {r : ℕ} (B : SmoothComplexBundle n M r)
    (h : HermitianMetric B) (A : SmoothConnection B)
    [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
    [KernelSheafCondition B h A]
    (T : TensorAssociatorSource (n := n) (M := M))
    (W : CotangentWedgeSource (n := n) (M := M))
    (hh : IsPluriharmonic B h A) (H : HarmonicHiggsModel B h A) :
    HarmonicKernelHiggsAdapter (T := T) (W := W) B h A H := by
  have free : IsLocallyFreeRank (holomorphicModule B h A) r := by
    intro x
    refine ⟨(H.frames x).domain, (H.frames x).contains, ⟨(H.kernelFrames x).coordinates, ?_⟩⟩
    intro U V a b c s j
    exact Subtype.ext (funext fun y ↦ (H.kernelFrames x).restriction U V a b c s y j)
  let S : HiggsExteriorSquare B h A H :=
    ⟨higgsSquare T W H.theta, H.higgsSquare_formula T W⟩
  exact ⟨⟨holomorphicModule B h A, r, free, H.theta,
    pluriharmonic_higgs_integrable B h A hh H S⟩, rfl, rfl, HEq.rfl⟩
