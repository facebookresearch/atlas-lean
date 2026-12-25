/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
import MathlibExt.AlgebraicGeometry.ReconstructionBarCoordinates

/-!
# Comparing the Higgs maps in physical and kernel frames

The adjoint of the smooth comparison lands in the bar kernel. In a harmonic
frame the inverse gauge acts on its section coordinates and also on the
coefficients of its one-form tensors. This identifies the two Higgs maps.
-/

set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels

open CategoryTheory TopologicalSpace Opposite
open KahlerClassGeometry SmoothHarmonicBundleGeometry
open HarmonicHorizontalSheaves HarmonicReconstructionInterfaces HarmonicHolomorphicModuleModels
open HarmonicHolomorphicFrameModels HolomorphicCotangentModuleModels HolomorphicSheafHiggsModels
open HiggsSmoothRealizationModels HolomorphicSmoothScalarModels
open HarmonicHolomorphicSectionKernels HolomorphicCoefficientSheaves ManifoldDifferentialForms
open scoped Manifold ContDiff Matrix

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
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

/-- For the scalar inclusion `S`, a realization `R` of `E`, a metric `h`, and a realization `C` of
the reconstructed connection with kernel module calculus, send each section into the bar kernel
by the scalar-extension unit followed by the smooth comparison of `R`. -/
public noncomputable def comparisonToKernel :
    E.module ⟶ holomorphicModule R.physical.bundle h C.connection := by
  letI := R.physical.calculus
  letI := R.physical.multiplication
  letI := R.physical.gluing
  let P := PresheafOfModules.pullbackPushforwardAdjunction (scalarPresheafMap S)
  let Q := PresheafOfModules.sheafificationAdjunction
    (𝟙 (smoothStructureRing (n := n) (M := M)).obj)
  let g := (P.comp Q).homEquiv E.module.val (smoothBundleModule R.physical.bundle)
    R.physical.comparison.hom
  let t (U : Opens M) (s : E.module.val.obj (op U)) : smoothSectionModule R.physical.bundle U :=
    (g.app (op U)).hom s
  have ht (U V : Opens M) (a : V ≤ U) (s : E.module.val.obj (op U)) :
      (t V ((E.module.val.map (homOfLE a).op).hom s)).val =
        restrictSection R.physical.bundle a (t U s).val :=
    congrArg (fun q : smoothSectionModule R.physical.bundle V ↦ q.val)
      (PresheafOfModules.naturality_apply g (homOfLE a).op s)
  have hk (U : Opens M) (s : E.module.val.obj (op U)) :
      IsBarHolomorphic R.physical.bundle h C.connection U (t U s).val := by
    apply barHolomorphic_of_coordinates R.physical.bundle h R.geometry C U _ (t U s).property
    intro i j
    let V := U ⊓ frameOpen R.physical.bundle i
    let r : V ≤ U := inf_le_left
    let s' := (E.module.val.map (homOfLE r).op).hom s
    have he : (fun y : V ↦ coordinateSection R.physical.bundle i U (t U s).val y.val j) =
        (R.coordinates i V inf_le_right s' j).val := by
      funext y
      rw [R.coordinates_normalized]
      change _ = coordinateSection R.physical.bundle i V (t V s').val y.val j
      rw [show (t V s').val = _ from ht U V r s]
      simp only [coordinateSection, dite_eq_left y.property, dite_eq_left (r y.property)]
      rfl
    rw [he]
    exact (R.coordinates i V inf_le_right s' j).property
  refine ⟨{ app := fun U ↦ ModuleCat.ofHom {
              toFun := fun s ↦ ⟨(t U.unop s).val, hk U.unop s⟩
              map_add' := ?_
              map_smul' := ?_ }
            naturality := ?_ }⟩
  · intro s s'
    apply Subtype.ext
    exact congrArg (fun q : smoothSectionModule R.physical.bundle U.unop ↦ q.val)
      (map_add (g.app U).hom s s')
  · intro f s
    apply Subtype.ext
    have e : t U.unop (f • s) = (S.map.hom.app U) f • t U.unop s := map_smul (g.app U).hom f s
    change (t U.unop (f • s)).val = _
    rw [e]
    funext y
    exact congrArg (fun c : ℂ ↦ c • (t U.unop s).val y) (S.normalized U.unop f y)
  · intro U V a
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    exact ht U.unop V.unop a.unop.le s

/-- For every section of `E` on any open, the underlying smooth section of the comparison with
the reconstructed kernel for `R`, `h`, and `C` is the physical realization of its scalar unit. -/
public theorem comparisonToKernel_apply :
    letI := R.physical.calculus
    letI := R.physical.multiplication
    letI := R.physical.gluing
    ∀ (U : Opens M) (s : E.module.val.obj (op U)),
    (((comparisonToKernel S T W E R h C).val.app (op U)).hom s).val =
      ((R.physical.comparison.hom.val.app (op U)).hom
        (smoothExtensionSection S E.module U s)).val := by
  intros
  rfl

private lemma original_coordinates (i : Fin R.physical.bundle.count) (U : Opens M)
    (a : U ≤ frameOpen R.physical.bundle i) (s : E.module.val.obj (op U)) (y : U) :
    coordinateSection R.physical.bundle i U
      (((comparisonToKernel S T W E R h C).val.app (op U)).hom s).val y.val =
      fun k ↦ (R.coordinates i U a s k).val y := by
  funext j
  rw [comparisonToKernel_apply, R.coordinates_normalized]

/-- On every open inside a frame of the harmonic model `H` for the reconstructed connection `C`,
the coordinates of the comparison at each point are the inverse gauge applied to the original
coordinates of the section in the corresponding physical frame of `R`. -/
public theorem comparisonToKernel_coordinates (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain)
    (s : E.module.val.obj (op U)) (y : U) (j : Fin E.rank) :
    ((H.kernelFrames x).coordinates U a
      (((comparisonToKernel S T W E R h C).val.app (op U)).hom s) j).val y =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ fun k ↦
        (R.coordinates (H.frames x).originalFrame U
          (a.trans (H.frames x).inFrame) s k).val y) j := by
  rw [KernelFrameModel.formula, original_coordinates S T W E R h C _ U
    (a.trans (H.frames x).inFrame) s y]

omit [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)] in
/-- Naturality of the sheafification unit (`NatTrans.naturality`) on pure tensors. -/
private lemma map_pure {E E' F F' : HolomorphicModules (n := n) (M := M)} (a : E ⟶ E') (b : F ⟶ F')
    (U : Opens M) (e : E.val.obj (op U)) (f : F.val.obj (op U)) :
    (((HolomorphicSheafHiggsModels.tensorMap a b).val.app (op U)).hom
      (holomorphicTensorSection E F U e f)) =
      holomorphicTensorSection E' F' U ((a.val.app (op U)).hom e) ((b.val.app (op U)).hom f) := by
  let K := PresheafOfModules.sheafificationAdjunction
    (𝟙 (holomorphicStructureRing (n := n) (M := M)).obj)
  let m : holomorphicPresheafTensor E F ⟶ holomorphicPresheafTensor E' F' :=
    PresheafOfModulesOfCommRing.Monoidal.tensorHom
      (R := holomorphicCommutativePresheaf (n := n) (M := M)) a.val b.val
  have h := K.unit.naturality m
  exact (congrArg (fun z ↦ ((PresheafOfModules.Hom.app z (op U)).hom
    (TensorProduct.tmul (HolomorphicScalars (n := n) U) e f))) h).symm

private lemma tensor_expansion (i : Fin R.physical.bundle.count) (U : Opens M)
    (a : U ≤ frameOpen R.physical.bundle i)
    (t : (holomorphicTensor E.module (holomorphicOmega (n := n) (M := M) 1)).val.obj (op U)) :
    (∑ j : Fin E.rank, holomorphicTensorSection E.module (holomorphicOmega 1) U
      ((R.coordinates i U a).symm (Pi.single j 1)) (R.tensorCoordinates i U a 1 t j)) = t := by
  apply (R.tensorCoordinates i U a 1).injective
  rw [map_sum]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [R.tensor_normalized, LinearEquiv.apply_symm_apply, Pi.single_eq_same]
    apply Subtype.ext
    funext y
    exact one_smul ℂ ((R.tensorCoordinates i U a 1 t j).val y)
  · intro k _ hkj
    rw [R.tensor_normalized, LinearEquiv.apply_symm_apply, Pi.single_eq_of_ne (Ne.symm hkj)]
    apply Subtype.ext
    funext y
    exact zero_smul ℂ ((R.tensorCoordinates i U a 1 t k).val y)
  · simp

private lemma mapped_tensor_coordinates (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain)
    (t : (holomorphicTensor E.module (holomorphicOmega (n := n) (M := M) 1)).val.obj (op U))
    (y : U) (u : Coordinates n) (j : Fin E.rank) :
    (((H.tensorFrames x 1).coordinates U a
      (((HolomorphicSheafHiggsModels.tensorMap (comparisonToKernel S T W E R h C)
        (𝟙 (holomorphicOmega 1))).val.app (op U)).hom t) j).val y) ![u] =
      (((H.frames x).gauge y.val)⁻¹ *ᵥ fun k ↦
        ((R.tensorCoordinates (H.frames x).originalFrame U
          (a.trans (H.frames x).inFrame) 1 t k).val y) ![u]) j := by
  let i := (H.frames x).originalFrame
  let b := a.trans (H.frames x).inFrame
  conv_lhs => rw [← tensor_expansion S T W E R i U b t]
  rw [map_sum, map_sum, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_pure]
  change (((H.tensorFrames x 1).coordinates U a
    (holomorphicTensorSection _ (holomorphicOmega 1) U _
      (R.tensorCoordinates i U b 1 t k)) j).val y) ![u] = _
  rw [TensorFrameModel.formula]
  change ((H.kernelFrames x).coordinates U a
    (((comparisonToKernel S T W E R h C).val.app (op U)).hom
      ((R.coordinates i U b).symm (Pi.single k 1))) j).val y *
    ((R.tensorCoordinates i U b 1 t k).val y) ![u] = _
  rw [comparisonToKernel_coordinates, LinearEquiv.apply_symm_apply]
  have he : (fun l ↦ ((Pi.single k 1 : Fin E.rank → HolomorphicScalars (n := n) U) l).val y) =
      (Pi.single k 1 : Fin E.rank → ℂ) := by
    funext l
    simp only [Pi.single_apply]
    split <;> rfl
  rw [he, Matrix.mulVec_single_one]
  rfl

private lemma theta_on_frame (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain)
    (s : E.module.val.obj (op U)) :
    (H.theta.val.app (op U)).hom (((comparisonToKernel S T W E R h C).val.app (op U)).hom s) =
      ((HolomorphicSheafHiggsModels.tensorMap (comparisonToKernel S T W E R h C)
        (𝟙 (holomorphicOmega 1))).val.app (op U)).hom ((E.theta.val.app (op U)).hom s) := by
  apply ((H.tensorFrames x 1).coordinates U a).injective
  refine funext fun j ↦ Subtype.ext (funext fun y ↦ ContinuousAlternatingMap.ext fun w ↦ ?_)
  have hw : w = ![w 0] := by funext i; fin_cases i; rfl
  rw [hw, mapped_tensor_coordinates, H.theta_formula]
  have hy := (H.frames x).inFrame (a y.property)
  rw [(reconstruction_components R.physical.bundle h R.geometry C
    (H.frames x).originalFrame y.val hy (w 0)).2,
    original_coordinates S T W E R h C _ U (a.trans (H.frames x).inFrame)]
  simp_rw [R.theta_normalized]

/-- For any harmonic model `H` of `C` reconstructed from the metric `h` and realization `R` of `E`,
the comparison with the bar kernel intertwines the two Higgs morphisms on the whole sheaf.
We use `Presheaf.IsSheaf.hom_ext_ofArrows` on the cover by the harmonic frames. -/
public theorem comparisonToKernel_theta :
    comparisonToKernel S T W E R h C ≫ H.theta =
      E.theta ≫ HolomorphicSheafHiggsModels.tensorMap (comparisonToKernel S T W E R h C)
        (𝟙 _) := by
  apply (SheafOfModules.toSheaf _).map_injective
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  let U := V.unop
  let f : ∀ x : U, (U ⊓ (H.frames x.val).domain : Opens M) ⟶ U :=
    fun _ ↦ homOfLE inf_le_left
  have hf : Sieve.ofArrows _ f ∈ Opens.grothendieckTopology M U := by
    rw [Opens.mem_grothendieckTopology]
    intro y hy
    exact ⟨_, _, Sieve.ofArrows_mk _ f (⟨y, hy⟩ : U), hy, (H.frames y).contains⟩
  refine (holomorphicTensor (holomorphicModule R.physical.bundle h C.connection)
    (holomorphicOmega 1)).isSheaf.hom_ext_ofArrows f hf ?_
  intro x
  erw [← NatTrans.naturality, ← NatTrans.naturality]
  congr 1
  ext s
  exact theta_on_frame S T W E R h C H x.val _ inf_le_right s

end MathlibExt.AlgebraicGeometry.HiggsKernelComparisonModels
