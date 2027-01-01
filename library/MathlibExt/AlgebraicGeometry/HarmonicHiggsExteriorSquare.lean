/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
import MathlibExt.Algebra.Category.ModuleCat.PresheafTensorLocality
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The exterior square of the normalized Higgs field

Wedge the two cotangent factors after applying the field to the bundle factor twice.
The sheafification adjunction extends this operation from pure tensors. In a holomorphic
frame the two possible orders of evaluation give the two products in the commutator.

Sources: `MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels` (normalization);
Carlos Simpson, *The Hodge filtration on nonabelian cohomology*, §2 (Higgs fields).
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicSectionKernels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open scoped Manifold ContDiff TensorProduct Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

namespace HarmonicHiggsExterior

private abbrev Cov (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℕ) :=
  E [⋀^Fin p]→L[ℂ] ℂ

private def wedge {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : Cov E 1) : Cov E 2 :=
  ContinuousAlternatingMap.alternatizeUncurryFin
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := E) (F := ℂ)
      (0 : Fin 1)).symm α).smulRight β)

private lemma wedge_apply {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : Cov E 1) (z : Fin 2 → E) : wedge α β z =
      α ![z 0] * β ![z 1] - α ![z 1] * β ![z 0] := by
  rw [wedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth z = ![z 1] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth z = ![z 0] := by funext i; fin_cases i; rfl
  simp only [h₀, h₁, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  change α (fun _ => z 0) * _ + -(α (fun _ => z 1) * _) = _
  have ha (u : E) : (fun _ : Fin 1 => u) = ![u] := by funext i; fin_cases i; rfl
  rw [ha, ha, sub_eq_add_neg]

private def wedgeLinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    Cov E 1 →ₗ[ℂ] Cov E 1 →ₗ[ℂ] Cov E 2 := by
  apply LinearMap.mk₂ ℂ wedge <;> intros <;> apply ContinuousAlternatingMap.ext <;> intro z <;>
    simp only [wedge_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      smul_eq_mul] <;> ring

private lemma wedge_natural {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (α β : Cov E 1) (L : E →L[ℂ] E) : (wedge α β).compContinuousLinearMap L =
      wedge (α.compContinuousLinearMap L) (β.compContinuousLinearMap L) := by
  ext w
  have h (x : E) : L ∘ ![x] = ![L x] := by funext i; fin_cases i; rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, wedge_apply,
    Function.comp_apply, h]

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M] [CotangentSectionCalculus (n := n) (M := M)]

private def wedgeSection {U : Opens M} (α β : holomorphicFormModule (n := n) U 1) :
    holomorphicFormModule (n := n) U 2 := by
  refine ⟨fun x => wedge (E := Coordinates n) (α.val x) (β.val x), fun a => ?_⟩
  let E := Coordinates n
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℂ) (E := E) (F := ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv
  have h₁ := L.toContinuousLinearMap.contDiff.comp_contDiffOn (α.property a)
  have h₂ := h₁.smulRight (β.property a)
  apply ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ E ℂ).contDiff.comp_contDiffOn
    h₂).congr
  intro z hz
  classical
  simp only [Function.comp_apply, chartForm, dite_eq_left hz]
  apply wedge_natural (E := Coordinates n)

variable [MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves.SheafCondition
    (Coordinates n) M]
  [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

local notation "Ω₁" => holomorphicOmega (n := n) (M := M) 1
local notation "Ω₂" => holomorphicOmega (n := n) (M := M) 2
local notation "𝒪ₕ" => holomorphicStructureRing (n := n) (M := M)
private abbrev tensorAdj := PresheafOfModules.sheafificationAdjunction (R := 𝒪ₕ) (𝟙 (𝒪ₕ).obj)
local notation "Adjₕ" => tensorAdj (n := n) (M := M)

local notation "tensorH" => holomorphicTensor (n := n) (M := M)
local notation "presheafTensorH" => holomorphicPresheafTensor (n := n) (M := M)
local notation "tensorSectionH" => holomorphicTensorSection (n := n) (M := M)

private def wedgeMorphism : presheafTensorH Ω₁ Ω₁ ⟶ (Ω₂).val where
  app X := by
    let ev (α : holomorphicFormModule (n := n) X.unop 1) (y : X.unop) : Cov (Coordinates n) 1 :=
      α.val y
    let scalar (c : HolomorphicScalars (n := n) X.unop) (y : X.unop) := c.val y
    refine ModuleCat.MonoidalCategory.tensorLift
      (M₁ := (Ω₁).val.obj X) (M₂ := (Ω₁).val.obj X) (M₃ := (Ω₂).val.obj X)
      (fun α β => wedgeSection (n := n) (U := X.unop) α β) ?_ ?_ ?_ ?_
    · intro α α' β
      exact Subtype.ext (funext fun y =>
        congrArg (· (ev β y)) (wedgeLinear.map_add (ev α y) (ev α' y)))
    · intro c α β
      exact Subtype.ext (funext fun y =>
        congrArg (· (ev β y)) (wedgeLinear.map_smul (scalar c y) (ev α y)))
    · intro α β β'
      exact Subtype.ext (funext fun y => (wedgeLinear (ev α y)).map_add (ev β y) (ev β' y))
    · intro c α β
      exact Subtype.ext (funext fun y => (wedgeLinear (ev α y)).map_smul (scalar c y) (ev β y))
  naturality {X Y} f := ModuleCat.MonoidalCategory.tensor_ext
    (M₁ := (Ω₁).val.obj X) (M₂ := (Ω₁).val.obj X) (fun α β => by
      apply Subtype.ext
      rfl)

private def liftTensor {E F G : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (b : presheafTensorH E F ⟶ G.val) :
    tensorH E F ⟶ G :=
  ((Adjₕ).homEquiv _ G).symm b

omit [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)] in
private lemma liftTensor_pure
    {E F G : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (b : presheafTensorH E F ⟶ G.val)
    (U : Opens M) (e : E.val.obj (op U)) (f : F.val.obj (op U)) :
    ((liftTensor (E := E) (F := F) (G := G) b).val.app (op U)).hom (tensorSectionH E F U e f) =
      (b.app (op U)).hom (e ⊗ₜ[HolomorphicScalars (n := n) U] f) := by
  have h := ((Adjₕ).homEquiv _ G).apply_symm_apply b
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun k => (k.app (op U)).hom (e ⊗ₜ[HolomorphicScalars (n := n) U] f)) h

-- Curry in the extra one-form: the target internal hom is a sheaf, so this operation
-- extends across the first tensor sheafification as well as the second.
private abbrev P (E : SheafOfModules.{0} 𝒪ₕ) :
    PresheafOfModulesOfCommRing.{0} (holomorphicCommutativePresheaf (n := n) (M := M)) := E.val

private def appendRaw (E : SheafOfModules.{0} 𝒪ₕ) :
    P Ω₁ ⊗ (P E ⊗ P Ω₁) ⟶ P (tensorH E Ω₂) :=
  (β_ _ _).hom ≫ (α_ _ _ _).hom ≫ (P E ◁ wedgeMorphism) ≫ (Adjₕ).unit.app _

private def append (E : SheafOfModules.{0} 𝒪ₕ) : tensorH E Ω₁ ⟶
    (⟨PresheafOfModules.ihom (P Ω₁) (P (tensorH E Ω₂)),
      PresheafOfModules.isSheaf_ihom _ _ (tensorH E Ω₂).isSheaf⟩ : SheafOfModules 𝒪ₕ) :=
  liftTensor (E := E) (F := Ω₁) (G := ⟨_, PresheafOfModules.isSheaf_ihom _ _
    (tensorH E Ω₂).isSheaf⟩) (PresheafOfModules.curry (appendRaw E))

private def applyField
    {E : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (θ : E ⟶ tensorH E Ω₁) : tensorH E Ω₁ ⟶
    tensorH E Ω₂ :=
  liftTensor (E := E) (F := Ω₁) (G := tensorH E Ω₂)
    ((β_ (P E) (P Ω₁)).hom ≫ PresheafOfModules.uncurry (θ.val ≫ (append E).val))

private def evalAppend
    {E : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (U : Opens M) (t : (tensorH E Ω₁).val.obj (op U))
    (α : holomorphicFormModule (n := n) U 1) : (tensorH E Ω₂).val.obj (op U) :=
  PresheafOfModules.ihomEval (((append E).val.app (op U)).hom t) α

private lemma applyField_pure
    {E : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (θ : E ⟶ tensorH E Ω₁) (U : Opens M)
    (e : E.val.obj (op U)) (α : holomorphicFormModule (n := n) U 1) :
    ((applyField θ).val.app (op U)).hom (tensorSectionH E Ω₁ U e α) =
      evalAppend (E := E) U ((θ.val.app (op U)).hom e) α :=
  liftTensor_pure (E := E) (F := Ω₁) (G := tensorH E Ω₂) _ U e α

private lemma evalAppend_pure
    {E : SheafOfModules.{0} (holomorphicStructureRing (n := n) (M := M))}
    (U : Opens M) (e : E.val.obj (op U))
    (α β : holomorphicFormModule (n := n) U 1) :
    evalAppend (E := E) U (tensorSectionH E Ω₁ U e α) β =
      tensorSectionH E Ω₂ U e (wedgeSection α β) := by
  unfold evalAppend append
  rw [liftTensor_pure]
  change (appendRaw E).app (op U)
    (β ⊗ₜ[HolomorphicScalars (n := n) U] ((P E ⊗ P Ω₁).restrictₛₗ (𝟙 (op U))
      (e ⊗ₜ[HolomorphicScalars (n := n) U] α))) = _
  rw [PresheafOfModules.restrictₛₗ_id_apply]
  rfl

variable {r : ℕ} {B : SmoothComplexBundle n M r} {h : HermitianMetric B} {A : SmoothConnection B}
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [KernelSheafCondition B h A] (H : HarmonicHiggsModel B h A)

local notation "ℰ" => holomorphicModule B h A
local notation "Ωₚ" p => holomorphicOmega (n := n) (M := M) p

private def frameEval (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    {p : ℕ} (w : Fin p → Coordinates n) :
    (tensorH ℰ (Ωₚ p)).val.obj (op U) →+ (Fin r → ℂ) where
  toFun t := fun j => (((H.tensorFrames x p).coordinates U a t j).val y) w
  map_zero' := by rw [map_zero]; rfl
  map_add' t t' := by rw [map_add]; rfl

private lemma frameEval_pure (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    {p : ℕ} (w : Fin p → Coordinates n) (e : holomorphicKernel B h A U)
    (α : holomorphicFormModule (n := n) U p) :
    frameEval H x U a y w (tensorSectionH ℰ (Ωₚ p) U e α) =
      α.val y w • (((H.frames x).gauge y.val)⁻¹ *ᵥ
        coordinateSection B (H.frames x).originalFrame U e.val y.val) := by
  funext j
  change (((H.tensorFrames x p).coordinates U a _ j).val y) w = _
  rw [(H.tensorFrames x p).formula]
  change ((H.kernelFrames x).coordinates U a e j).val y * α.val y w = _
  rw [(H.kernelFrames x).formula, mul_comm]
  rfl

private lemma frameEval_theta (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    (u : Coordinates n) (e : holomorphicKernel B h A U) :
    frameEval H x U a y ![u] ((H.theta.val.app (op U)).hom e) =
      ((H.frames x).gauge y.val)⁻¹ *ᵥ
        (extractedTheta B h A (H.frames x).originalFrame y.val u *ᵥ
          coordinateSection B (H.frames x).originalFrame U e.val y.val) :=
  funext (H.theta_formula x U a e y u)

-- On a frame domain every tensor section is a sum of pure sections, not merely
-- locally such a sum: use the inverse kernel coordinates on the standard basis.
private lemma frameInduction (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain)
    (p : ℕ) (pred : (tensorH ℰ (Ωₚ p)).val.obj (op U) → Prop) (h0 : pred 0)
    (plus : ∀ t t', pred t → pred t' → pred (t + t'))
    (pure : ∀ e α, pred (tensorSectionH ℰ (Ωₚ p) U e α)) (t) : pred t := by
  classical
  let b (i : Fin r) := ((H.kernelFrames x).coordinates U a).symm
    (Pi.single i (1 : HolomorphicScalars (n := n) U))
  let c := (H.tensorFrames x p).coordinates U a t
  have sum_eq : (∑ i, tensorSectionH ℰ (Ωₚ p) U (b i) (c i)) = t := by
    apply ((H.tensorFrames x p).coordinates U a).injective
    rw [map_sum]
    funext j
    simp only [Finset.sum_apply, TensorFrameModel.formula, b, LinearEquiv.apply_symm_apply]
    rw [Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
      apply Subtype.ext
      funext y
      exact one_smul ℂ _
    · intro i _ hij
      rw [Pi.single_eq_of_ne (Ne.symm hij)]
      apply Subtype.ext
      funext y
      exact zero_smul ℂ ((c i).val y)
    · simp
  rw [← sum_eq]
  exact Finset.sum_induction _ _ plus h0 (fun i _ => pure (b i) (c i))

private lemma frameEval_append (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    (u v : Coordinates n) (β : holomorphicFormModule (n := n) U 1)
    (t : (tensorH ℰ Ω₁).val.obj (op U)) :
    frameEval H x U a y ![u, v] (evalAppend (E := ℰ) U t β) =
      β.val y ![v] • frameEval H x U a y ![u] t - β.val y ![u] • frameEval H x U a y ![v] t := by
  apply frameInduction H x U a 1 _ _ _ _ t
  · have hz : evalAppend (E := ℰ) U 0 β = 0 := by
      unfold evalAppend
      rw [map_zero]
      rfl
    simp only [hz, map_zero, smul_zero, sub_zero]
  · intro t t' ht ht'
    have hadd : evalAppend (E := ℰ) U (t + t') β =
        evalAppend (E := ℰ) U t β + evalAppend (E := ℰ) U t' β := by
      unfold evalAppend
      rw [map_add, PresheafOfModules.ihomEval_add_right]
    rw [hadd, map_add, ht, ht', map_add, map_add, smul_add, smul_add]
    abel
  · intro e α
    rw [evalAppend_pure, frameEval_pure, frameEval_pure, frameEval_pure]
    change wedge (E := Coordinates n) (α.val y) (β.val y) ![u,v] • _ = _
    rw [wedge_apply]
    change (α.val y ![u] * β.val y ![v] - α.val y ![v] * β.val y ![u]) • _ = _
    rw [sub_smul, smul_smul, smul_smul, mul_comm (β.val y ![v]), mul_comm (β.val y ![u])]

private lemma cancelGauge (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    (z : Fin r → ℂ) : (H.frames x).gauge y.val *ᵥ (((H.frames x).gauge y.val)⁻¹ *ᵥ z) = z := by
  have hu := (H.frames x).invertible ⟨y.val, a y.property⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.one_mulVec]

private lemma frameEval_applyField (x : M) (U : Opens M) (a : U ≤ (H.frames x).domain) (y : U)
    (u v : Coordinates n) (t : (tensorH ℰ Ω₁).val.obj (op U)) :
    let Q := (H.frames x).gauge y.val
    let T := extractedTheta B h A (H.frames x).originalFrame y.val
    frameEval H x U a y ![u, v] (((applyField H.theta).val.app (op U)).hom t) =
      Q⁻¹ *ᵥ (T u *ᵥ (Q *ᵥ frameEval H x U a y ![v] t)) -
        Q⁻¹ *ᵥ (T v *ᵥ (Q *ᵥ frameEval H x U a y ![u] t)) := by
  dsimp only
  apply frameInduction H x U a 1 _ _ _ _ t
  · simp only [map_zero, Matrix.mulVec_zero, sub_zero]
  · intro t t' ht ht'
    simp only [map_add, Matrix.mulVec_add] at *
    rw [ht, ht']; abel
  · intro e α
    rw [applyField_pure, frameEval_append, frameEval_theta, frameEval_theta,
      frameEval_pure, frameEval_pure]
    simp only [Matrix.mulVec_smul, cancelGauge H x U a y]

end HarmonicHiggsExterior

open HarmonicHiggsExterior

public section

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  {r : ℕ}

variable [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [KernelSheafCondition B h A]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

/-- Construct the actual exterior-square map of this same normalized Higgs field. -/
def harmonic_higgs_exterior_square (H : HarmonicHiggsModel B h A) : HiggsExteriorSquare B h A H
where
  map := H.theta ≫ applyField H.theta
  formula x U a s y u v j := by
    have eq := frameEval_applyField H x U a y u v ((H.theta.val.app (op U)).hom s)
    dsimp only at eq
    rw [frameEval_theta, frameEval_theta, cancelGauge H x U a y, cancelGauge H x U a y] at eq
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact congrFun eq j

end
