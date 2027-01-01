/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsTensorCoordinates

/-!
# One-form matrices of a sheaf morphism

Apply the morphism to each column of a finite presentation. The chart expression for the
resulting matrix is obtained by applying a continuous linear map to the individual charted
one-forms. On overlaps the matrix acts on the left of coordinate vectors.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.AlgebraicGeometry.HiggsPresentationFrames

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

open scoped TensorProduct

variable [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]

open scoped Matrix.Norms.Elementwise

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)} (F : Frames E r)
  (i : Fin F.count) {U V : Opens M}

/-- For natural numbers `n` and `r`, evaluate an `r × r` array of continuous complex one-forms
on `Coordinates n` entrywise to obtain a continuous complex-linear map to `Matrices r`. -/
def assembleForms (n r : ℕ) :
    (Fin r → Fin r → Coordinates n [⋀^Fin 1]→L[ℂ] ℂ) →L[ℂ]
      Coordinates n →L[ℂ] Matrices r := by
  let L : (Coordinates n [⋀^Fin 1]→L[ℂ] ℂ) →ₗ[ℂ] (Coordinates n →L[ℂ] ℂ) :=
    { toFun := (ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates n) ℂ (0 : Fin 1)).symm
      map_add' := by intros; ext; rfl
      map_smul' := by intros; ext; rfl }
  letI : FiniteDimensional ℂ (Coordinates n [⋀^Fin 1]→L[ℂ] ℂ) :=
    FiniteDimensional.of_injective L
      (ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates n) ℂ (0 : Fin 1)).symm.injective
  exact LinearMap.toContinuousLinearMap {
    toFun := fun f ↦ LinearMap.toContinuousLinearMap {
      toFun := fun u ↦ Matrix.of fun j k ↦ f j k (fun _ ↦ u)
      map_add' := by
        intro u v
        ext j k
        exact map_add ((ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates n) ℂ
          (0 : Fin 1)).symm (f j k)) u v
      map_smul' := by
        intro c u
        ext j k
        exact map_smul ((ContinuousAlternatingMap.ofSubsingleton ℂ (Coordinates n) ℂ
          (0 : Fin 1)).symm (f j k)) c u }
    map_add' := by intros; ext u j k; rfl
    map_smul' := by intros; ext u j k; rfl }

variable [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  (θ : E ⟶ holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1))

/-- Given cotangent section calculus and gluing, sheafification with locally bijective units,
and a morphism `θ : E ⟶ E ⊗ Ω¹`, take the `j`th tensor coordinate of the image under `θ` of the
`k`th column of frame `i`. This is a holomorphic one-form on the frame domain. -/
def entries (j k : Fin r) :
    holomorphicFormModule (n := n) (M := M) (F.domain i) 1 :=
  F.tensorCoords (holomorphicOmega 1) i le_rfl
    ((θ.val.app (op (F.domain i))).hom (F.col i le_rfl k)) j

/-- For a map `θ` from `E` to its tensor with holomorphic one-forms, evaluate the columns of
frame `i` to obtain a complex-linear matrix-valued one-form, extended by zero off the frame. -/
public def field (x : M) : Coordinates n →L[ℂ] Matrices r := by
  classical
  exact if hx : x ∈ F.domain i then
    assembleForms n r (fun j k ↦ (F.entries i θ j k).val ⟨x, hx⟩)
  else 0

lemma field_entry (x : F.domain i) (u : Coordinates n) (j k : Fin r) :
    F.field i θ x.val u j k = ((F.entries i θ j k).val x) ![u] := by
  rw [field, dite_eq_left x.property]
  exact congrArg ((F.entries i θ j k).val x) (show (fun _ : Fin 1 ↦ u) = ![u] by
    funext l; fin_cases l; rfl)

/-- For a map `θ` into the sheafified tensor with one-forms, its matrix in frame `i` is smooth
over the complex field after pullback to each chart on the chart domain of that frame. -/
public theorem field_holomorphic (a : M) :
    ContDiffOn ℂ ∞ (holomorphicChartTheta F.bundle (fun i ↦ F.field i θ) i a)
      (chartDomain ℂ (Coordinates n) M (F.domain i) a) := by
  let f := fun z j k ↦ chartForm ℂ (Coordinates n) M (F.entries i θ j k).val a z
  have hd : ContDiffOn ℂ ∞ f (chartDomain ℂ (Coordinates n) M (F.domain i) a) :=
    contDiffOn_pi.mpr fun j ↦ contDiffOn_pi.mpr fun k ↦ (F.entries i θ j k).property a
  refine ((assembleForms n r).contDiff.comp_contDiffOn hd).congr ?_
  intro z hz
  erw [holomorphicChartTheta, dite_eq_left hz, field, dite_eq_left hz.2]
  ext u j k
  change _ = (chartForm ℂ (Coordinates n) M (F.entries i θ j k).val a z) (fun _ ↦ u)
  rw [chartForm, dite_eq_left hz]
  rfl

lemma entry_restrict (a : U ≤ F.domain i) (j k : Fin r) :
    F.tensorCoords (holomorphicOmega 1) i a
      ((θ.val.app (op U)).hom (F.col i a k)) j =
    res (holomorphicOmega 1) a (F.entries i θ j k) := by
  have e : (θ.val.app (op U)).hom (F.col i a k) =
      res (holomorphicTensor E (holomorphicOmega 1)) a
        ((θ.val.app (op (F.domain i))).hom (F.col i le_rfl k)) := by
    rw [← F.col_res i le_rfl a]
    exact PresheafOfModules.naturality_apply θ.val (homOfLE a).op _
  rw [e, F.tensor_res _ i le_rfl a]
  rfl

/-- On each subopen of frame `i`, the tensor coordinates of `θ` on any section evaluated at a
point and a tangent vector are given by multiplying the section coordinates by the one-form
matrix. -/
public theorem field_apply (a : U ≤ F.domain i) (s : E.val.obj (op U))
    (x : U) (u : Coordinates n) (j : Fin r) :
    ((F.tensorCoords (holomorphicOmega 1) i a
      ((θ.val.app (op U)).hom s) j).val x) ![u] =
      (F.field i θ x.val u *ᵥ F.vec i a s x) j := by
  conv_lhs => rw [← F.expansion i a s]
  rw [map_sum, map_sum, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [map_smul, map_smul, Pi.smul_apply, F.entry_restrict i θ a j k,
    F.field_entry i θ ⟨x.val, a x.property⟩, mul_comm]
  rfl

lemma tensor_transfer (j : Fin F.count) (a : U ≤ F.domain i) (b : U ≤ F.domain j)
    (z : (holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1)).val.obj (op U))
    (x : U) (u : Coordinates n) :
    (fun l ↦ ((F.tensorCoords (holomorphicOmega 1) j b z l).val x) ![u]) =
      F.changeMatrix i j x.val *ᵥ
        (fun k ↦ ((F.tensorCoords (holomorphicOmega 1) i a z k).val x) ![u]) := by
  funext l
  conv_lhs => rw [← F.tensor_expansion (holomorphicOmega 1) i a z]
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [tensor_pure, F.entry i j a b x]
  rfl

/-- For a morphism `θ` into the tensor with one-forms, the matrix in frame `j` at each point of
the overlap and on each tangent vector is the conjugate of that in frame `i` by the bundle
transition from `j` to `i`. -/
public theorem field_transition (j : Fin F.count) (x : M) (hx : x ∈ F.domain i ⊓ F.domain j)
    (u : Coordinates n) :
    F.field j θ x u = (transitionMatrix F.bundle i j x)⁻¹ * F.field i θ x u *
      transitionMatrix F.bundle i j x := by
  let U := F.domain i ⊓ F.domain j
  let y : U := ⟨x, hx⟩
  let a : U ≤ F.domain i := inf_le_left
  let b : U ≤ F.domain j := inf_le_right
  let G := F.changeMatrix j i x
  have he : F.field i θ x u * G = G * F.field j θ x u := by
    apply Matrix.ext_of_mulVec_single
    intro k
    let s := F.col j b k
    have e (p : Fin F.count) (c : U ≤ F.domain p) :
        (fun l ↦ ((F.tensorCoords (holomorphicOmega 1) p c
          ((θ.val.app (op U)).hom s) l).val y) ![u]) =
        F.field p θ x u *ᵥ F.vec p c s y :=
      funext (F.field_apply p θ c s y u)
    have ht := F.tensor_transfer j i b a ((θ.val.app (op U)).hom s) y u
    rw [e i a, e j b, ← F.transfer j i b a s y, show F.vec j b s y = _ from F.vec_col j b k y,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at ht
    exact ht
  have hG := (Matrix.isUnit_iff_isUnit_det G).mp (F.unit_matrix j i x hx.2 hx.1)
  rw [F.transition]
  change _ = G⁻¹ * F.field i θ x u * G
  rw [Matrix.mul_assoc, he, Matrix.nonsing_inv_mul_cancel_left G _ hG]

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
