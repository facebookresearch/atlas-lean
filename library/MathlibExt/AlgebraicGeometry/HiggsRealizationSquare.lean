/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HiggsOneFormMatrices
import MathlibExt.AlgebraicGeometry.HarmonicFramePureTensors

/-!
# The sheaf Higgs square in holomorphic frames

The associator identifies the two bracketings on pure sections. After evaluating the
normalized wedge, the two terms of the alternating product have the orders of multiplication
in the matrix commutator.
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

/-- The sheafification unit takes `TensorProduct.sum_tmul` to the corresponding sum of pure
sections. -/
lemma sum_pure {E G : HolomorphicModules (n := n) (M := M)} (U : Opens M) {r : ℕ}
    (s : Fin r → E.val.obj (op U)) (t : G.val.obj (op U)) :
    holomorphicTensorSection E G U (∑ k, s k) t =
      ∑ k, holomorphicTensorSection E G U (s k) t := by
  unfold holomorphicTensorSection
  rw [TensorProduct.sum_tmul, map_sum]

namespace Frames

variable {r : ℕ} {E : HolomorphicModules (n := n) (M := M)}
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  (F : Frames E r) (i : Fin F.count) {U : Opens M}
  (T : TensorAssociatorSource (n := n) (M := M))
  (W : CotangentWedgeSource (n := n) (M := M))
  (θ : E ⟶ holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1))

/-- Given cotangent section calculus and gluing and sheafification with locally bijective
units, use the associator `T` and wedge `W` to map `(E ⊗ Ω¹) ⊗ Ω¹` to `E ⊗ Ω²` for a
holomorphic module `E`. -/
def wedgeAfter (E : HolomorphicModules (n := n) (M := M)) :
    holomorphicTensor (holomorphicTensor E (holomorphicOmega 1)) (holomorphicOmega 1) ⟶
      holomorphicTensor E (holomorphicOmega 2) :=
  (T.iso E (holomorphicOmega 1) (holomorphicOmega 1)).hom ≫
    HolomorphicSheafHiggsModels.tensorMap (𝟙 E) W.map

lemma wedge_column (a : U ≤ F.domain i) (k j : Fin r)
    (α β : holomorphicFormModule (n := n) (M := M) U 1) :
    F.tensorCoords (holomorphicOmega 2) i a
      (((wedgeAfter T W E).val.app (op U)).hom
        (holomorphicTensorSection (holomorphicTensor E (holomorphicOmega 1))
          (holomorphicOmega 1) U
          (holomorphicTensorSection E (holomorphicOmega 1) U (F.col i a k) α) β)) j =
      (Pi.single k 1 : Fin r → HolomorphicScalars (n := n) U) j •
        ((W.map.val.app (op U)).hom
          (holomorphicTensorSection (holomorphicOmega 1) (holomorphicOmega 1) U α β)) := by
  unfold wedgeAfter
  change F.tensorCoords (holomorphicOmega 2) i a
    (((HolomorphicSheafHiggsModels.tensorMap (𝟙 E) W.map).val.app (op U)).hom
      (((T.iso E (holomorphicOmega 1) (holomorphicOmega 1)).hom.val.app (op U)).hom _)) j = _
  rw [T.normalized, tensorMap_holomorphicTensorSection, F.tensor_pure]
  erw [F.coords_col i a k]

lemma wedge_tensor (a : U ≤ F.domain i)
    (z : (holomorphicTensor E (holomorphicOmega (n := n) (M := M) 1)).val.obj (op U))
    (β : holomorphicFormModule (n := n) (M := M) U 1) (j : Fin r) :
    F.tensorCoords (holomorphicOmega 2) i a
      (((wedgeAfter T W E).val.app (op U)).hom
        (holomorphicTensorSection (holomorphicTensor E (holomorphicOmega 1))
          (holomorphicOmega 1) U z β)) j =
      ((W.map.val.app (op U)).hom
        (holomorphicTensorSection (holomorphicOmega 1) (holomorphicOmega 1) U
          (F.tensorCoords (holomorphicOmega 1) i a z j) β)) := by
  conv_lhs => rw [← F.tensor_expansion (holomorphicOmega 1) i a z]
  rw [sum_pure, map_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [wedge_column, Pi.single_eq_same, one_smul]
  · intro k _ hkj
    rw [wedge_column, Pi.single_eq_of_ne (Ne.symm hkj), zero_smul]
  · simp

/-- Given cotangent section calculus and gluing, sheafification with locally bijective units,
and `θ : E ⟶ E ⊗ Ω¹`, map `E ⊗ Ω¹` to `E ⊗ Ω²` by applying `θ` to the first factor, reassociating
with `T`, and wedging the two one-form factors with `W`. -/
def afterTheta :
    holomorphicTensor E (holomorphicOmega 1) ⟶ holomorphicTensor E (holomorphicOmega 2) :=
  HolomorphicSheafHiggsModels.tensorMap θ (𝟙 _) ≫ wedgeAfter T W E

lemma on_pure (a : U ≤ F.domain i) (s : E.val.obj (op U))
    (β : holomorphicFormModule (n := n) (M := M) U 1)
    (x : U) (u v : Coordinates n) (j : Fin r) :
    ((F.tensorCoords (holomorphicOmega 2) i a
      (((afterTheta T W θ).val.app (op U)).hom
        (holomorphicTensorSection E (holomorphicOmega 1) U s β)) j).val x) ![u, v] =
      (F.field i θ x.val u *ᵥ F.vec i a s x) j * β.val x ![v] -
      (F.field i θ x.val v *ᵥ F.vec i a s x) j * β.val x ![u] := by
  change ((F.tensorCoords (holomorphicOmega 2) i a
    (((wedgeAfter T W E).val.app (op U)).hom
      (((HolomorphicSheafHiggsModels.tensorMap θ (𝟙 (holomorphicOmega 1))).val.app
        (op U)).hom (holomorphicTensorSection E (holomorphicOmega 1) U s β))) j).val x)
      ![u, v] = _
  rw [tensorMap_holomorphicTensorSection, wedge_tensor, W.normalized, field_apply, field_apply]
  rfl

/-- For any one-form morphism `θ` and normalized associator `T` and wedge `W`, evaluate the
sheaf square on any section over a subopen of frame `i`. At every point and pair of tangent
vectors its coordinates equal the commutator applied to the section coordinates. -/
public theorem square_apply (a : U ≤ F.domain i) (s : E.val.obj (op U))
    (x : U) (u v : Coordinates n) (j : Fin r) :
    ((F.tensorCoords (holomorphicOmega 2) i a
      (((higgsSquare T W θ).val.app (op U)).hom s) j).val x) ![u, v] =
      ((F.field i θ x.val u * F.field i θ x.val v -
        F.field i θ x.val v * F.field i θ x.val u) *ᵥ F.vec i a s x) j := by
  change ((F.tensorCoords (holomorphicOmega 2) i a
    (((afterTheta T W θ).val.app (op U)).hom ((θ.val.app (op U)).hom s)) j).val x) ![u, v] = _
  conv_lhs => rw [← F.tensor_expansion (holomorphicOmega 1) i a ((θ.val.app (op U)).hom s)]
  rw [map_sum, map_sum, Finset.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    ContinuousAlternatingMap.sum_apply, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Pi.sub_apply]
  change _ = (∑ k, F.field i θ x.val u j k * (F.field i θ x.val v *ᵥ F.vec i a s x) k) -
    ∑ k, F.field i θ x.val v j k * (F.field i θ x.val u *ᵥ F.vec i a s x) k
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [on_pure, field_apply, field_apply, F.vec_col, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one]
  rfl

/-- If the sheaf square of `θ` for the given normalized associator `T` and wedge `W` vanishes,
its matrices commute at each point of each frame on every pair of tangent vectors. -/
public theorem field_integrable (h : higgsSquare T W θ = 0)
    (x : M) (hx : x ∈ F.domain i) (u v : Coordinates n) :
    F.field i θ x u * F.field i θ x v - F.field i θ x v * F.field i θ x u = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [Matrix.zero_mulVec]
  funext j
  have e := F.square_apply i T W θ le_rfl (F.col i le_rfl k) ⟨x, hx⟩ u v j
  rw [h, F.vec_col] at e
  have hz : ((0 : E ⟶ holomorphicTensor E (holomorphicOmega 2)).val.app
      (op (F.domain i))).hom (F.col i le_rfl k) = 0 := rfl
  rw [hz, map_zero] at e
  exact e.symm

end Frames

end MathlibExt.AlgebraicGeometry.HiggsPresentationFrames
