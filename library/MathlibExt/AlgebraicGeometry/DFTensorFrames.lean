/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DFFrameRealization
public import MathlibExt.AlgebraicGeometry.DFLineMapDescent
public import MathlibExt.AlgebraicGeometry.DivisorPullbackTensors
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.SheafTensorSections
import MathlibExt.AlgebraicGeometry.GroupifiedDeligneFaltings.ChartSections

/-!
# Frames of native tensor products

Compute the action of tensor maps and the associator on pure sections. Use the left unit
to evaluate a tensor of section morphisms and transport global frames to the native tensor.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
@[expose] public noncomputable section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open MathlibExt.AlgebraicGeometry
open CoherentCurveLinearSeries AlgebraicLineBundleFamilies LineBundleTaskContracts
open GeometricHiggsFamilies NativeTensorComparisons ModuleTensorPullbackSections

namespace AlgebraicGeometry.Scheme.Modules.TestSection

universe u

variable {X Y Z : Scheme.{u}} {L M N L' M' : X.Modules} {U : X.Opens}
  {p : Y ⟶ X} {q : Z ⟶ X}

/-- The map formula `SheafTensorSections.tensorMap_tensorSection` in the
`Hom.app` and `localTensor` notation of chart morphisms. -/
theorem localTensor_map (φ : L ⟶ L') (ψ : M ⟶ M') (s : Γ(L, U)) (t : Γ(M, U)) :
    (tensorMap φ ψ).app U (localTensor L M U s t) =
      localTensor L' M' U (φ.app U s) (ψ.app U t) :=
  SheafTensorSections.tensorMap_tensorSection X L M U φ ψ s t

/-- The associator on `localTensor` over an open, by
`NativeTensorComparisons.tensorAssociator_hom_apply_tmul` at its opposite. -/
theorem localTensor_assoc (s : Γ(L, U)) (t : Γ(M, U)) (u : Γ(N, U)) :
    (tensorAssociator X L M N).hom.app U
        (localTensor _ N U (localTensor L M U s t) u) =
      localTensor L _ U s (localTensor M N U t u) :=
  tensorAssociator_hom_apply_tmul X L M N (op U) s t u

/-- The value of the tensor of two section morphisms is the local tensor of their global values. -/
theorem value_tensor (φ : Section L) (ψ : Section M) :
    value (tensorSection φ ψ) = localTensor L M ⊤ (value φ) (value ψ) := by
  let O := structureModule X
  have e : value (unitDiagonal X) =
      localTensor O O ⊤ (1 : Γ(X, ⊤)) (1 : Γ(X, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso ((tensorLeftUnit X O).hom.app ⊤)).1
    rw [FractionDescent.leftUnit_elem, one_smul]
    change (tensorLeftUnit X O).hom.app ⊤
      ((tensorLeftUnit X O).inv.app ⊤ (1 : Γ(X, ⊤))) = _
    rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.inv_hom_id]
    rfl
  rw [tensorSection, value_comp, e, localTensor_map]
  rfl

/-- The global unit frames the structure module on the whole scheme. -/
theorem frame_one (X : Scheme.{u}) :
    IsFrameOn (M := structureModule X) (1 : Γ(X, ⊤)) ⊤ := by
  intro V h _
  have he := res_value (𝟙 (structureModule X)) V
  change (structureModule X).presheaf.map (homOfLE h).op (1 : Γ(X, ⊤)) = (1 : Γ(X, V)) at he
  rw [he]
  exact (show (fun r : Γ(X, V) => r • (1 : Γ(X, V))) = id from funext mul_one).symm ▸
    Function.bijective_id

/-- The local tensor of two global frames is a global frame of the native tensor product,
by `IsFrameOn.tensorSections` on the top open and transport along `moduleTensorIso`. -/
theorem frame_tensor {s : Γ(L, ⊤)} {t : Γ(M, ⊤)}
    (hs : IsFrameOn s ⊤) (ht : IsFrameOn t ⊤) :
    IsFrameOn (localTensor L M ⊤ s t) ⊤ := by
  let e := moduleTensorIso L M
  have h := hs.tensorSections ht
  change IsFrameOn (e.hom.app ⊤ (localTensor L M ⊤ s t)) ⊤ at h
  have h' := isFrameOn_iso_app e.inv h
  rwa [← ConcreteCategory.comp_apply, ← Hom.comp_app, Iso.hom_inv_id, Hom.id_app,
    ConcreteCategory.id_apply] at h'

end AlgebraicGeometry.Scheme.Modules.TestSection
