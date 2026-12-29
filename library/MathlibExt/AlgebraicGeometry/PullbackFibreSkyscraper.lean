/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.IsTensorProduct
import MathlibExt.AlgebraicGeometry.SphericalTwists.PullbackStalk

/-!
# Stalks of pullbacks of module sheaves

For a scheme morphism `f : Y ⟶ X`, a module sheaf `M` on `X`, and `y : Y`,
the pullback map on stalks exhibits the stalk of the pullback at `y` as the
extension of scalars of the stalk of `M` at `f y` along `f.stalkMap y`.
For any module over the local ring at `y`, a map from the stalk of `M` at `f y`
semilinear along this ring map extends by `exists_extend` to a linear map from
the pullback stalk. The spanning result `span_pullbackStalkMap` gives uniqueness.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PullbackStalk
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{0}} (f : Y ⟶ X) (M : X.Modules) (y : Y)

local notation "N" => Functor.obj (pullback f) M
local notation "Oₓ" => X.presheaf.stalk (f y)
local notation "Oᵧ" => Y.presheaf.stalk y
local notation "Mₓ" => TopCat.Presheaf.stalk M.val.presheaf (f y)
local notation "Pᵧ" => TopCat.Presheaf.stalk (PresheafOfModules.presheaf (SheafOfModules.val N)) y
local notation "η" => NatTrans.app (Adjunction.unit (pullbackPushforwardAdjunction f)) M

local instance stalkAlgebra : Algebra Oₓ Oᵧ := (f.stalkMap y).hom.toAlgebra
local instance stalkModule : Module Oₓ ↑Pᵧ := Module.compHom _ (f.stalkMap y).hom
local instance stalkTower : IsScalarTower Oₓ Oᵧ ↑Pᵧ := IsScalarTower.of_compHom _ _ _

private lemma pullbackStalkMap_isBaseChange :
    IsBaseChange Oᵧ ({ pullbackStalkMap f y M with
      map_smul' := pullbackStalkMap_smul f y M } : ↑Mₓ →ₗ[Oₓ] ↑Pᵧ) := by
  apply IsBaseChange.of_lift_unique
  intro Q _ _ _ _ g
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup Oᵧ
  obtain ⟨u, hu⟩ := exists_extend f y M g.toAddMonoidHom (fun r m ↦
    (g.map_smul r m).trans (IsScalarTower.algebraMap_smul Oᵧ r (g m)).symm)
  refine ⟨u, LinearMap.ext hu, ?_⟩
  intro v hv
  exact LinearMap.ext_on_range (span_pullbackStalkMap f y M) fun m ↦
    (LinearMap.congr_fun hv m).trans (hu m).symm

/-- For a morphism of schemes `f : Y ⟶ X`, a sheaf of modules `M` on `X`, and `y : Y`,
the stalk of the pullback at `y` is the scalar extension of the stalk at `f y`
along the local ring map `f.stalkMap y`. -/
public def pullbackStalkEquiv :
    letI := (f.stalkMap y).hom.toAlgebra
    ↑Oᵧ ⊗[Oₓ] ↑Mₓ ≃ₗ[Oᵧ] ↑Pᵧ :=
  (pullbackStalkMap_isBaseChange f M y).equiv

/-- For a scheme morphism `f : Y ⟶ X`, a module sheaf `M` on `X`, a point `y : Y`, and
a section over an open `U` containing `f y`, `pullbackStalkEquiv` sends the tensor of any
scalar in the local ring at `y` with the section's germ at `f y` to that scalar times
the germ at `y` of the adjunction unit section on the preimage. -/
public lemma pullbackStalkEquiv_tmul (U : X.Opens) (h : f y ∈ U) (s : Γ(M,U)) (r : Oᵧ) :
    letI := (f.stalkMap y).hom.toAlgebra
    pullbackStalkEquiv f M y (r ⊗ₜ[Oₓ] M.presheaf.germ U (f y) h s) =
      r • TopCat.Presheaf.germ (N).val.presheaf (f ⁻¹ᵁ U) y h ((η).app U s) := by
  exact ((pullbackStalkMap_isBaseChange f M y).equiv_tmul r _).trans
    (congrArg (fun v : ↑Pᵧ ↦ r • v) (pullbackStalkMap_germ f y M U h s))

end AlgebraicGeometry.Scheme.Modules
