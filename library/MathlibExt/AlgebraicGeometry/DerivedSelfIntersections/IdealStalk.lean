/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
public import MathlibExt.AlgebraicGeometry.Modules.UnitStalk
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Stalk of the ideal of a closed immersion

Taking a stalk of the kernel defining the ideal module gives
the kernel of the homomorphism of local rings at an image point.
The identification respects the inclusions into the unit modules.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory Limits _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] (x : X)

local notation "ρ" => (SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom :
  (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
    Functor.obj (pushforward i) (SheafOfModules.unit X.ringCatSheaf))

/-- A germ in the unit module at an image point of a closed
immersion vanishes in the pushforward exactly when its local ring
element belongs to the kernel of the stalk map. -/
theorem unitStalk_mem_ker (y : (stalk (i x)).obj (SheafOfModules.unit Y.ringCatSheaf)) :
    (unitStalkEquiv (i x)).symm y ∈ RingHom.ker (i.stalkMap x).hom ↔
      (stalk (i x)).map ρ y = 0 := by
  obtain ⟨a, rfl⟩ := (unitStalkEquiv (i x)).surjective y
  rw [LinearEquiv.symm_apply_apply, RingHom.mem_ker]
  let p := (pushforwardStalk x i).hom.app (SheafOfModules.unit X.ringCatSheaf)
  have hp : Function.Injective p := by
    exact ((pushforwardStalk x i).app (SheafOfModules.unit X.ringCatSheaf)).toLinearEquiv.injective
  have e := unitStalk_pushforward x i a
  exact ⟨fun h => hp (e.trans ((congrArg (unitStalkEquiv x) h).trans
      ((unitStalkEquiv x).map_zero.trans (map_zero p.hom).symm))),
    fun h => (unitStalkEquiv x).injective
      (e.symm.trans ((congrArg p h).trans ((map_zero p.hom).trans
        (unitStalkEquiv x).map_zero.symm)))⟩

/-- For a closed immersion, identify the ideal module stalk at an
image point with the kernel ideal in the ambient local ring. Apply
`ShortComplex.kernelSequence_exact` and `unitStalk_mem_ker`. -/
def idealStalkEquiv : (stalk (i x)).obj (idealModule i) ≃ₗ[Y.presheaf.stalk (i x)]
    RingHom.ker (i.stalkMap x).hom := by
  let g : (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
      (pushforward i).obj (SheafOfModules.unit X.ringCatSheaf) := ρ
  let a := (stalk (i x)).map (kernel.ι g)
  have hh (M N : Y.Modules) (v : M ⟶ N) :
      Mono ((stalk (i x)).map (kernel.ι v)) ∧
        LinearMap.range ((stalk (i x)).map (kernel.ι v)).hom =
          LinearMap.ker ((stalk (i x)).map v).hom :=
    ⟨inferInstance, ((ShortComplex.kernelSequence_exact v).map
      (stalk (i x))).moduleCat_range_eq_ker⟩
  let b := (unitStalkEquiv (i x)).symm
  let t := b.toLinearMap.comp a.hom
  have ht : Function.Injective t :=
    b.injective.comp ((ModuleCat.mono_iff_injective a).mp (hh _ _ g).1)
  refine (LinearEquiv.ofInjective t ht).trans (LinearEquiv.ofEq _ _ ?_)
  have he : LinearMap.range a.hom = LinearMap.ker ((stalk (i x)).map g).hom :=
    (hh _ _ g).2
  ext r
  obtain ⟨y, rfl⟩ := b.surjective r
  rw [unitStalk_mem_ker]
  change _ ↔ ((stalk (i x)).map g).hom y = 0
  rw [← LinearMap.mem_ker, ← he]
  exact ⟨fun ⟨z, hz⟩ => ⟨z, b.injective hz⟩, fun ⟨z, hz⟩ => ⟨z, congrArg b hz⟩⟩

/-- Under the two stalk equivalences the ideal inclusion of a
closed immersion is the subtype inclusion into the local ring,
by `LinearEquiv.apply_symm_apply`. -/
theorem idealStalkEquiv_apply (m : (stalk (i x)).obj (idealModule i)) :
    unitStalkEquiv (i x) (idealStalkEquiv i x m) =
      (stalk (i x)).map (kernel.ι ρ) m :=
  (unitStalkEquiv (i x)).apply_symm_apply ((stalk (i x)).map (kernel.ι ρ) m)

/-- For a closed immersion the multiples of the stalk ideal in
the ideal module stalk correspond to the square of that ideal,
by `Submodule.mem_smul_top_iff`. -/
theorem idealStalkEquiv_mem_sq (m : (stalk (i x)).obj (idealModule i)) :
    (idealStalkEquiv i x m : Y.presheaf.stalk (i x)) ∈ RingHom.ker (i.stalkMap x).hom ^ 2 ↔
      m ∈ RingHom.ker (i.stalkMap x).hom •
        (⊤ : Submodule (Y.presheaf.stalk (i x)) ((stalk (i x)).obj (idealModule i))) := by
  let e := idealStalkEquiv i x
  let I := RingHom.ker (i.stalkMap x).hom
  have he : Submodule.map e.toLinearMap (I • ⊤) = I • ⊤ := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  rw [sq, ← smul_eq_mul, ← Submodule.mem_smul_top_iff, ← he,
    Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
