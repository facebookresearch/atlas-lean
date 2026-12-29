/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedSelfIntersections.IdealStalk
public import MathlibExt.AlgebraicGeometry.Modules.StalkQuotient

/-!
# The ideal on the first neighborhood

Given successive closed immersions, the ambient ideal of the
composite maps to the direct image of the first ideal. On stalks
along the composite this applies the second immersion's ring map.
When the latter has kernel the square of the composite ideal, the
map therefore realizes the quotient by the square.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedSelfIntersections

open CategoryTheory Limits _root_.AlgebraicGeometry Scheme.Modules

universe u

variable {X S Y : Scheme.{u}} (r : X ⟶ S) (j : S ⟶ Y)
  [IsClosedImmersion r] [IsClosedImmersion j]

local notation "υ" => SheafOfModules.unitToPushforwardObjUnit
local notation "𝒪" => SheafOfModules.unit

/-- For two closed immersions, carry the ideal module of their
composite to the pushforward of the ideal of the first immersion.
Use `kernel.map` and `PreservesKernel.iso`. -/
def reduceIdeal : idealModule (r ≫ j) ⟶ (pushforward j).obj (idealModule r) :=
  let a : (𝒪 S.ringCatSheaf : S.Modules) ⟶ (pushforward r).obj (𝒪 X.ringCatSheaf) :=
    υ r.toRingCatSheafHom
  let b : (𝒪 Y.ringCatSheaf : Y.Modules) ⟶ (pushforward (r ≫ j)).obj (𝒪 X.ringCatSheaf) :=
    υ (r ≫ j).toRingCatSheafHom
  let c : (𝒪 Y.ringCatSheaf : Y.Modules) ⟶ (pushforward j).obj (𝒪 S.ringCatSheaf) :=
    υ j.toRingCatSheafHom
  kernel.map b ((pushforward j).map a) c ((pushforwardComp r j).inv.app (𝒪 X.ringCatSheaf))
    (by ext; rfl) ≫ (PreservesKernel.iso (pushforward j) a).inv

/-- For two closed immersions, the map of ideals commutes with
their inclusions, by `kernel.lift_ι` and `PreservesKernel.iso_inv_ι`. -/
theorem reduceIdeal_ι :
    reduceIdeal r j ≫ (pushforward j).map (kernel.ι (υ r.toRingCatSheafHom)) =
      kernel.ι (υ (r ≫ j).toRingCatSheafHom) ≫ υ j.toRingCatSheafHom := by
  have e {A B : S.Modules} {C D : Y.Modules} (a : A ⟶ B) (b : C ⟶ D)
      (c : C ⟶ (pushforward j).obj A) (d : D ⟶ (pushforward j).obj B)
      (h : b ≫ d = c ≫ (pushforward j).map a) :
      (kernel.map b ((pushforward j).map a) c d h ≫
        (PreservesKernel.iso (pushforward j) a).inv) ≫
          (pushforward j).map (kernel.ι a) = kernel.ι b ≫ c := by
    rw [Category.assoc, PreservesKernel.iso_inv_ι]
    exact kernel.lift_ι _ _ _
  exact e (υ r.toRingCatSheafHom) (υ (r ≫ j).toRingCatSheafHom) (υ j.toRingCatSheafHom)
    ((pushforwardComp r j).inv.app (𝒪 X.ringCatSheaf)) (by ext; rfl)

variable (x : X)

/-- On an image stalk, a square over a closed immersion remains
commutative after identifying the two pushforward stalks with the
original stalks. This is naturality of `pushforwardStalk`. -/
theorem pushforwardStalk_square {A B : S.Modules} {C D : Y.Modules} (a : A ⟶ B) (b : C ⟶ D)
    (c : C ⟶ (pushforward j).obj A) (d : D ⟶ (pushforward j).obj B)
    (h : c ≫ (pushforward j).map a = b ≫ d) (y : S) (m : (stalk (j y)).obj C) :
    (stalk y).map a ((pushforwardStalk y j).hom.app A ((stalk (j y)).map c m)) =
      (pushforwardStalk y j).hom.app B ((stalk (j y)).map d ((stalk (j y)).map b m)) := by
  have e := (pushforwardStalk y j).hom.naturality a
  simp only [Functor.comp_map] at e
  have he := congrArg (fun z => (stalk (j y)).map z ≫ (pushforwardStalk y j).hom.app B) h
  dsimp only at he
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, e] at he
  exact ConcreteCategory.congr_hom he m

/-- At a point of the first scheme the map of ideals associated
to successive closed immersions applies the second stalk map. -/
theorem reduceIdeal_stalk (m : (stalk (j (r x))).obj (idealModule (r ≫ j))) :
    (idealStalkEquiv r x ((pushforwardStalk (r x) j).hom.app (idealModule r)
      ((stalk (j (r x))).map (reduceIdeal r j) m)) : S.presheaf.stalk (r x)) =
      j.stalkMap (r x) (idealStalkEquiv (r ≫ j) x m).val := by
  apply (unitStalkEquiv (r x)).injective
  let u : idealModule r ⟶ (𝒪 S.ringCatSheaf : S.Modules) := kernel.ι (υ r.toRingCatSheafHom)
  let v : idealModule (r ≫ j) ⟶ (𝒪 Y.ringCatSheaf : Y.Modules) :=
    kernel.ι (υ (r ≫ j).toRingCatSheafHom)
  let p := (pushforwardStalk (r x) j).hom.app (𝒪 S.ringCatSheaf)
  let d : (𝒪 Y.ringCatSheaf : Y.Modules) ⟶ (pushforward j).obj (𝒪 S.ringCatSheaf) :=
    υ j.toRingCatSheafHom
  let t := (pushforwardStalk (r x) j).hom.app (idealModule r)
    ((stalk (j (r x))).map (reduceIdeal r j) m)
  exact (idealStalkEquiv_apply r x t).trans <|
    (pushforwardStalk_square j u v (reduceIdeal r j) d (reduceIdeal_ι r j) (r x) m).trans <|
      (congrArg (fun z => p ((stalk (j (r x))).map d z))
        (idealStalkEquiv_apply (r ≫ j) x m).symm).trans <|
          unitStalk_pushforward (r x) j (idealStalkEquiv (r ≫ j) x m).val

/-- Suppose the second of two closed immersions has stalk kernel
the square of the composite kernel at a given point. The map of
ideal stalks there is onto, with kernel the multiples by the
composite ideal. -/
theorem reduceIdeal_quotient (hs : RingHom.ker (j.stalkMap (r x)).hom =
    RingHom.ker ((r ≫ j).stalkMap x).hom ^ 2) :
    let l := (stalk ((r ≫ j) x)).map (reduceIdeal r j)
    Function.Surjective l ∧ LinearMap.ker l.hom =
      RingHom.ker ((r ≫ j).stalkMap x).hom • ⊤ := by
  let l := (stalk ((r ≫ j) x)).map (reduceIdeal r j)
  let a := idealStalkEquiv (r ≫ j) x
  let b := ((pushforwardStalk (r x) j).app (idealModule r)).toLinearEquiv
  let e := (idealStalkEquiv r x)
  have h (m) : (e (b (l m))).val = j.stalkMap (r x) (a m).val :=
    reduceIdeal_stalk r j x m
  constructor
  · intro y
    obtain ⟨z, hz⟩ := j.stalkMap_surjective (r x) (e (b y)).val
    have hz' : z ∈ RingHom.ker ((r ≫ j).stalkMap x).hom := by
      erw [RingHom.mem_ker, Scheme.Hom.stalkMap_comp]
      change r.stalkMap x (j.stalkMap (r x) z) = 0
      erw [hz]
      exact (e (b y)).property
    refine ⟨a.symm ⟨z, hz'⟩, b.injective (e.injective (Subtype.ext ?_))⟩
    erw [h, LinearEquiv.apply_symm_apply]
    exact hz
  · ext m
    erw [LinearMap.mem_ker, ← idealStalkEquiv_mem_sq, ← hs, RingHom.mem_ker]
    change l m = 0 ↔ j.stalkMap (r x) (a m).val = 0
    erw [← h]
    exact ⟨fun hm => by erw [hm, map_zero, map_zero]; rfl, fun hm =>
      b.injective (e.injective (by erw [map_zero, map_zero]; exact Subtype.ext hm))⟩

end MathlibExt.AlgebraicGeometry.DerivedSelfIntersections
