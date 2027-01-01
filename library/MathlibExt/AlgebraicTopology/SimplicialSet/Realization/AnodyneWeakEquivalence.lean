/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy
public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalenceLaws
public import MathlibExt.Topology.Homotopy.MappingPathFibration

/-!
# Anodyne extensions are realization weak equivalences

If `f : X ⟶ Y` is an anodyne extension of simplicial sets, its geometric realization
induces a bijection on path components and isomorphisms on all positive-degree homotopy
groups at each basepoint of the source.
-/

@[expose] public noncomputable section

universe u

namespace SSet.Realization

open CategoryTheory Limits TopCat ContinuousMap
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

variable {A B : TopCat.{u}} (f : A ⟶ B)

private theorem weak_of_lift (h : HasLiftingProperty f (homotopyPullbackRight f (𝟙 B))) :
    IsWeakHomotopyEquivalence f := by
  let c : A ⟶ pathObject B := TopCat.ofHom (ContinuousMap.const'.comp f.hom)
  let a := homotopyPullbackLift f (𝟙 B) (𝟙 A) f c (fun _ => rfl) (fun _ => rfl)
  have sq : CommSq a f (homotopyPullbackRight f (𝟙 B)) (𝟙 B) :=
    ⟨TopCat.ext (fun x => homotopyPullbackLift_right f (𝟙 B) (𝟙 A) f c _ _ x)⟩
  let r := sq.lift ≫ homotopyPullbackLeft f (𝟙 B)
  have hr (x : A) : r (f x) = x := by
    exact (congrArg (homotopyPullbackLeft f (𝟙 B) ·)
        (ConcreteCategory.congr_hom sq.fac_left x)).trans
      (homotopyPullbackLift_left ..)
  let γ := sq.lift ≫ homotopyPullbackPath f (𝟙 B)
  have H : (f.hom.comp r.hom).Homotopy (ContinuousMap.id B) := {
    toFun := fun z => γ z.2 (TopCat.I.homeomorph.symm z.1)
    continuous_toFun := continuous_eval.comp
      ((γ.hom.continuous.comp continuous_snd).prodMk
        (TopCat.I.homeomorph.symm.continuous.comp continuous_fst))
    map_zero_left := fun y =>
      ConcreteCategory.congr_hom (homotopyPullbackPath_evalZero f (𝟙 B)) (sq.lift y)
    map_one_left := fun y =>
      (ConcreteCategory.congr_hom (homotopyPullbackPath_evalOne f (𝟙 B)) (sq.lift y)).trans
      (ConcreteCategory.congr_hom sq.fac_right y) }
  have hr' : r.hom.comp f.hom = ContinuousMap.id A := ContinuousMap.ext hr
  let e : HomotopyEquiv A B := {
    toFun := f.hom, invFun := r.hom, left_inv := hr' ▸ Homotopic.refl _, right_inv := ⟨H⟩ }
  exact IsWeakHomotopyEquivalence.ofEquiv (X := A) (Y := B) e

end SSet.Realization

namespace SSet.Realization

open CategoryTheory TopCat
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/-- An anodyne extension induces a weak homotopy equivalence on geometric realizations. -/
theorem weakEquivalence_of_anodyne {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SSet.anodyneExtensions f) :
    WeakEquivalence f := by
  let g := SSet.toTop.map f
  let p := homotopyPullbackRight g (𝟙 _)
  apply weak_of_lift
  exact anodyneLift hf p (mappingPathProjection_hasLiftingProperty g)

end SSet.Realization
