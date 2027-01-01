/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# Barycentric points of a simplicial realization

The unit of the realization–singular adjunction evaluates each simplex at a vector of
barycentric coordinates. These evaluations cover the realization, and compatible continuous
maps out of the individual simplices descend along them.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory Convexity Opposite Simplicial

namespace SSet.Realization

variable {X Y : SSet.{u}} {Z : TopCat.{u}}

/-- The characteristic map of a simplex into the geometric realization. -/
def point {d : SimplexCategory} (x : X.obj (op d)) : C(StdSimplex ℝ (Fin (d.len + 1)), |X|) :=
  (toTop.obj X).toSSetObjEquiv _ ((sSetTopAdj.unit.app X).app _ x)

/-- Restricting a simplex along an ordinal map pushes its barycentric weights forward. -/
lemma point_map {d e : SimplexCategory} (r : e ⟶ d) (x : X.obj (op d))
    (w : StdSimplex ℝ (Fin (e.len + 1))) : point (X.map r.op x) w = point x (w.map r) := by
  let η := sSetTopAdj.unit.app X
  have h : η.app _ (X.map r.op x) = (TopCat.toSSet.obj (toTop.obj X)).map r.op (η.app _ x) :=
    η.naturality_apply r.op x
  unfold point
  rw [h]
  rfl

/-- A simplicial map acts on a represented point by mapping its simplex and keeping its weights. -/
lemma map_point (f : X ⟶ Y) {d : SimplexCategory} (x : X.obj (op d))
    (w : StdSimplex ℝ (Fin (d.len + 1))) : toTop.map f (point x w) = point (f.app _ x) w := by
  exact congrArg (fun g : X ⟶ TopCat.toSSet.obj (toTop.obj Y) =>
    (toTop.obj Y).toSSetObjEquiv _ (g.app _ x) w) (sSetTopAdj.unit.naturality f).symm

/-- A compatible family of continuous maps on simplices defines a continuous map on `|X|`. -/
theorem exists_desc (F : ∀ {d : SimplexCategory}, X.obj (op d) →
    C(StdSimplex ℝ (Fin (d.len + 1)), Z))
    (hF : ∀ {d e : SimplexCategory} (r : e ⟶ d) (x : X.obj (op d)) (w),
      F (X.map r.op x) w = F x (w.map r)) :
    ∃ g : |X| ⟶ Z, ∀ {d : SimplexCategory} (x : X.obj (op d)) (w), g (point x w) = F x w := by
  let f : X ⟶ TopCat.toSSet.obj Z :=
    { app := fun d => ↾fun x => (Z.toSSetObjEquiv d).symm (F x)
      naturality := by
        intro d e r
        apply ConcreteCategory.hom_ext
        intro x
        apply (Z.toSSetObjEquiv e).injective
        ext w
        exact hF r.unop x w }
  let g := (sSetTopAdj.homEquiv X Z).symm f
  refine ⟨g, fun {d} x w => ?_⟩
  have h : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map g = f :=
    (sSetTopAdj.homEquiv_unit _ _ _).symm.trans ((sSetTopAdj.homEquiv X Z).apply_symm_apply f)
  exact congrArg (fun a : X ⟶ TopCat.toSSet.obj Z => Z.toSSetObjEquiv _ (a.app _ x) w) h

private lemma hom_ext {g h : |X| ⟶ Z}
    (he : ∀ {d : SimplexCategory} (x : X.obj (op d)) (w), g (point x w) = h (point x w)) :
    g = h := by
  apply (sSetTopAdj.homEquiv X Z).injective
  rw [sSetTopAdj.homEquiv_unit, sSetTopAdj.homEquiv_unit]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro x
  apply (Z.toSSetObjEquiv d).injective
  ext w
  exact he x w

/-- Every point of a realization lies in the image of a characteristic map. -/
theorem exists_point (p : |X|) :
    ∃ (d : SimplexCategory) (x : X.obj (op d)), ∃ w, point x w = p := by
  let A : Set |X| := {q | ∃ (d : SimplexCategory) (x : X.obj (op d)), ∃ w, point x w = q}
  let F {d : SimplexCategory} (x : X.obj (op d)) : C(StdSimplex ℝ (Fin (d.len + 1)), A) :=
    ⟨fun w => ⟨point x w, d, x, w, rfl⟩, (point x).continuous.subtype_mk _⟩
  obtain ⟨g, hg⟩ := exists_desc (Z := TopCat.of A) (@F)
    (fun r x w => Subtype.ext (point_map r x w))
  let incl : TopCat.of A ⟶ toTop.obj X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have h : g ≫ incl = 𝟙 _ := hom_ext fun x w => congrArg Subtype.val (hg x w)
  exact (show (g p : |X|) = p from congrArg (fun f : |X| ⟶ |X| => f p) h) ▸ (g p).property

end SSet.Realization
