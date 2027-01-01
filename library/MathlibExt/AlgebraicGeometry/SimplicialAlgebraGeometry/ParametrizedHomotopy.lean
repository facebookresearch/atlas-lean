/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SimplicialSet.Realization.CylinderHomotopy
public import MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry

/-!
# Parametrized homotopies of simplicial algebra maps

An interval-parametrized family of algebra maps, natural in the simplex variable and with
endpoints `f` and `g`, gives a simplicial homotopy on underlying simplicial sets. The
realizations of the underlying maps of `f` and `g` are homotopic as continuous maps.
-/

@[expose] public noncomputable section

universe u

namespace MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath

open CategoryTheory SimplexCategory Opposite
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open scoped Simplicial

/-- The interval parameters in one simplicial degree. -/
abbrev Time (n : SimplexCategoryᵒᵖ) := n.unop ⟶ ⦋1⦌

/-- The constant interval parameter at a vertex. -/
abbrev endpoint (n : SimplexCategoryᵒᵖ) (i : Fin 2) : Time n := SimplexCategory.const _ _ i

open MonoidalCategory SSet

variable {k : Type u} [CommRing k] {A B : SAlg k}

/-- A simplicial interval homotopy through maps of degree algebras. -/
structure Homotopy (f g : A ⟶ B) extends Functor.HomObj A B (Δ[1] : SSet.{u}) where
  /-- Evaluation at time zero gives the first map. -/
  zero (m : SimplexCategoryᵒᵖ) : app m (SSet.stdSimplex.objEquiv.symm (endpoint m 0)) = f.app m
  /-- Evaluation at time one gives the second map. -/
  one (m : SimplexCategoryᵒᵖ) : app m (SSet.stdSimplex.objEquiv.symm (endpoint m 1)) = g.app m

/-- The underlying simplicial cylinder map. -/
def Homotopy.underMap {f g : A ⟶ B} (H : Homotopy f g) :
    (underlying k).obj A ⊗ Δ[1] ⟶ (underlying k).obj B where
  app m := ↾fun z => (H.app m z.2).hom z.1
  naturality m l θ := by
    apply ConcreteCategory.hom_ext
    intro z
    exact ConcreteCategory.congr_hom (H.naturality θ z.2) z.1

/-- An algebra homotopy induces an ordinary homotopy after realization. -/
theorem Homotopy.realize {f g : A ⟶ B} (H : Homotopy f g) :
    (SSet.toTop.map ((underlying k).map f)).hom.Homotopic
      (SSet.toTop.map ((underlying k).map g)).hom := by
  apply SSet.Realization.realizingHomotopic _ _ H.underMap
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (H.zero m) x
  · apply NatTrans.ext
    funext m
    apply ConcreteCategory.hom_ext
    intro x
    exact ConcreteCategory.congr_hom (H.one m) x

end MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry.MappingPath
