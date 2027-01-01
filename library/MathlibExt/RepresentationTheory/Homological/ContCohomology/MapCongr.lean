/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

/-
Historical source notice (verbatim):
-- Author: @toskua
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Congruence for continuous-cohomology maps

Continuous-cohomology maps agree when their continuous group homomorphisms
are equal and their dependent coefficient morphisms are heterogeneously
equal.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v w

open CategoryTheory TopRep

namespace ContinuousCohomology

variable {k : Type u} {G H : Type v}
variable [Ring k] [TopologicalSpace k]
variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {X : TopRep k G} {Y : TopRep k H}

/-- Congruence of the actual homogeneous cochain maps with dependent
coefficient morphisms. -/
theorem cochainsMap_congr {f g : H →ₜ* G} (hfg : f = g)
    {X' : TopRep.{max v w,u,v} k G} {Y' : TopRep.{max v w,u,v} k H}
    (phi : TopRep.res f X' ⟶ Y') (psi : TopRep.res g X' ⟶ Y')
    (hphi : HEq phi psi) : cochainsMap.{u,v,w} f phi = cochainsMap.{u,v,w} g psi := by
  subst g
  cases hphi
  rfl

/-- Equal actual group maps and continuous linear coefficient values
give equal maps of the original homogeneous complexes. -/
theorem cochainsMap_congr_of_toContinuousLinearMap_eq
    {f g : H →ₜ* G} (hfg : f = g)
    {X' : TopRep.{max v w,u,v} k G} {Y' : TopRep.{max v w,u,v} k H}
    (phi : TopRep.res f X' ⟶ Y') (psi : TopRep.res g X' ⟶ Y')
    (hphi : phi.hom.toContinuousLinearMap = psi.hom.toContinuousLinearMap) :
    cochainsMap.{u,v,w} f phi = cochainsMap.{u,v,w} g psi := by
  subst g
  have h : phi = psi := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    exact hphi
  subst psi
  rfl

/-- Congruence of continuous-cohomology maps with dependent coefficient
morphisms. -/
theorem map_congr_of_heq {f g : H →ₜ* G} (hfg : f = g)
    (phi : TopRep.res f X ⟶ Y) (psi : TopRep.res g X ⟶ Y)
    (hphi : HEq phi psi) (n : ℕ) :
    map f phi n = map g psi n := by
  subst g
  cases hphi
  rfl

/-- Congruence using equality of the underlying continuous linear
coefficient maps, whose carrier types do not depend on the group action. -/
theorem map_congr_of_toContinuousLinearMap_eq
    {f g : H →ₜ* G} (hfg : f = g)
    (phi : TopRep.res f X ⟶ Y) (psi : TopRep.res g X ⟶ Y)
    (hphi : phi.hom.toContinuousLinearMap =
      psi.hom.toContinuousLinearMap) (n : ℕ) :
    map f phi n = map g psi n := by
  subst g
  have h : phi = psi := by
    apply TopRep.hom_ext
    apply ContIntertwiningMap.ext
    exact hphi
  subst psi
  rfl

/-- Congruence for composites of continuous-cohomology maps.  It is enough
that the composite group homomorphisms agree and that the two composite
coefficient morphisms have the same underlying continuous linear map. -/
theorem map_comp_congr_of_toContinuousLinearMap_eq
    {H' K : Type v}
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    {Y' : TopRep k H'} {Z : TopRep k K}
    (f : H →ₜ* G) (g : K →ₜ* H)
    (phi : TopRep.res f X ⟶ Y) (psi : TopRep.res g Y ⟶ Z)
    (f' : H' →ₜ* G) (g' : K →ₜ* H')
    (phi' : TopRep.res f' X ⟶ Y') (psi' : TopRep.res g' Y' ⟶ Z)
    (hgroup : f.comp g = f'.comp g')
    (hcoeff :
      (((TopRep.resFunctor g.toMonoidHom).map phi ≫ psi).hom.toContinuousLinearMap) =
        (((TopRep.resFunctor g'.toMonoidHom).map phi' ≫
          psi').hom.toContinuousLinearMap))
    (n : ℕ) :
    map f phi n ≫ map g psi n =
      map f' phi' n ≫ map g' psi' n := by
  rw [← map_comp, ← map_comp]
  exact map_congr_of_toContinuousLinearMap_eq hgroup _ _ hcoeff n

/-- Three successive native maps agree when their original composite
group maps and continuous linear coefficient maps agree. -/
theorem map_comp_comp_congr_of_toContinuousLinearMap_eq
    {J H' J' L : Type v}
    [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    [Group J'] [TopologicalSpace J'] [IsTopologicalGroup J']
    [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {Z : TopRep k J} {Y' : TopRep k H'} {Z' : TopRep k J'} {W : TopRep k L}
    (f : H →ₜ* G) (g : J →ₜ* H) (h : L →ₜ* J)
    (a : TopRep.res f X ⟶ Y) (b : TopRep.res g Y ⟶ Z) (c : TopRep.res h Z ⟶ W)
    (f' : H' →ₜ* G) (g' : J' →ₜ* H') (h' : L →ₜ* J')
    (a' : TopRep.res f' X ⟶ Y') (b' : TopRep.res g' Y' ⟶ Z')
    (c' : TopRep.res h' Z' ⟶ W)
    (hgroup : (f.comp g).comp h = (f'.comp g').comp h')
    (hcoeff :
      (((TopRep.resFunctor h.toMonoidHom).map
        ((TopRep.resFunctor g.toMonoidHom).map a ≫ b) ≫ c).hom.toContinuousLinearMap) =
      (((TopRep.resFunctor h'.toMonoidHom).map
        ((TopRep.resFunctor g'.toMonoidHom).map a' ≫ b') ≫ c').hom.toContinuousLinearMap))
    (n : ℕ) :
    (map f a n ≫ map g b n) ≫ map h c n =
      (map f' a' n ≫ map g' b' n) ≫ map h' c' n := by
  rw [← map_comp f g a b, ← map_comp f' g' a' b']
  exact map_comp_congr_of_toContinuousLinearMap_eq (f.comp g) h
    ((TopRep.resFunctor g.toMonoidHom).map a ≫ b) c (f'.comp g') h'
    ((TopRep.resFunctor g'.toMonoidHom).map a' ≫ b') c' hgroup hcoeff n

end ContinuousCohomology
