/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.LogStructures
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Fibers of the characteristic sheaf of a log structure

The log condition identifies the units of the structure sheaf with the preimage of those
units in the log monoid. Taking the fiber preserves this pullback and the pushout defining
the characteristic. An invertible germ and its inverse have representatives on a common
neighborhood, where their product is one after a further restriction.

Sources: K. Kato, *Logarithmic structures of Fontaine--Illusie*, §1 (log structures and
characteristic monoids). The comparison below is derived from the site-point fiber construction.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.LogStructures

open _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite

universe u v

/-- The image in the multiplicative fiber of a ring sheaf of the fiber of its unit sheaf is
exactly the set of invertible elements.

Sources: derived from the filtered-colimit description of site-point fibers, as in
`Mathlib.CategoryTheory.Sites.Point.Basic`. -/
public theorem fiberUnitImage {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (O : RingSheaf J) (p : J.Point.{max u v})
    (r : (p.sheafFiber (A := CommMonCat)).obj (ringMonoids J O)) :
    (∃ t : (p.sheafFiber (A := CommMonCat)).obj (units J O),
      p.sheafFiber.map (unitInclusion J O) t = r) ↔
      IsUnit r := by
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨X, x, z, rfl⟩ := p.toPresheafFiber_jointly_surjective t
    change IsUnit (p.presheafFiber.map (unitInclusion J O).hom
      (p.toPresheafFiber X x (units J O).obj z))
    rw [p.toPresheafFiber_naturality_apply]
    exact z.isUnit.map (p.toPresheafFiber X x (ringMonoids J O).obj).hom
  · intro hr
    obtain ⟨s, hs⟩ := hr.exists_right_inv
    obtain ⟨X, x, a, b, ha, hb⟩ :=
      p.toPresheafFiber_jointly_surjective₂ (P := (ringMonoids J O).obj) r s
    have he : p.toPresheafFiber X x (ringMonoids J O).obj (a * b) =
        p.toPresheafFiber X x (ringMonoids J O).obj 1 := by
      rw [map_mul, ha, hb, map_one]
      exact hs
    obtain ⟨Y, f, y, hy, hab⟩ :=
      (p.toPresheafFiber_eq_iff' (P := (ringMonoids J O).obj) X x (a * b) 1).mp he
    let a' := (ringMonoids J O).obj.map f.op a
    let b' := (ringMonoids J O).obj.map f.op b
    have he' : a' * b' = 1 := by simpa only [map_mul, map_one] using hab
    let z : (units J O).obj.obj (op Y) :=
      ⟨a', b', he', by simpa only [mul_comm] using he'⟩
    refine ⟨p.toPresheafFiber Y y (units J O).obj z, ?_⟩
    change p.presheafFiber.map (unitInclusion J O).hom
      (p.toPresheafFiber Y y (units J O).obj z) = r
    rw [p.toPresheafFiber_naturality_apply (unitInclusion J O).hom]
    change p.toPresheafFiber Y y (ringMonoids J O).obj
      ((ringMonoids J O).obj.map f.op a) = r
    rw [p.toPresheafFiber_w_apply, hy]
    exact ha

end MathlibExt.AlgebraicGeometry.LogStructures

namespace WantedExt.AlgebraicGeometry.LogarithmicGeometryWanted

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open MathlibExt.AlgebraicGeometry.LogStructures

universe u v

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : RingSheaf J}

private theorem fiberPreservesFiniteLimits (p : J.Point.{max u v}) :
    PreservesFiniteLimits (p.sheafFiber (A := CommMonCat.{max u v})) := by
  let F := p.presheafFiber (A := CommMonCat.{max u v})
  let : PreservesFiniteLimits (F ⋙ forget CommMonCat) :=
    preservesFiniteLimits_of_natIso (p.presheafFiberCompIso (forget CommMonCat))
  let : PreservesFiniteLimits F := preservesFiniteLimits_of_reflects_of_preserves F (forget _)
  exact comp_preservesFiniteLimits (sheafToPresheaf J _) F

private def logFiberUnitsIso (L : LogStructure J O) (p : J.Point.{max u v}) :
    p.sheafFiber.obj (units J O) ≅ unitFunctor.obj (p.sheafFiber.obj (monoid J L)) := by
  let F := p.sheafFiber (A := CommMonCat.{max u v})
  letI : PreservesFiniteLimits F := fiberPreservesFiniteLimits p
  let a := F.map (unitMap J L)
  have hu (z : F.obj (units J O)) : IsUnit (a z) := by
    obtain ⟨X, x, t, rfl⟩ := p.toPresheafFiber_jointly_surjective (P := (units J O).obj) z
    let g : ((ringMonoids J O).obj.obj (Opposite.op X))ˣ →* F.obj (monoid J L) :=
      a.hom.comp (p.toPresheafFiber X x (units J O).obj).hom
    exact (@Group.isUnit ((ringMonoids J O).obj.obj (Opposite.op X))ˣ _ t).map g
  let f := IsUnit.liftRight a.hom hu
  refine (MulEquiv.ofBijective f ⟨?_, ?_⟩).toCommMonCatIso
  · let : Mono (unitMap J L) := mono_of_mono_fac (unitMap_alpha J L)
    intro x y h
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback a).mp
      (F.map_mono (unitMap J L)) (congrArg Units.val h)
  · intro m
    obtain ⟨t, ht⟩ := (fiberUnitImage J O p _).2 (m.isUnit.map (F.map (alpha J L)).hom)
    have h := ((IsPullback.of_hasPullback (alpha J L) (unitInclusion J O)).map F).map
      (forget CommMonCat)
    obtain ⟨z, hz, _⟩ := Types.exists_of_isPullback h (m : F.obj (monoid J L)) t ht.symm
    refine ⟨F.map (unitRestriction J L.obj) z, Units.ext ?_⟩
    change F.map (unitMap J L) (F.map (unitRestriction J L.obj) z) = (m : F.obj (monoid J L))
    let : IsIso (unitRestriction J L.obj) := L.property
    have he : unitRestriction J L.obj ≫ unitMap J L =
        pullback.fst (alpha J L) (unitInclusion J O) := by
      change unitRestriction J L.obj ≫ inv (unitRestriction J L.obj) ≫ _ = _
      rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    rw [← CommMonCat.comp_apply, ← F.map_comp, he]
    exact hz

/-- Fibers of the actual characteristic sheaf agree with the actual
unit quotient of the log-monoid fiber through its normalized quotient map. -/
public def characteristic_fiber_comparison
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (O : RingSheaf J) (L : LogStructure J O) (p : J.Point.{max u v}) :
    CharacteristicFiberComparison J L p := by
  let F := p.sheafFiber (A := CommMonCat.{max u v})
  letI : PreservesFiniteLimits F := fiberPreservesFiniteLimits p
  let M := F.obj (monoid J L)
  let e := logFiberUnitsIso L p
  let t := (terminalIsTerminal.isTerminalObj F).uniqueUpToIso terminalIsTerminal
  let j := F.map (pushout.inr (unitMap J L) (terminal.from (units J O)))
  have h : IsPushout (CommGrpCat.forget₂CommMonAdj.counit.app M)
      (terminal.from (unitFunctor.obj M)) (F.map (characteristicMap J L)) (t.inv ≫ j) := by
    apply ((IsPushout.of_hasPushout (unitMap J L) (terminal.from (units J O))).map F).of_iso
      e (Iso.refl _) t (Iso.refl _)
    · exact (Category.comp_id _).trans rfl
    · apply terminal.hom_ext
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · simp [j]
  let h₀ := IsPushout.of_hasPushout (CommGrpCat.forget₂CommMonAdj.counit.app M)
    (terminal.from (unitFunctor.obj M))
  exact ⟨h₀.isoIsPushout _ _ h, h₀.inl_isoIsPushout_hom _ _ h⟩

end WantedExt.AlgebraicGeometry.LogarithmicGeometryWanted
