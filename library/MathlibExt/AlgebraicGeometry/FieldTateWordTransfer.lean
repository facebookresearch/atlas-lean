/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FieldEtaleGerms
import MathlibExt.AlgebraicGeometry.RootsSheafRepresentable
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.FieldTheory.SeparableDegree

/-!
# Tate words over a splitting field

A primitive root gives a word whose germ generates the Tate coefficient at a
chosen point. On a one-point test this suffices to write every section as a
multiple of the word. Its value in any other coordinates can then be calculated
using the same root.
-/

set_option backward.isDefEq.respectTransparency false
public section

namespace MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry _root_.Opposite
open MathlibExt.AlgebraicGeometry.SmallEtaleGeometricTrace
open MathlibExt.AlgebraicGeometry.SmallEtaleKummerFunctoriality
open MathlibExt.AlgebraicGeometry.SmallEtaleTateRestriction
open MathlibExt.AlgebraicGeometry.SmallEtaleTorsionCoefficients
open MathlibExt.AlgebraicGeometry.SmallEtaleCohomologySystem

variable {l : ℕ} [Fact l.Prime]

/-- For a prime `l` invertible in a field `k`, a finite separable subextension
of an algebraically closed extension contains a primitive root. On any larger
intermediate field we give the root as a unit on its spectrum, evaluated at
the given embedding. -/
theorem fieldRootSubfield (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (hl : IsUnit (l : k)) :
    ∃ D : IntermediateField k Ω, Module.Finite k D ∧ Algebra.IsSeparable k D ∧
      ∀ V : IntermediateField k Ω, D ≤ V →
        ∃ ξ : (Γ(Spec (.of V), ⊤))ˣ, ξ ^ l = 1 ∧
          IsPrimitiveRoot (Units.map (((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp
            (Spec.algebraMap V Ω).appTop.hom).toMonoidHom) ξ) l := by
  have : NeZero (l : Ω) := ⟨(show IsUnit (l : Ω) by
    simpa using hl.map (algebraMap k Ω)).ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω l
  have hs : IsSeparable k z := by
    apply (Polynomial.separable_X_pow_sub_C (1 : k) hl.ne_zero one_ne_zero).of_dvd
    apply minpoly.dvd
    simp [hz.pow_eq_one]
  refine ⟨IntermediateField.adjoin k {z}, IntermediateField.adjoin.finiteDimensional
    hs.isIntegral, (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k Ω).2 hs, ?_⟩
  intro V hV
  let x : V := ⟨z, hV (IntermediateField.mem_adjoin_simple_self k z)⟩
  have hx : IsPrimitiveRoot x l :=
    IsPrimitiveRoot.of_map_of_injective (f := V.val) hz V.val.injective
  let e := Scheme.ΓSpecIso (.of V)
  let y := (hx.isUnit (NeZero.ne l)).unit
  let ξ := Units.map e.inv.hom.toMonoidHom y
  refine ⟨ξ, by
    unfold ξ y
    rw [← map_pow, (hx.isUnit_unit (NeZero.ne l)).pow_eq_one, map_one], ?_⟩
  apply IsPrimitiveRoot.coe_units_iff.mp
  let f := CommRingCat.ofHom (algebraMap V Ω)
  change IsPrimitiveRoot ((e.inv ≫ (Spec.map f).appTop ≫
    (Scheme.ΓSpecIso (.of Ω)).hom) x) l
  rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  exact hz

variable {sh : AllSheafificationSources} {ct : AllContinuousSources}
  {ds : AllDerivedSectionsSources} {dp : AllDerivedPushSources}
variable (S : Data l) (P : StalkSources S) (j : ℕ)

omit [Fact l.Prime] in
/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for
a natural number `l`. A unit of exponent dividing `l` on an étale test
gives a section of every nonnegative twist via `rootsSheafSectionsEquiv`
and `coe_rootsSheafSectionsEquiv`. By `TateCoordinates.word`,
if the unit evaluates at a geometric lift to the r-th power of a primitive
root, with `l` invertible, the section has coordinate r raised to the
twist, modulo `l`. -/
theorem fieldTateWord {X : Scheme.{0}} (U : X.Etale)
    (ξ : (Γ(U.left, ⊤))ˣ) (hξ : ξ ^ l = 1) :
    ∃ w : (S.coefficient X j).obj.obj (op U),
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ X)
        (t : GeometricLift p U) (ζ : Ωˣ) (hu : IsUnit (l : Ω))
        (hζ : IsPrimitiveRoot ζ l) (r : ℤ),
        Units.map (((Scheme.ΓSpecIso (.of Ω)).hom.hom.comp t.left.appTop.hom).toMonoidHom)
          ξ = ζ ^ r →
        ((P.coordinates X Ω p ζ hu hζ).comparison j).hom
          (stalkSection p (S.coefficient X j) U t w) = ULift.up ((r : ZMod l) ^ j) := by
  obtain ⟨x, hx⟩ := (rootsSheafSectionsEquiv X (S.gm X) l U).surjective
    ⟨ξ, (mem_rootsOfUnity l _).mpr hξ⟩
  have he : rootUnit S U x = ξ :=
    (coe_rootsSheafSectionsEquiv X (S.gm X) l U x).symm.trans (congrArg Subtype.val hx)
  refine ⟨tateWord S X (op U) j (fun _ => x), ?_⟩
  intro Ω _ _ p t ζ hu hζ r hr
  have h (_ : Fin j) : geometricRootValue S p U t x = ζ ^ r := by
    unfold geometricRootValue
    rw [he, hr]
  simpa using (P.coordinates X Ω p ζ hu hζ).word j U t (fun _ => x) (fun _ => r) h

/-- Assume small étale sheafification, continuous base change, derived
sections, and derived pushforwards, with cohomology and stalk data for a
prime `l`. On a one-point étale test, in any nonnegative twist, a section
with coordinate one at a geometric lift (with `l` invertible and a chosen
primitive root) generates all sections. The passage from germs uses
`etaleGermInjective`. -/
theorem fieldTateMultiple {X : Scheme.{0}} (U : X.Etale) [Subsingleton U.left]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (p : Spec (.of Ω) ⟶ X)
    (t : GeometricLift p U) (ζ : Ωˣ) (hu : IsUnit (l : Ω)) (hζ : IsPrimitiveRoot ζ l)
    (w a : (S.coefficient X j).obj.obj (op U))
    (hw : ((P.coordinates X Ω p ζ hu hζ).comparison j).hom
      (stalkSection p (S.coefficient X j) U t w) = (1 : FiniteCoefficient l)) :
    ∃ n : ℕ, a = n • w := by
  let u := (P.coordinates X Ω p ζ hu hζ).comparison j
  let g := (Scheme.pointSmallEtale p).toPresheafFiber U t (S.coefficient X j).obj
  let b : FiniteCoefficient l := u.hom (g a)
  refine ⟨b.down.val, etaleGermInjective _ p t ?_⟩
  apply (ConcreteCategory.bijective_of_isIso u.hom).1
  change u.hom (g a) = u.hom (g (b.down.val • w))
  change u.hom (g w) = _ at hw
  rw [map_nsmul, map_nsmul, hw]
  apply ULift.ext
  change b.down = b.down.val • (1 : ZMod l)
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

end MathlibExt.AlgebraicGeometry.IntegralUnramifiedCyclePairing
