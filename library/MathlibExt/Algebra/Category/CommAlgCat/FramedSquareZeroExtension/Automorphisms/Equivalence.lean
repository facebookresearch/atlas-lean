/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.FromDerivation
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Automorphisms.ToDerivation
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Framed extension automorphisms and derivations

Endomorphisms of a framed square-zero extension are equivalent to native
ground-ring derivations from its base algebra into its coefficient module.
The two constructions are inverse by their literal formulas on projection
lifts and on the actual kernel. Composition corresponds to addition.

A derivation and its negative give an actual categorical automorphism and
its inverse. The native endomorphism and automorphism groups are therefore
multiplicatively equivalent to the additive group of derivations. Their
multiplication reverses categorical composition; commutativity of derivation
addition accounts for this order.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory
open scoped ModuleCat.Algebra

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M : ModuleCat.{u} ↥S}

namespace Hom

variable {e : FramedSquareZeroExtension S M}

/-- The framed endomorphism of the associated derivation recovers the original map. -/
@[simp]
theorem ofDerivation_toDerivation (h : e ⟶ e) :
    ofDerivation e h.toDerivation = h := by
  apply Hom.ext
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro x
  change (ofDerivation e h.toDerivation).hom.hom x = h.hom.hom x
  rw [ofDerivation_apply]
  exact (h.map_eq_add_toDerivation x).symm

/-- The derivation of its framed endomorphism is the original native derivation. -/
@[simp]
theorem toDerivation_ofDerivation (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    (ofDerivation e d).toDerivation = d := by
  apply Derivation.ext
  intro s
  obtain ⟨x, rfl⟩ := e.proj_surj s
  apply e.framingInclusion_injective
  rw [framingInclusion_toDerivation_apply_proj, ofDerivation_apply]
  exact add_sub_cancel_left _ _

/-- Framed endomorphisms are equivalent to native ground-ring derivations. -/
def derivationEquiv (e : FramedSquareZeroExtension S M) :
    (e ⟶ e) ≃ Derivation k ↥S M.carrier where
  toFun := toDerivation
  invFun := ofDerivation e
  left_inv := ofDerivation_toDerivation
  right_inv := toDerivation_ofDerivation e

/-- The equivalence sends an endomorphism to its associated derivation. -/
@[simp]
theorem derivationEquiv_apply (e : FramedSquareZeroExtension S M) (h : e ⟶ e) :
    derivationEquiv e h = h.toDerivation := rfl

/-- The inverse equivalence retains the actual framed endomorphism of a derivation. -/
@[simp]
theorem derivationEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    (derivationEquiv e).symm d = ofDerivation e d := rfl

/-- The associated derivation determines an endomorphism of a fixed framed extension. -/
theorem toDerivation_injective (e : FramedSquareZeroExtension S M) :
    Function.Injective (fun h : e ⟶ e => h.toDerivation) :=
  (derivationEquiv e).injective

/-- The identity framed endomorphism corresponds to the zero derivation. -/
@[simp]
theorem toDerivation_id (e : FramedSquareZeroExtension S M) :
    (𝟙 e : e ⟶ e).toDerivation = 0 := by
  rw [← ofDerivation_zero e, toDerivation_ofDerivation]

/-- Categorical composition of framed endomorphisms adds their native derivations. -/
@[simp]
theorem toDerivation_comp (f g : e ⟶ e) :
    (f ≫ g).toDerivation = f.toDerivation + g.toDerivation := by
  calc
    (f ≫ g).toDerivation =
        (ofDerivation e (f.toDerivation + g.toDerivation)).toDerivation := by
      rw [ofDerivation_comp, ofDerivation_toDerivation, ofDerivation_toDerivation]
    _ = f.toDerivation + g.toDerivation := toDerivation_ofDerivation e _

/-- The existing inverse framed morphism corresponds to the negative derivation. -/
@[simp]
theorem toDerivation_inv (h : e ⟶ e) : h.inv.toDerivation = -h.toDerivation := by
  calc
    h.inv.toDerivation = (ofDerivation e (-h.toDerivation)).toDerivation := by
      rw [← ofDerivation_inv, ofDerivation_toDerivation]
    _ = -h.toDerivation := toDerivation_ofDerivation e _

/-- The native categorical inverse also corresponds to the negative derivation. -/
@[simp]
theorem toDerivation_category_inv (h : e ⟶ e) :
    (CategoryTheory.inv h).toDerivation = -h.toDerivation := by
  calc
    (CategoryTheory.inv h).toDerivation = h.inv.toDerivation :=
      congrArg (fun f : e ⟶ e => f.toDerivation) (Groupoid.inv_eq_inv h).symm
    _ = -h.toDerivation := toDerivation_inv h

/-- Endomorphisms of a fixed framed square-zero extension commute under composition. -/
theorem comp_comm (f g : e ⟶ e) : f ≫ g = g ≫ f := by
  apply toDerivation_injective e
  change toDerivation (f ≫ g) = toDerivation (g ≫ f)
  rw [toDerivation_comp, toDerivation_comp]
  exact add_comm _ _

end Hom

namespace End

/-- The native endomorphism group is the additive group of native derivations. -/
def derivationMulEquiv (e : FramedSquareZeroExtension S M) :
    CategoryTheory.End e ≃* Multiplicative (Derivation k ↥S M.carrier) where
  toFun f := Multiplicative.ofAdd f.asHom.toDerivation
  invFun d := CategoryTheory.End.of (Hom.ofDerivation e d.toAdd)
  left_inv f := by
    apply CategoryTheory.End.ext
    exact Hom.ofDerivation_toDerivation f.asHom
  right_inv d := by
    change Multiplicative.ofAdd ((Hom.ofDerivation e d.toAdd).toDerivation) = d
    rw [Hom.toDerivation_ofDerivation]
    exact _root_.ofAdd_toAdd d
  map_mul' f g := by
    change Multiplicative.ofAdd ((g.asHom ≫ f.asHom).toDerivation) =
      Multiplicative.ofAdd f.asHom.toDerivation *
        Multiplicative.ofAdd g.asHom.toDerivation
    rw [Hom.toDerivation_comp, add_comm, _root_.ofAdd_add]

/-- The endomorphism group equivalence retains its associated derivation. -/
@[simp]
theorem derivationMulEquiv_apply (e : FramedSquareZeroExtension S M)
    (f : CategoryTheory.End e) :
    derivationMulEquiv e f = Multiplicative.ofAdd f.asHom.toDerivation := rfl

/-- The inverse endomorphism equivalence retains the actual framed algebra map. -/
@[simp]
theorem derivationMulEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (d : Multiplicative (Derivation k ↥S M.carrier)) :
    (derivationMulEquiv e).symm d =
      CategoryTheory.End.of (Hom.ofDerivation e d.toAdd) := rfl

end End

namespace Aut

variable {e : FramedSquareZeroExtension S M}

/-- A derivation defines an actual native automorphism, with its negative as inverse. -/
def ofDerivation (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) : CategoryTheory.Aut e :=
  CategoryTheory.Aut.of
    { hom := Hom.ofDerivation e d
      inv := Hom.ofDerivation e (-d)
      hom_inv_id := Hom.ofDerivation_comp_neg e d
      inv_hom_id := Hom.ofDerivation_neg_comp e d }

/-- The automorphism retains the framed morphism of its derivation. -/
@[simp]
theorem ofDerivation_hom (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    (ofDerivation e d).asIso.hom = Hom.ofDerivation e d := rfl

/-- The inverse automorphism retains the framed morphism of the negative derivation. -/
@[simp]
theorem ofDerivation_inv (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    (ofDerivation e d).asIso.inv = Hom.ofDerivation e (-d) := rfl

/-- Literal evaluation of the algebra map of the native automorphism. -/
@[simp]
theorem ofDerivation_hom_apply (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.E) :
    (ofDerivation e d).asIso.hom.hom.hom x =
      x + e.framingInclusion (d (e.proj.hom x)) :=
  Hom.ofDerivation_apply e d x

/-- Literal evaluation of the inverse algebra map subtracts the framed derivative. -/
@[simp]
theorem ofDerivation_inv_apply (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) (x : ↥e.E) :
    (ofDerivation e d).asIso.inv.hom.hom x =
      x - e.framingInclusion (d (e.proj.hom x)) := by
  rw [ofDerivation_inv]
  simpa only [neg_apply, map_neg, sub_eq_add_neg] using
    Hom.ofDerivation_apply e (-d) x

/-- The native derivation of a categorical automorphism is that of its actual hom. -/
def toDerivation (a : CategoryTheory.Aut e) : Derivation k ↥S M.carrier :=
  a.asIso.hom.toDerivation

/-- The automorphism of a derivation retains that native derivation. -/
@[simp]
theorem toDerivation_ofDerivation (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (ofDerivation e d) = d := by
  change Hom.toDerivation (ofDerivation e d).asIso.hom = d
  rw [ofDerivation_hom, Hom.toDerivation_ofDerivation]

/-- The actual automorphism is recovered from its native derivation. -/
@[simp]
theorem ofDerivation_toDerivation (a : CategoryTheory.Aut e) :
    ofDerivation e (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) = a := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.ofDerivation_toDerivation a.asIso.hom

/-- The zero derivation gives the identity native automorphism. -/
@[simp]
theorem ofDerivation_zero (e : FramedSquareZeroExtension S M) :
    ofDerivation e (0 : Derivation k ↥S M.carrier) = 1 := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  exact Hom.ofDerivation_zero e

/-- Addition of derivations gives native automorphism multiplication. -/
theorem ofDerivation_add (e : FramedSquareZeroExtension S M)
    (d₁ d₂ : Derivation k ↥S M.carrier) :
    ofDerivation e (d₁ + d₂) = ofDerivation e d₁ * ofDerivation e d₂ := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  change Hom.ofDerivation e (d₁ + d₂) =
    Hom.ofDerivation e d₂ ≫ Hom.ofDerivation e d₁
  rw [add_comm d₁ d₂, Hom.ofDerivation_comp]

/-- Negation of a derivation gives inversion of its native automorphism. -/
@[simp]
theorem ofDerivation_neg (e : FramedSquareZeroExtension S M)
    (d : Derivation k ↥S M.carrier) :
    ofDerivation e (-d) = (ofDerivation e d)⁻¹ := by
  apply CategoryTheory.Aut.ext
  apply Iso.ext
  rfl

/-- The identity native automorphism has zero derivation. -/
@[simp]
theorem toDerivation_one (e : FramedSquareZeroExtension S M) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (1 : CategoryTheory.Aut e) = 0 :=
  Hom.toDerivation_id e

/-- Native automorphism multiplication adds the associated derivations. -/
@[simp]
theorem toDerivation_mul (a b : CategoryTheory.Aut e) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (a * b) =
      CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a +
        CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation b := by
  change (b.asIso.hom ≫ a.asIso.hom).toDerivation =
    a.asIso.hom.toDerivation + b.asIso.hom.toDerivation
  rw [Hom.toDerivation_comp, add_comm]

/-- The native automorphism group is the additive group of native derivations. -/
def derivationMulEquiv (e : FramedSquareZeroExtension S M) :
    CategoryTheory.Aut e ≃* Multiplicative (Derivation k ↥S M.carrier) where
  toFun a := Multiplicative.ofAdd (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a)
  invFun d := ofDerivation e d.toAdd
  left_inv a := ofDerivation_toDerivation a
  right_inv d := by
    change Multiplicative.ofAdd
      (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (ofDerivation e d.toAdd)) = d
    rw [toDerivation_ofDerivation]
    exact _root_.ofAdd_toAdd d
  map_mul' a b := by
    change Multiplicative.ofAdd
      (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (a * b)) =
      Multiplicative.ofAdd (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) *
        Multiplicative.ofAdd (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation b)
    rw [toDerivation_mul, _root_.ofAdd_add]

/-- The automorphism group equivalence retains its native derivation. -/
@[simp]
theorem derivationMulEquiv_apply (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut e) :
    derivationMulEquiv e a =
      Multiplicative.ofAdd (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) := rfl

/-- The inverse group equivalence is the actual automorphism of the given derivation. -/
@[simp]
theorem derivationMulEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (d : Multiplicative (Derivation k ↥S M.carrier)) :
    (derivationMulEquiv e).symm d = ofDerivation e d.toAdd := rfl

/-- Inversion of a native automorphism negates its native derivation. -/
@[simp]
theorem toDerivation_inv (a : CategoryTheory.Aut e) :
    CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation (a⁻¹) =
      -(CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) := by
  have h := (derivationMulEquiv e).map_inv a
  have hAdd := congrArg
    (fun d : Multiplicative (Derivation k ↥S M.carrier) => d.toAdd) h
  simpa only [derivationMulEquiv_apply, _root_.toAdd_inv, _root_.toAdd_ofAdd] using hAdd

/-- Forgetting an automorphism to the native endomorphism group retains its derivation. -/
@[simp]
theorem derivationMulEquiv_toEnd (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut e) :
    End.derivationMulEquiv e (CategoryTheory.Aut.toEnd a) = derivationMulEquiv e a := rfl

end Aut

end CommAlgCat.FramedSquareZeroExtension
