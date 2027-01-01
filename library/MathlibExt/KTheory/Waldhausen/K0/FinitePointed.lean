/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite
public import MathlibExt.CategoryTheory.Waldhausen.FinitePointed
public import MathlibExt.KTheory.Waldhausen.K0.Basic

/-!
# The reduced cardinality homomorphism on Waldhausen K₀

Counting nonbasepoints is invariant under pointed isomorphisms and additive on
cofiber sequences of finite pointed sets. The proof compares an arbitrary
cofiber square to the explicit complement model as a pointed pushout.
-/

@[expose] public section

open CategoryTheory Limits ZeroObject WaldhausenKTheory

universe u

namespace FinitePointed

/-- The subtype of elements different from the basepoint. -/
abbrev Nonbase (X : FinitePointed) := {x : X.obj // x ≠ X.obj.point}

/-- The number of nonbasepoints of a finite pointed set. -/
noncomputable def nonbaseCount (X : FinitePointed) : ℕ := Nat.card (Nonbase X)

/-- A pointed isomorphism induces an equivalence of the nonbasepoint subtypes. -/
def nonbaseEquivOfIso {X Y : FinitePointed} (e : X ≅ Y) : Nonbase X ≃ Nonbase Y := by
  let E : X.obj ≃ Y.obj := (forgetToTypes.mapIso e).toEquiv
  have hp : E X.obj.point = Y.obj.point := e.hom.hom.map_point
  exact E.subtypeEquiv (fun x => by rw [← hp, E.injective.ne_iff])

/-- Reduced cardinality is invariant under pointed isomorphisms. -/
lemma nonbaseCount_iso {X Y : FinitePointed} (e : X ≅ Y) :
    nonbaseCount X = nonbaseCount Y := Nat.card_congr (nonbaseEquivOfIso e)

/-- Nonbasepoints of the explicit pushout are the nonbasepoints of `C` and every
point in the complement of the image of `i`. -/
def nonbasePushoutEquiv {A B : FinitePointed.{u}} (i : A ⟶ B) (C : FinitePointed.{u}) :
    Nonbase (pushoutObj i C) ≃ Nonbase C ⊕ Outside i where
  toFun := by
    rintro ⟨c | b, hn⟩
    · exact Sum.inl ⟨c, fun hc => hn (congrArg Sum.inl hc)⟩
    · exact Sum.inr b
  invFun := fun x => match x with
    | .inl c => ⟨Sum.inl c.val, fun h => c.property (Sum.inl.inj h)⟩
    | .inr b => ⟨Sum.inr b, Sum.inr_ne_inl⟩
  left_inv := by rintro ⟨c | b, _⟩ <;> rfl
  right_inv := by rintro (c | b) <;> rfl

/-- The image of a pointed injection and its complement recover its target,
with the image of the source basepoint as basepoint. -/
noncomputable def imageComplementIso {A B : FinitePointed.{u}} (i : A ⟶ B)
    (hi : Function.Injective (map i)) : pushoutObj i A ≅ B := by
  classical
  let e := (Equiv.sumCongr (Equiv.ofInjective (map i) hi) (Equiv.refl (Outside i))).trans
    (Equiv.Set.sumCompl (Set.range (map i)))
  exact ObjectProperty.isoMk _ (Pointed.Iso.mk e i.hom.map_point)

/-- A pointed injection partitions the nonbasepoints of its target into those of
its source and the points outside its image. -/
noncomputable def nonbaseInjectionEquiv {A B : FinitePointed.{u}} (i : A ⟶ B)
    (hi : Function.Injective (map i)) : Nonbase B ≃ Nonbase A ⊕ Outside i :=
  (nonbaseEquivOfIso (imageComplementIso i hi).symm).trans (nonbasePushoutEquiv i A)

/-- For any cofiber pushout along a map into the zero object, the induced pointed
isomorphism with the complement model identifies the nonbasepoints of the
cofiber with precisely the elements outside the image of the cofibration. -/
noncomputable def nonbaseCofiberEquiv {A B Q : FinitePointed.{u}} {i : A ⟶ B} {g : B ⟶ Q}
    {z : A ⟶ (0 : FinitePointed.{u})} {j : (0 : FinitePointed.{u}) ⟶ Q}
    (hi : Function.Injective (map i)) (h : IsPushout z i j g) : Nonbase Q ≃ Outside i := by
  let e : (0 : FinitePointed.{u}) ≅ singleton := (isZero_zero _).iso isZero_singleton
  letI : IsEmpty (Nonbase (0 : FinitePointed.{u})) := ⟨fun x =>
    (nonbaseEquivOfIso e x).property (Subsingleton.elim _ _)⟩
  let cmp := h.isoIsPushout _ _ (isPushout_complement i hi z)
  exact (nonbaseEquivOfIso cmp).trans ((nonbasePushoutEquiv i (0 : FinitePointed.{u})).trans
    (Equiv.emptySum _ _))

/-- The complement correspondence sends an outside element to its image under the
actual quotient leg of the supplied cofiber square. -/
lemma nonbaseCofiberEquiv_symm_val {A B Q : FinitePointed.{u}} {i : A ⟶ B} {g : B ⟶ Q}
    {z : A ⟶ (0 : FinitePointed.{u})} {j : (0 : FinitePointed.{u}) ⟶ Q}
    (hi : Function.Injective (map i)) (h : IsPushout z i j g) (b : Outside i) :
    ((nonbaseCofiberEquiv hi h).symm b).val = map g b.val := by
  let model := isPushout_complement i hi z
  let cmp := h.isoIsPushout _ _ model
  change map cmp.inv (Sum.inr b) = map g b.val
  rw [← pushoutRight_outside i hi z b]
  exact congrFun (congrArg map (h.inr_isoIsPushout_inv _ _ model)) b.val

/-- Reduced cardinality is additive on every native finite-pointed cofibration
sequence, including cofiber objects not constructed by the complement model. -/
lemma nonbaseCount_additive {A B Q : FinitePointed.{u}} {i : A ⟶ B} {g : B ⟶ Q}
    (h : IsCofibrationSequence i g) : nonbaseCount B = nonbaseCount A + nonbaseCount Q := by
  obtain ⟨hi, z, j, hpush⟩ := h
  have hinj : Function.Injective (map i) := (injections_iff i).1 hi
  calc
    nonbaseCount B = Nat.card (Nonbase A ⊕ Outside i) :=
      Nat.card_congr (nonbaseInjectionEquiv i hinj)
    _ = nonbaseCount A + Nat.card (Outside i) := Nat.card_sum
    _ = nonbaseCount A + nonbaseCount Q := by
      exact congrArg (nonbaseCount A + ·) (Nat.card_congr (nonbaseCofiberEquiv hinj hpush)).symm

/-- Reduced cardinality as an integer on isomorphism classes of finite pointed sets. -/
noncomputable def countOnSkeleton : Skeleton FinitePointed.{u} → ℤ :=
  Quotient.lift (fun X : FinitePointed.{u} => (nonbaseCount X : ℤ))
    (fun _ _ ⟨e⟩ => congrArg (fun n : ℕ => (n : ℤ)) (nonbaseCount_iso e))

/-- The native Waldhausen K₀ homomorphism sending each finite pointed set to its
number of nonbasepoints, viewed as an integer. -/
noncomputable def k0NonbaseCount : K0 FinitePointed.{u} →+ ℤ :=
  K0.lift countOnSkeleton
    (fun f hf => by
      have : IsIso f := hf
      exact congrArg (fun n : ℕ => (n : ℤ)) (nonbaseCount_iso (asIso f)))
    (fun {X Y Z} _ _ h => by
      change (nonbaseCount Y : ℤ) = (nonbaseCount X : ℤ) + (nonbaseCount Z : ℤ)
      simpa only [Int.natCast_add] using
        congrArg (fun n : ℕ => (n : ℤ)) (nonbaseCount_additive h))

/-- The value of the reduced cardinality homomorphism on an object class. -/
@[simp] lemma k0NonbaseCount_mk (X : FinitePointed.{u}) :
    k0NonbaseCount (K0.mk X) = (nonbaseCount X : ℤ) := K0.lift_mk _ _ _ X

end FinitePointed
