/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Enriched.Limits.WeightedCoendFubiniIso
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Defs

/-!
# A coupled Boolean weight for weighted Fubini

Each of the two coordinate groups acts by complementation on the same Boolean
weight. These actions cannot come from independent factors of a product weight.
The diagram has the same action. The Hom relations are noninitial, and the
coend retains two classes distinguished by the XOR invariant.

The tests evaluate the actual weighted Fubini comparison on its original
generators, including two different invariant values and a nontrivial relation.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory MonoidalCategory Opposite Limits Enriched
open scoped MonoidalClosed

namespace MathlibExtTest.WeightedCoendFubiniCoupledBool

private abbrev FlipGroup := Multiplicative (ZMod 2)
private abbrev Index := SingleObj FlipGroup
private abbrev ProductIndex := Index × Index

local instance : EnrichedCategory (Type) Index := enrichedCategoryTypeOfCategory Index
local instance : EnrichedCategory (Type) ProductIndex :=
  MathlibExt.DGSource.tensorEnrichedCategory (Type) Index Index

private abbrev star : Index := SingleObj.star FlipGroup
private abbrev point : ProductIndex := (star, star)
private abbrev flip : FlipGroup := Multiplicative.ofAdd (1 : ZMod 2)
private abbrev oneGroup : FlipGroup := 1

private def act (g : FlipGroup) (value : Bool) : Bool :=
  if Multiplicative.toAdd g = 0 then value else !value

private theorem act_mul (g h : FlipGroup) (value : Bool) :
    act (g * h) value = act g (act h value) := by
  have two : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases two (Multiplicative.toAdd g) with hg | hg <;>
    rcases two (Multiplicative.toAdd h) with hh | hh <;>
    cases value <;> simp [act, toAdd_mul, hg, hh] <;> decide

private def jointAct (p : FlipGroup × FlipGroup) (value : Bool) : Bool :=
  act (p.1 * p.2) value

private theorem jointAct_comp (g₁ g₂ f₁ f₂ : FlipGroup) (value : Bool) :
    jointAct (g₁ * f₁, g₂ * f₂) value =
      jointAct (g₁, g₂) (jointAct (f₁, f₂) value) := by
  have hm : (g₁ * f₁) * (g₂ * f₂) = (g₁ * g₂) * (f₁ * f₂) := by
    calc
      _ = g₁ * (f₁ * g₂) * f₂ := by simp only [mul_assoc]
      _ = g₁ * (g₂ * f₁) * f₂ := by rw [mul_comm f₁ g₂]
      _ = _ := by simp only [mul_assoc]
  exact (congrArg (fun g => act g value) hm).trans (act_mul (g₁ * g₂) (f₁ * f₂) value)

private def diagram : EnrichedFunctor (Type) ProductIndex (Type) where
  obj _ := Bool
  map _ _ := ↾fun p => (↾fun value => jointAct p value : Bool ⟶ Bool)
  map_id _ := by
    ext ⟨⟩
    change (_ : Bool ⟶ Bool) = _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext value
    rfl
  map_comp _ _ _ := by
    ext ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩
    change (_ : Bool ⟶ Bool) = _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext value
    exact jointAct_comp g₁ g₂ f₁ f₂ value

private def weight : EnrichedFunctor (Type) ProductIndexᵒᵖ (Type) where
  obj _ := Bool
  map _ _ := ↾fun p => (↾fun value => jointAct p value : Bool ⟶ Bool)
  map_id _ := by
    ext ⟨⟩
    change (_ : Bool ⟶ Bool) = _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext value
    rfl
  map_comp _ _ _ := by
    change (_ : (FlipGroup × FlipGroup) × (FlipGroup × FlipGroup) ⟶ (Bool ⟶ Bool)) = _
    ext ⟨⟨f₁, f₂⟩, ⟨g₁, g₂⟩⟩
    change FlipGroup at f₁
    change FlipGroup at f₂
    change FlipGroup at g₁
    change FlipGroup at g₂
    change (_ : Bool ⟶ Bool) = _
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext value
    change jointAct (f₁ * g₁, f₂ * g₂) value =
      jointAct (g₁, g₂) (jointAct (f₁, f₂) value)
    simpa only [mul_comm f₁ g₁, mul_comm f₂ g₂] using
      jointAct_comp g₁ g₂ f₁ f₂ value

private theorem weight_first_flip (value : Bool) :
    MonoidalClosed.uncurry (weight.map (op point) (op point)) (value, (flip, oneGroup)) =
      !value := rfl

private theorem weight_second_flip (value : Bool) :
    MonoidalClosed.uncurry (weight.map (op point) (op point)) (value, (oneGroup, flip)) =
      !value := rfl

-- No independent product factors can give these two coinciding nontrivial actions.
private theorem no_separated_weight (P Q : Type) (e : Bool ≃ P × Q)
    (u : P → P) (v : Q → Q)
    (first : ∀ b,
      e (MonoidalClosed.uncurry (weight.map (op point) (op point)) (b, (flip, oneGroup))) =
        (u (e b).1, (e b).2))
    (second : ∀ b,
      e (MonoidalClosed.uncurry (weight.map (op point) (op point)) (b, (oneGroup, flip))) =
        ((e b).1, v (e b).2)) : False := by
  have hFirst := first false
  have hSecond := second false
  rw [weight_first_flip] at hFirst
  rw [weight_second_flip] at hSecond
  have hp := congrArg (fun z : P × Q => z.1) hSecond
  have hq := congrArg (fun z : P × Q => z.2) hFirst
  change (e true).1 = (e false).1 at hp
  change (e true).2 = (e false).2 at hq
  have hb : true = false := e.injective (Prod.ext hp hq)
  cases hb

private theorem relations_not_initial :
    ¬ Nonempty (IsInitial (weightedCoend.relations weight diagram (point, point))) := by
  rintro ⟨h⟩
  have he := h.hom_ext (↾fun _ => false) (↾fun _ => true)
  have hb := congrArg (fun f => f (false, ((oneGroup, oneGroup), false))) he
  cases hb

private theorem mixed_relations_nonempty :
    Nonempty (weightedCoend.Fubini.mixedRelations weight diagram (star, star) (star, star)) :=
  ⟨(false, (oneGroup, (oneGroup, false)))⟩

private theorem jointAct_xor (g h : FlipGroup) (w v : Bool) :
    Bool.xor (jointAct (g, h) w) v = Bool.xor w (jointAct (g, h) v) := by
  by_cases hp : Multiplicative.toAdd (g * h) = 0
  · simp [jointAct, act, hp]
  · cases w <;> cases v <;> simp [jointAct, act]

private def integrandInvariant (p : ProductIndex) :
    weightedCoend.objects weight diagram p ⟶ Bool :=
  ↾fun z => Bool.xor z.1 z.2

private theorem invariant_balanced (p q : ProductIndex) :
    weightedCoend.face0 weight diagram p q ≫ integrandInvariant p =
      weightedCoend.face1 weight diagram p q ≫ integrandInvariant q := by
  ext ⟨w, ⟨⟨g, h⟩, v⟩⟩
  exact jointAct_xor g h w v

private abbrev flatGenerator := weightedCoend.ι weight diagram point
private abbrev iteratedGenerator := weightedCoend.Fubini.iteratedGenerator weight diagram star star
private abbrev comparison := weightedCoend.fubiniIso weight diagram
private abbrev invariant := weightedCoend.desc weight diagram integrandInvariant invariant_balanced

private theorem invariant_generator (w v : Bool) :
    (flatGenerator ≫ invariant) (w, v) = Bool.xor w v :=
  congrArg (fun f => f (w, v))
    (weightedCoend.ι_desc weight diagram integrandInvariant invariant_balanced point)

private theorem comparison_generator (w v : Bool) :
    (iteratedGenerator ≫ comparison.hom) (w, v) = flatGenerator (w, v) :=
  congrArg (fun f => f (w, v))
    (weightedCoend.fubiniIso_hom_generator weight diagram star star)

private theorem comparison_inverse_generator (w v : Bool) :
    (flatGenerator ≫ comparison.inv) (w, v) = iteratedGenerator (w, v) :=
  congrArg (fun f => f (w, v))
    (weightedCoend.fubiniIso_inv_generator weight diagram star star)

private theorem comparison_value_zero :
    (iteratedGenerator ≫ comparison.hom ≫ invariant) (false, false) = false := by
  change invariant ((iteratedGenerator ≫ comparison.hom) (false, false)) = false
  rw [comparison_generator]
  exact invariant_generator false false

private theorem comparison_value_one :
    (iteratedGenerator ≫ comparison.hom ≫ invariant) (false, true) = true := by
  change invariant ((iteratedGenerator ≫ comparison.hom) (false, true)) = true
  rw [comparison_generator]
  exact invariant_generator false true

private theorem generator_balance (w v : Bool) (g h : FlipGroup) :
    flatGenerator (jointAct (g, h) w, v) = flatGenerator (w, jointAct (g, h) v) :=
  congrArg (fun f => f (w, ((g, h), v))) (weightedCoend.condition weight diagram point point)

private theorem nontrivial_generator_relation :
    flatGenerator (true, false) = flatGenerator (false, true) := by
  have h := generator_balance false false flip 1
  exact h

private theorem distinct_generator_classes :
    flatGenerator (false, false) ≠ flatGenerator (false, true) := by
  intro h
  have he := congrArg (fun z => invariant z) h
  have h0 := invariant_generator false false
  have h1 := invariant_generator false true
  change invariant (flatGenerator (false, false)) = false at h0
  change invariant (flatGenerator (false, true)) = true at h1
  rw [h0, h1] at he
  cases he

end MathlibExtTest.WeightedCoendFubiniCoupledBool
