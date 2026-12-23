/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.Tactic

/-! A coproduct of a family with finite support is constructed from a finite coproduct. -/

@[expose] public section

open CategoryTheory Limits
open scoped ZeroObject

namespace CategoryTheory.Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type} (X : I → C) (S : Set I) [Finite S]

noncomputable def finiteSupportCofan : Cofan X := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  exact Cofan.mk (∐ (fun i : S => X i.val))
    (fun i => if hi : i ∈ S then Sigma.ι (fun j : S => X j.val) ⟨i, hi⟩ else 0)

noncomputable def finiteSupportCofanIsColimit
    (hzero : ∀ i : I, i ∉ S → IsZero (X i)) :
    IsColimit (finiteSupportCofan X S) := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  change IsColimit (Cofan.mk (∐ (fun i : S => X i.val))
    (fun i => if hi : i ∈ S then Sigma.ι (fun j : S => X j.val) ⟨i, hi⟩ else 0))
  refine Cofan.IsColimit.mk _
    (fun s => Sigma.desc (fun i : S => s.inj i.val)) ?_ ?_
  · intro s i
    change (if hi : i ∈ S then Sigma.ι (fun j : S => X j.val) ⟨i, hi⟩ else 0) ≫
      Sigma.desc (fun j : S => s.inj j.val) = s.inj i
    by_cases hi : i ∈ S
    · simp only [dite_eq_left hi, Sigma.ι_comp_desc]
    · exact (hzero i hi).eq_of_src _ _
  · intro s m hm
    refine Sigma.hom_ext (f := fun i : S => X i.val) m _ ?_
    intro i
    have hmi := hm i.val
    change (if hi : i.val ∈ S then
      Sigma.ι (fun j : S => X j.val) ⟨i.val, hi⟩ else 0) ≫ m = s.inj i.val at hmi
    simpa only [dite_eq_left i.property, Sigma.ι_comp_desc] using hmi

/-- Zero objects outside an actual finite support do not require an infinite coproduct. -/
theorem hasCoproduct_of_finiteSupport
    (hzero : ∀ i : I, i ∉ S → IsZero (X i)) : HasCoproduct X := by
  exact HasColimit.mk
    ⟨finiteSupportCofan X S, finiteSupportCofanIsColimit X S hzero⟩

end CategoryTheory.Limits
