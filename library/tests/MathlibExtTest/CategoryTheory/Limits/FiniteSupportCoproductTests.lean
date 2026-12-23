/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.FiniteSupportCoproduct
public import MathlibExt.CategoryTheory.Limits.CofanZeroRestriction
public import MathlibExt.CategoryTheory.Limits.PartialCoproductPresentation

/-! The colimit maps of an infinite family with two supported terms. -/

-- The examples and their fixtures are local to this test module.
set_option linter.privateModule false

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace CategoryTheory.Limits.FiniteSupportCoproductTest

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private def support : Set ℕ := {i | i < 2}

private instance : Finite support :=
  Finite.of_injective (fun i : support => (⟨i.val, i.property⟩ : Fin 2))
    (fun _ _ h => Subtype.ext (congrArg Fin.val h))

private def family (A B : C) (i : ℕ) : C :=
  if i = 0 then A else if i = 1 then B else 0

private theorem zeroOutside (A B : C) (i : ℕ) (hi : i ∉ support) :
    IsZero (family A B i) := by
  change ¬ i < 2 at hi
  have h₀ : i ≠ 0 := by omega
  have h₁ : i ≠ 1 := by omega
  simpa only [family, ite_eq_right h₀, ite_eq_right h₁] using (isZero_zero C)

private def firstLeg (A B : C) : ∀ i, family A B i ⟶ A
  | 0 => 𝟙 A
  | _ + 1 => 0

private def firstCofan (A B : C) : Cofan (family A B) :=
  Cofan.mk A (firstLeg A B)

example (A B : C) :
    (finiteSupportCofan (family A B) support).inj 0 ≫
      (finiteSupportCofanIsColimit (family A B) support (zeroOutside A B)).desc
        (firstCofan A B) = 𝟙 A :=
  (finiteSupportCofanIsColimit (family A B) support (zeroOutside A B)).fac
    (firstCofan A B) (Discrete.mk 0)

example (A B : C) : (finiteSupportCofan (family A B) support).inj 2 = 0 := by
  classical
  have h : (2 : ℕ) ∉ support := by
    change ¬ (2 : ℕ) < 2
    decide
  let familyOnSupport : support → C := fun j => family A B j.val
  change (show family A B 2 ⟶ ∐ familyOnSupport from
    if hi : (2 : ℕ) ∈ support then
      Sigma.ι familyOnSupport (⟨2, hi⟩ : support)
    else 0) = 0
  simp only [dite_eq_right h]

example (A B : C) (X : support → C) (e : ∀ i, X i ≅ family A B i.val) :
    IsColimit (zeroRestrictionCofan support X e (finiteSupportCofan (family A B) support)) :=
  zeroRestrictionCofanIsColimit support X e (finiteSupportCofan (family A B) support)
    (finiteSupportCofanIsColimit (family A B) support (zeroOutside A B))
    (zeroOutside A B)

section PrefixPresentation

variable [HasCoproducts.{0} C]

private def chosenCofanIsColimit {I : Type} (X : I → C) :
    IsColimit (Cofan.mk (∐ X) (Sigma.ι X)) := by
  refine Cofan.IsColimit.mk _ (fun t => Sigma.desc (fun i => t.inj i)) ?_ ?_
  · intro t i
    change Sigma.ι X i ≫ Sigma.desc (fun j => t.inj j) = t.inj i
    simp only [Sigma.ι_comp_desc]
  · intro t f hf
    refine Sigma.hom_ext (f := X) f _ ?_
    intro i
    have hi : Sigma.ι X i ≫ f = t.inj i := hf i
    simpa only [Sigma.ι_comp_desc] using hi

private def chosenPresentation (X : ℕ → C) : PartialCoproductPresentation X := by
  let prefixFamily (N : ℕ) : {m : ℕ // m ≤ N} → C := fun i => X i.val
  exact {
    «prefix» := fun N => ∐ (prefixFamily N)
    total := ∐ X
    ιPrefix := fun N => Sigma.ι (prefixFamily N)
    ιTotal := Sigma.ι X
    isColimitPrefix := fun N => chosenCofanIsColimit (prefixFamily N)
    isColimitTotal := chosenCofanIsColimit X
    step := fun N => Sigma.desc (fun i : {m : ℕ // m ≤ N} =>
      Sigma.ι (prefixFamily (N + 1)) ⟨i.val, Nat.le.step i.property⟩)
    step_ι := by
      intro N i
      simp only [Sigma.ι_comp_desc]
    toTotal := fun N => Sigma.desc (fun i : {m : ℕ // m ≤ N} => Sigma.ι X i.val)
    toTotal_ι := by
      intro N i
      simp only [Sigma.ι_comp_desc] }

example (X : ℕ → C) {E : C} (legs : ∀ n, X n ⟶ E) :
    (chosenPresentation X).compatibleDesc
      (fun N => (chosenPresentation X).toTotal N ≫ Sigma.desc legs) = Sigma.desc legs := by
  let P := chosenPresentation X
  let f : P.total ⟶ E := Sigma.desc legs
  let u (N : ℕ) : P.prefix N ⟶ E := P.toTotal N ≫ f
  have hu (N : ℕ) : P.step N ≫ u (N + 1) = u N :=
    (Category.assoc (P.step N) (P.toTotal (N + 1)) f).symm.trans
      (congrArg (fun g => g ≫ f) (P.step_toTotal N))
  change P.compatibleDesc u = f
  exact (P.compatibleDesc_unique u hu f (fun _ => rfl)).symm

end PrefixPresentation

end CategoryTheory.Limits.FiniteSupportCoproductTest
