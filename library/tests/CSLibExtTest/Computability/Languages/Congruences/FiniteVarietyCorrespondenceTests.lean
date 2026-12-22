/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.FiniteVarietyCorrespondence
import Batteries.Tactic.Lint

/-!
# Correspondence tests for finite algebras

The two-element left-zero semigroup reads the first letter of a nonempty word. The ordered
monoid with multiplication `&&` and unit `true` separates the empty word from a false letter.
The inverse maps recover the original language family or algebra class on the nose.
-/

open Cslib.Language.Varieties

private def allAlgebras (s b : Bool) : {P : Set (FiniteAlgebra s b) // IsFiniteVariety P} :=
  ⟨Set.univ, fun _ _ _ _ _ _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩

private def leftZero : FiniteAlgebra false true where
  Carrier := Bool
  semigroup := { mul := fun a _ ↦ a, mul_assoc := fun _ _ _ ↦ rfl }
  order := { le := Eq, lt := fun a b ↦ a = b ∧ ¬ b = a,
             le_refl := Eq.refl, le_trans := fun _ _ _ ↦ Eq.trans,
             le_antisymm := fun _ _ h _ ↦ h }
  stable := fun h _ ↦ h
  unit h := by cases h
  unit_mul h := by cases h
  mul_unit h := by cases h
  eq_of_discrete := fun _ _ _ h ↦ h

private def meetMonoid : FiniteAlgebra true false where
  Carrier := Bool
  semigroup := { mul := (· && ·), mul_assoc := Bool.and_assoc }
  stable := by
    change ∀ {a b p q : Bool}, a ≤ b → p ≤ q → (a && p) ≤ (b && q)
    decide
  unit _ := true
  unit_mul _ x := Bool.true_and x
  mul_unit _ x := Bool.and_true x
  eq_of_discrete h := by cases h

example : (value leftZero id ⟨[true, false], by simp⟩) = true ∧
    value leftZero id ⟨[false, true], by simp⟩ = false := ⟨rfl, rfl⟩

example : ({w : Word false Bool | value leftZero id w = false} : Set (Word false Bool)) ∈
    (semigroupVarietyEquiv (allAlgebras false true)).1 Bool := by
  refine ⟨presentation leftZero, Set.mem_univ _, letter, {false}, fun b ↦ ⟨letter b, rfl⟩, ?_, ?_⟩
  · intro y x h hy; change x = y at h; exact h ▸ hy
  · intro w
    exact (congrArg (fun z : Word false Bool ↦ value leftZero id z = false)
      (subst_id w)).to_iff.symm

example : value meetMonoid id ⟨[], by simp⟩ = true ∧ value meetMonoid id (letter false) = false :=
  ⟨rfl, rfl⟩

example : ({w : Word true Bool | value meetMonoid id w ≤ false} : Set (Word true Bool)) ∈
    (positiveMonoidVarietyEquiv (allAlgebras true false)).1 Bool := by
  refine ⟨presentation meetMonoid, Set.mem_univ _, letter, Set.Iic false,
    fun b ↦ ⟨letter b, rfl⟩, IsLowerSet.Iic _, ?_⟩
  intro w
  exact (congrArg (fun z : Word true Bool ↦ value meetMonoid id z ≤ false) (subst_id w)).to_iff.symm

example (P : {P : Set (FiniteAlgebra false false) // IsFiniteVariety P}) :
    positiveSemigroupVarietyEquiv.symm (positiveSemigroupVarietyEquiv P) = P :=
  Equiv.symm_apply_apply _ _

example (V : {V : ∀ (A : Type) [Finite A], Set (Set (Word false A)) // LanguageVariety false V}) :
    positiveSemigroupVarietyEquiv (positiveSemigroupVarietyEquiv.symm V) = V :=
  Equiv.apply_symm_apply _ _

private def decreasing : Set (FiniteAlgebra false false) := {M | ∀ x y : M.Carrier, x * y ≤ x}

private theorem decreasing_closed : IsFiniteVariety decreasing := by
  rintro T B I _ U hU e he onto f hf reflect x y
  obtain ⟨a, rfl⟩ := onto x
  obtain ⟨b, rfl⟩ := onto y
  have hab : a * b ≤ a := reflect _ _ (fun i ↦ ((hf i).1 a b).le.trans (hU i _ _))
  exact (he.1 a b).ge.trans (he.2.2 hab)

private def meetSemigroup : FiniteAlgebra false false where
  Carrier := Bool
  semigroup := meetMonoid.semigroup
  order := meetMonoid.order
  stable := meetMonoid.stable
  unit h := by cases h
  unit_mul h := by cases h
  mul_unit h := by cases h
  eq_of_discrete h := by cases h

private def hasFalse : Set (Word false Bool) := {w | value meetSemigroup id w ≤ false}

example : hasFalse ∈ (positiveSemigroupVarietyEquiv ⟨decreasing, decreasing_closed⟩).1 Bool ∧
    hasFalseᶜ ∉ (positiveSemigroupVarietyEquiv ⟨decreasing, decreasing_closed⟩).1 Bool := by
  constructor
  · refine ⟨presentation meetSemigroup, ?_, letter, Set.Iic false, fun b ↦ ⟨letter b, rfl⟩,
      IsLowerSet.Iic _, ?_⟩
    · intro x y
      have hmul : ∀ x y : Bool, (x && y) ≤ x := by decide
      exact (represent_mul meetSemigroup x y).le.trans (hmul x y)
    · intro w
      exact (congrArg (fun z : Word false Bool ↦ value meetSemigroup id z ≤ false)
        (subst_id w)).to_iff.symm
  · rintro ⟨T, hT, f, D, _, hd, h⟩
    have ha : letter true ∈ hasFalseᶜ := by change ¬ true ≤ false; decide
    have hn : joinWord (letter true) (letter false) ∉ hasFalseᶜ := by
      change ¬ ¬ false ≤ false
      decide
    apply hn
    apply (h _).mpr
    apply hd _ ((h _).mp ha)
    exact (congrArg T.val (subst_join f (letter true) (letter false))).le.trans
      ((product_val T _ _).ge.trans (hT _ _))

#print axioms languages_eq_arbitraryMorphismFamily
#print axioms eilenberg_variety_theorem
#print axioms mem_iff_syntacticAlgebra
#print axioms semigroupVarietyEquiv
#print axioms positiveMonoidVarietyEquiv
#print axioms positiveSemigroupVarietyEquiv
#lint only unusedArguments in
  CSLibExt.Computability.Languages.Congruences.FiniteVarietyCorrespondence
