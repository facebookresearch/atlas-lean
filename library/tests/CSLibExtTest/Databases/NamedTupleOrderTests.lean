/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Databases.NamedTupleOrder

/-!
# Tests for reading named tuples in column order

After the general formulas, the attributes in the example are the natural numbers 3 and 5. The
numbering puts 5 in the first column, so the columns do not follow the usual order of the
attributes.
-/

namespace Cslib.Databases.NamedTupleOrderTests

open Tuple

section General

variable {A D : Type*} {V : Set A} (hV : V.Finite) {q : V → Fin hV.toFinset.card}
  (hq : Function.Bijective q)

-- The value at a column, and the value of the inverse at an attribute inside and outside `V`.
example (t : {t : Tuple A D // t.IsOver hV.toFinset}) (i : Fin hV.toFinset.card) :
    some (columnEquiv hV q hq t i) = t.1 ((Equiv.ofBijective q hq).symm i) := by simp
example (x : Fin hV.toFinset.card → D) (a : V) :
    ((columnEquiv hV q hq).symm x).1 a = some (x (q a)) := by simp
example (x : Fin hV.toFinset.card → D) (a : A) (ha : a ∉ V) :
    ((columnEquiv hV q hq).symm x).1 a = none := by simp [ha]

-- For the total function `f` that a tuple is on its schema, this is `Equiv.arrowCongr`.
example (t : {t : Tuple A D // t.IsOver hV.toFinset}) (f : V → D)
    (hf : ∀ a : V, t.1 a = some (f a)) :
    columnEquiv hV q hq t = (Equiv.ofBijective q hq).arrowCongr (Equiv.refl D) f := by
  ext i
  simp [hf]

-- Every finite set of attributes has a numbering.
example : ∃ q : V → Fin hV.toFinset.card, Function.Bijective q :=
  ⟨_, (hV.subtypeEquivToFinset.trans hV.toFinset.equivFin).bijective⟩

-- A schema may also be given as a `Finset`.
example (S : Finset A) (q : ↥(S : Set A) → Fin S.finite_toSet.toFinset.card)
    (hq : Function.Bijective q) (t : Tuple A D) (ht : t.IsOver S) (a : A) (ha : a ∈ S) :
    some (columnEquiv S.finite_toSet q hq ⟨t, by simpa using ht⟩ (q ⟨a, ha⟩)) = t a := by simp

-- Over the empty schema there is exactly one named tuple, even when there are no values.
example (h : (∅ : Set A).Finite) {q : (∅ : Set A) → Fin h.toFinset.card}
    (hq : Function.Bijective q) : Nonempty (Unique {t : Tuple A D // t.IsOver h.toFinset}) := by
  have : IsEmpty (Fin h.toFinset.card) := by simp
  exact ⟨(columnEquiv h q hq).unique⟩

end General

private abbrev U : Set ℕ := {3, 5}

private theorem hU : U.Finite := Set.toFinite U

private theorem two_eq : 2 = hU.toFinset.card := by simp [Set.Finite.toFinset]

private def column (a : U) : Fin 2 := if a.1 = 5 then 0 else 1

private theorem column_bijective : Function.Bijective column := by decide

private noncomputable def p (a : U) : Fin hU.toFinset.card := Fin.cast two_eq (column a)

private theorem hp : Function.Bijective p := (finCongr two_eq).bijective.comp column_bijective

private def t : {t : Tuple ℕ String // t.IsOver hU.toFinset} :=
  ⟨fun a => if a = 3 then some "x" else if a = 5 then some "y" else none, fun a => by
    by_cases h : a = 3 <;> by_cases h' : a = 5 <;> simp [h, h']⟩

private theorem read (a : U) : some (columnEquiv hU p hp t (p a)) = t.1 a := by simp

-- The value at 5 comes first and the value at 3 second.
example : columnEquiv hU p hp t (Fin.cast two_eq 0) = "y" :=
  Option.some_injective _ (read ⟨5, by simp⟩)
example : columnEquiv hU p hp t (Fin.cast two_eq 1) = "x" :=
  Option.some_injective _ (read ⟨3, by simp⟩)

private theorem write (x : Fin hU.toFinset.card → String) (a : U) :
    ((columnEquiv hU p hp).symm x).1 a = some (x (p a)) := by simp

-- Back from a positional tuple, 5 takes the first value, 3 the second, and 4 stays undefined.
example (x : Fin hU.toFinset.card → String) :
    ((columnEquiv hU p hp).symm x).1 5 = some (x (Fin.cast two_eq 0)) := write x ⟨5, by simp⟩
example (x : Fin hU.toFinset.card → String) :
    ((columnEquiv hU p hp).symm x).1 3 = some (x (Fin.cast two_eq 1)) := write x ⟨3, by simp⟩
example (x : Fin hU.toFinset.card → String) : ((columnEquiv hU p hp).symm x).1 4 = none := by
  simp

end Cslib.Databases.NamedTupleOrderTests
