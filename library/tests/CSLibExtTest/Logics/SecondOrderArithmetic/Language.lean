/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.SecondOrderArithmetic.Language
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Basic
import Mathlib.ModelTheory.Semantics

/-!
# Tests for the language of second-order arithmetic

A private evaluation in the natural numbers and their subsets checks how the binders of the two
sorts treat the other variables, and that the abbreviation for equality of set variables says
that the two sets are equal.
-/

namespace Cslib.Logic.SecondOrderArithmetic.L2.Tests

open FirstOrder

private instance instStructureNat : numberLanguage.Structure ℕ where
  funMap f a := match f with
    | .zero => 0
    | .one => 1
    | .add => a 0 + a 1
    | .mul => a 0 * a 1
  RelMap r := nomatch r

private def Holds {n m : ℕ} : Formula n m → (Fin n → ℕ) → (Fin m → Set ℕ) → Prop
  | .equal s t, a, _ => s.realize a = t.realize a
  | .lt s t, a, _ => s.realize a < t.realize a
  | .mem s X, a, A => s.realize a ∈ A X
  | .not φ, a, A => ¬ Holds φ a A
  | .and φ ψ, a, A => Holds φ a A ∧ Holds ψ a A
  | .or φ ψ, a, A => Holds φ a A ∨ Holds ψ a A
  | .imp φ ψ, a, A => Holds φ a A → Holds ψ a A
  | .iff φ ψ, a, A => Holds φ a A ↔ Holds ψ a A
  | .allNat φ, a, A => ∀ x, Holds φ (Fin.cons x a) A
  | .exNat φ, a, A => ∃ x, Holds φ (Fin.cons x a) A
  | .allSet φ, a, A => ∀ S, Holds φ a (Fin.cons S A)
  | .exSet φ, a, A => ∃ S, Holds φ a (Fin.cons S A)

private abbrev zero {n : ℕ} : numberLanguage.Term (Fin n) := .func .zero ![]
private abbrev one {n : ℕ} : numberLanguage.Term (Fin n) := .func .one ![]
private abbrev add {n : ℕ} (s t : numberLanguage.Term (Fin n)) : numberLanguage.Term (Fin n) :=
  .func .add ![s, t]
private abbrev mul {n : ℕ} (s t : numberLanguage.Term (Fin n)) : numberLanguage.Term (Fin n) :=
  .func .mul ![s, t]

-- Number terms are built from variables, both constants, addition and multiplication.
example (a : Fin 2 → ℕ) :
    (add (mul (.var 0) (.var 1)) (add one zero)).realize a = a 0 * a 1 + (1 + 0) := rfl

-- The abbreviation for equality of set variables says exactly that the sets are equal,
-- whatever free number variables are in scope.
example {n m : ℕ} (X Y : Fin m) (a : Fin n → ℕ) (A : Fin m → Set ℕ) :
    Holds (.setEq X Y) a A ↔ A X = A Y :=
  Set.ext_iff.symm

-- A number quantifier shifts the old number variable but not the set variable.
private def initialSegment : Formula 1 1 :=
  .allNat (.imp (.lt (.var 0) (.var 1)) (.mem (.var 0) 0))

example (n : ℕ) (S : Set ℕ) : Holds initialSegment ![n] ![S] ↔ ∀ k < n, k ∈ S := Iff.rfl

-- A set quantifier shifts the old set variable but not the number variable.
example (n : ℕ) (S : Set ℕ) :
    Holds (.exSet (.and (.setEq 0 1) (.mem (.var 0) 0)) : Formula 1 1) ![n] ![S] ↔ n ∈ S := by
  constructor
  · rintro ⟨T, hT, hn⟩
    exact (hT n).1 hn
  · exact fun hn => ⟨S, fun _ => Iff.rfl, hn⟩

-- Induction is a formula with one free set variable and no free number variable.
private def induction : Formula 0 1 :=
  .imp (.and (.mem zero 0) (.allNat (.imp (.mem (.var 0) 0) (.mem (add (.var 0) one) 0))))
    (.allNat (.mem (.var 0) 0))

example (S : Set ℕ) : Holds induction ![] ![S] :=
  fun h n => Nat.rec h.1 (fun k hk => h.2 k hk) n

end Cslib.Logic.SecondOrderArithmetic.L2.Tests
