/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraCongruence
import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Tactic.Linter.Style -- shake: keep

namespace MathlibExtTest.ModelTheory.AlgebraCongruence

open FirstOrder Language Structure

private inductive Symbol : ℕ → Type
  | nil : Symbol 0
  | flip : Symbol 1
  | combine : Symbol 2

private def toyLanguage : Language where
  Functions := Symbol
  Relations := fun _ => Empty

/-- Two bits, with a separately chosen operation on each coordinate. -/
private instance pairStructure : toyLanguage.Structure (Bool × Bool) where
  funMap {_} f x := match f with
    | .nil => (true, false)
    | .flip => (!(x 0).1, (x 0).2)
    | .combine => (Bool.xor (x 0).1 (x 1).1, (x 0).2 || (x 1).2)
  RelMap {_} r := nomatch r

private instance bitStructure : toyLanguage.Structure Bool where
  funMap {_} f x := match f with
    | .nil => true
    | .flip => !(x 0)
    | .combine => Bool.xor (x 0) (x 1)
  RelMap {_} r := nomatch r

private instance : IsFiniteTypeAlgebra toyLanguage (Bool × Bool) where
  isAlgebraic n := (inferInstance : IsEmpty Empty)
  finite_functions := by
    refine Finite.of_surjective
      (![⟨0, Symbol.nil⟩, ⟨1, Symbol.flip⟩, ⟨2, Symbol.combine⟩] :
        Fin 3 → Σ n, toyLanguage.Functions n) ?_
    rintro ⟨_, f⟩
    cases f
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  nonempty := ⟨(false, false)⟩

private def firstBit : toyLanguage.Hom (Bool × Bool) Bool where
  toFun := Prod.fst
  map_fun' f _ := by cases f <;> rfl
  map_rel' r := nomatch r

/-- The first-bit congruence identifies distinct inputs; a homomorphism proves it compatible. -/
example : IsAlgebraCongruence toyLanguage (Bool × Bool) (fun x y => x.1 = y.1) :=
  firstBit.isAlgebraCongruence_ker

example : (false, false) ≠ (false, true) ∧ firstBit (false, false) = firstBit (false, true) :=
  ⟨by decide, rfl⟩

private def parity (x : Bool × Bool) : Bool := Bool.xor x.1 x.2

/-- Equal parity is an equivalence relation, so it is the algebra compatibility that fails. -/
example : IsEquiv (Bool × Bool) (fun x y => parity x = parity y) :=
  IsEquiv.of_equivalence ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

example : ¬ IsAlgebraCongruence toyLanguage (Bool × Bool) (fun x y => parity x = parity y) := by
  intro hc
  let x : Fin 2 → Bool × Bool := ![(false, false), (false, true)]
  let y : Fin 2 → Bool × Bool := ![(true, true), (false, true)]
  have hxy : ∀ i, parity (x i) = parity (y i) := fun i => Fin.cases rfl (fun _ => rfl) i
  have hout := hc.compatible Symbol.combine x y hxy
  change true = false at hout
  exact Bool.noConfusion hout

end MathlibExtTest.ModelTheory.AlgebraCongruence
