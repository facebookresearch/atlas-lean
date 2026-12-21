/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.Algebraic.CommonTestList

open Cslib.Complexity.Algebraic.CommonTestList MvPolynomial

private def coeff (b : Bool) : Fin 23 := if b then 1 else 2
private def varWire {i : ℕ} : Wire Bool 1 i := .inr (.inl 0)

-- Gate zero subtracts one; later gates multiply that shared result by the input.
private def quadratic : Code Bool 1 4 :=
  ⟨fun i ↦ if h : 0 < i.val then (2, .inr (.inr ⟨0, h⟩), varWire)
    else (1, varWire, .inl true), .inr (.inr 3)⟩

private def linear : Code Bool 1 4 :=
  (fun _ ↦ (1, varWire, .inl false), .inr (.inr 1))

private def value (p : Code Bool 1 4) (x : Fin 23) := (circuit coeff p).evaluate (fun _ ↦ x) ()

#guard value quadratic 0 = 0 && value quadratic 1 = 0
#guard value quadratic 2 = 2 && value linear 2 = 0
#guard value linear 0 = 21 && value linear 1 = 22
#guard [quadratic, linear].all (fun p ↦ [0, 2].any (fun x ↦ value p x != 0))
#guard !([0, 1].any (fun x ↦ value quadratic x != 0))

-- One list of sixteen points is quantified before the choice of circuit.
example (F : Type) [Field F] [Fintype F] (c : Bool → F) :
    ∃ xs : Fin 16 → Fin 1 → F, ∀ p : Code Bool 1 4,
      let q := (circuit (C ∘ c) p).evaluate X ()
      q ≠ 0 → 10 * q.totalDegree < Fintype.card F → ∃ i, (circuit c p).evaluate (xs i) () ≠ 0 :=
  common_list (n := 1) (m := 4) c (by decide) (by decide)
