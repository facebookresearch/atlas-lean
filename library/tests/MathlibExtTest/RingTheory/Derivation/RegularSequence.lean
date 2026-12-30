/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Derivation.RegularSequence

/-!
# The one-element case

Over a characteristic-zero field, test the dual derivation criterion on a
single nonunit in a Noetherian local algebra and the divisibility assertion
for the zero ideal and exponent two.
-/

open RingTheory

variable {k R : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  (D : Derivation k R R) (x : R) (hx : D x = 1)

include hx

example [IsNoetherianRing R] [IsLocalRing R] (hu : ¬IsUnit x) :
    Sequence.IsWeaklyRegular R [x] := by
  simpa [List.ofFn_succ] using Derivation.isWeaklyRegular_of_dual
    (fun _ : Fin 1 => x) (fun _ => D) (fun _ => hu) (fun _ => hx)
    (fun i j h => (h (Subsingleton.elim i j)).elim) id Function.injective_id

example (a : R) (h : x * a = 0) :
    (Ideal.Quotient.mk (⊥ : Ideal R) x) ^ 2 ∣ Ideal.Quotient.mk ⊥ a :=
  D.pow_dvd_quotient hx (by simp) (by simpa using h) 2
