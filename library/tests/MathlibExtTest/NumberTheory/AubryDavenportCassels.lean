/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AubryDavenportCassels

open MathlibExt.NumberTheory

#print axioms aubry_davenport_cassels

example (Q : QuadraticForm ℚ (Fin 2 → ℚ))
    (hi : ∀ z : Fin 2 → ℤ, ∃ k : ℤ, Q (fun i ↦ (z i : ℚ)) = k)
    (h : ∀ x : Fin 2 → ℚ, (¬∃ z : Fin 2 → ℤ, x = fun i ↦ (z i : ℚ)) →
      ∃ y : Fin 2 → ℤ, 0 < Q (x - fun i ↦ (y i : ℚ)) ∧ Q (x - fun i ↦ (y i : ℚ)) < 1)
    (hx : ∃ x, Q x = 7) : ∃ z : Fin 2 → ℤ, Q (fun i ↦ (z i : ℚ)) = 7 :=
  aubry_davenport_cassels Q hi h (d := 7) (by simpa using hx)
