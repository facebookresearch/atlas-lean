/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.PrincipalSlope

/-!
# Tests for labels and slopes of principal products
-/

open MathlibExt.NumberTheory.SquarefullSums

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDedekindDomain R]
  (e : R ≃+* Zsqrtd (-(p : ℤ)))

example {I : away p R} {x : R} (hx : (I : Ideal R) = Ideal.span {x})
    (ha : (e x).re = 1) (hb : (e x).im = 1) : slope e I = 1 := by
  simp [slope_eq e hx, ha, hb]

example {J P Q : away p R} {n : ℕ} (hl : label e P = label e Q)
    (h : ((J * P : away p R) : Ideal R) = Ideal.span {(n : R)}) :
    Submodule.IsPrincipal ((J * Q : away p R) : Ideal R) ∧ slope e (J * Q) = 0 := by
  obtain ⟨hc, hs⟩ := replace_factor e hl (idealClass_natCast h)
  exact ⟨(idealClass_eq_one _).mp hc, hs.trans (slope_natCast e h)⟩

example {J A B : away p R} {n : ℕ} (h : idealClass p R (J * A) = 1)
    (ha : idealClass p R A = 1) (hs : slope e A = 1)
    (hab : ((A * B : away p R) : Ideal R) = Ideal.span {(n : R)}) :
    idealClass p R (J * B) = 1 ∧ slope e (J * B) = slope e (J * A) - 2 := by
  simpa [hs] using flip_block e h ha hab
