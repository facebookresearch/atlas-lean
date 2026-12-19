/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeIdealCompatibilityDetectsFiniteCRT

open MetaMathlibExt

example (R : Type*) [CommRing R]
    (h : ∀ A B C : Ideal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C))
    (I : Fin 4 → Ideal R) (a : Fin 4 → R) (hc : ∀ i j, a i - a j ∈ I i ⊔ I j) :
    ∃ x, ∀ i, x - a i ∈ I i :=
  (three_ideal_compatibility_detects_finite_crt R).1.mpr
    ((three_ideal_compatibility_detects_finite_crt R).2.mpr h) 4 I a hc
