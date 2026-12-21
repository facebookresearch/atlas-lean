/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NumberField.PureCubicNormTrace

-- The pure generator has trace zero and norm d.
example {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (B : Module.Basis (Fin 3) R S) (t : S) (d : R) (ht : t ^ 3 = algebraMap R S d)
    (h₀ : B 0 = 1) (h₁ : B 1 = t) (h₂ : B 2 = t ^ 2) :
    Algebra.trace R S t = 0 ∧ Algebra.norm R t = d := by
  simpa [h₁] using (Algebra.pure_cubic_norm_trace B t d ht h₀ h₁ h₂ 0 1 0).2
