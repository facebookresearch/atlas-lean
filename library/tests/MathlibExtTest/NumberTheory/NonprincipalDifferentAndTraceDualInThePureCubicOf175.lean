/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NonprincipalDifferentAndTraceDualInThePureCubicOf175

open MetaMathlibExt NumberField
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (a b : 𝓞 K) (A : a ^ 2 = 5 * b)
    (B : b ^ 2 = 7 * a) (C : a * b = 35) (e : Module.Basis (Fin 3) ℤ (𝓞 K))
    (E : ⇑e = ![1, a, b]) : ¬(differentIdeal ℤ (𝓞 K)).IsPrincipal :=
  (nonprincipal_different_and_trace_dual_in_the_pure_cubic_of_175 a b A B C e E).2.2.2.2.2.2.2
