/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Sqrt478DyadicGeneratorFromSeven

open MetaMathlibExt NumberField Ideal
open scoped NumberField

example {K : Type*} [Field K] [NumberField K] (hK : Module.finrank ℚ K = 2)
    (t : K) (h : t ^ 2 = 478) :
    ∃ s : 𝓞 K, (s : K) = t ∧ (span ({2, s} : Set (𝓞 K))).IsPrime := by
  obtain ⟨s, hs, _, _, hp, _⟩ := sqrt_478_dyadic_generator_from_seven hK t h
  exact ⟨s, hs, hp⟩
