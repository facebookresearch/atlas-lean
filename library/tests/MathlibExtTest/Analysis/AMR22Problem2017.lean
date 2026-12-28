/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AMR22Problem2017

namespace MathlibExtTest.Analysis.AMR22Problem2017

open MathlibExt.Analysis.AMR22Problem2017Wanted

example : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Complex.IsTranscendental f ∧
    ∀ᶠ r in Filter.atTop, haymanB f r < 1 / 4 := by
  obtain ⟨f, hf, ht, hlim⟩ : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Complex.IsTranscendental f ∧
      haymanLimsup f < ((1 / 4 : ℝ) : EReal) := by
    by_contra! h
    exact conjecture_refuted fun f hf ht => h f hf ht
  have hev : ∀ᶠ r in Filter.atTop, (haymanB f r : EReal) < ((1 / 4 : ℝ) : EReal) :=
    Filter.eventually_lt_of_limsup_lt hlim
  exact ⟨f, hf, ht, hev.mono fun _ hr => EReal.coe_lt_coe_iff.mp hr⟩

end MathlibExtTest.Analysis.AMR22Problem2017
