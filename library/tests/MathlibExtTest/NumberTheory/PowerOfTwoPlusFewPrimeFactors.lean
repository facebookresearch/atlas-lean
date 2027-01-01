/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PowerOfTwoPlusFewPrimeFactors

namespace MathlibExt.NumberTheory.PowerOfTwoPlusFewPrimeFactorsErdosProblem205Wanted

open Filter

example : ¬ eventuallyRepresentableLogLog := eventuallyRepresentableLogLog_refuted

example : ¬ eventuallyRepresentableEpsLogLog := eventuallyRepresentableEpsLogLog_refuted

example : ¬ eventuallyRepresentableSlowerFunction := eventuallyRepresentableSlowerFunction_refuted

/-- `3 = 2 ^ 1 + 1`, and `1` has no prime factors. -/
example : IsRepresentable (fun _ ↦ 1) 3 := ⟨1, 1, by simp⟩

/-- A constant bound for the number of prime factors is not enough. -/
example (c : ℝ) : ¬ ∀ᶠ n in atTop, IsRepresentable (fun _ ↦ c) n :=
  not_eventually_isRepresentable one_pos <| by
    simpa using (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop)).eventually_ge_atTop c

end MathlibExt.NumberTheory.PowerOfTwoPlusFewPrimeFactorsErdosProblem205Wanted
