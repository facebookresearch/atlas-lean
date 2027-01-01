/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Economics

/-- Lower-rung applicants prefer the nearer rung: for real employment values
`J_minus_t < J_minus_one < J_zero < J_one` and nonnegative weights `q_one < q_zero`,
interpreted as employment probabilities when they are at most one, weak preference for the nearer
rung at `J_minus_one` becomes strict preference at `J_minus_t`.

Source: A. Delacroix and S. Shi, *Directed search on the job and the wage ladder*,
International Economic Review 47(2):651–699 (2006), Section 4.1, Lemma 2,
with proof in Appendix A. This is the numerical specialization of the wage-ladder lemma.
https://doi.org/10.1111/j.1468-2354.2006.00392.x -/
theorem_wanted lower_rung_applicants_prefer_nearer_rung
    (J_minus_t J_minus_one J_zero J_one q_zero q_one : ℝ)
    (h_lower : J_minus_t < J_minus_one)
    (h_current : J_minus_one < J_zero)
    (h_upper : J_zero < J_one)
    (h_probability_lt : q_one < q_zero)
    (h_probability_nonneg : 0 ≤ q_one)
    (h_preference : q_one * (J_one - J_minus_one) ≤ q_zero * (J_zero - J_minus_one)) :
    q_one * (J_one - J_minus_t) < q_zero * (J_zero - J_minus_t)

end WantedExt.Economics
