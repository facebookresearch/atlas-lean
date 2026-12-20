/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from leanprover/lean-eval, commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.FractionalExpectationThresholds` (problem
annals_fractional_expectation_thresholds, submitted by David Ledvinka); original statement from
ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-2-FractionalExpectationThresholds.lean.
The following notice applies to the adapted portions:
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka

The statement and docstring of `theorem_1_1` have been moved here, with its full name, from
`WantedExt.Combinatorics.FractionalExpectationThresholdsWanted`, where the benchmark's single
constant and bound are expressed by an existential statement. The proofs here are new; the
constant `K` and the reduction `threshold_le_of_integral_bound` are those of
`MathlibExt.Combinatorics.FractionalExpectationThresholds`. lean-eval ships no NOTICE file.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import MathlibExt.Combinatorics.FractionalExpectationThresholds
public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Threshold

/-!
# Thresholds versus fractional expectation-thresholds

Frankston, Kahn, Narayanan and Park's Theorem 1.1, in the form stated here: for every finite
ground set and every increasing family whose largest minimal member has at least two elements,
the threshold is at most a universal constant times the fractional expectation-threshold times
the natural logarithm of that size. The reduction `threshold_le_of_integral_bound` assumes Park
and Vondrák's integral estimate; this module discharges that assumption with
`KahnKalai.threshold_le_six_mul_expectationThreshold`, which gives the bound with the constant
`K = 12 / Real.log 2`.

* `p_c_le_K_mul_q_f_mul_log`: the bound with the constant `K`.
* `theorem_1_1`: the existence of a universal constant.

## References

* [K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
  expectation-thresholds* (§1, Theorem 1.1, p. 1)][frankston2019thresholds]
* [B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
  (§2.3, pp. 5–6)][park2023nonuniform]
-/

@[expose] public section

namespace MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
namespace FractionalExpectationThresholds

/-- **Thresholds versus fractional expectation-thresholds, with the constant $K = 12/\ln 2$.**
For every finite type $X$ and every increasing family $\mathcal F$ of subsets of $X$ whose
largest inclusion-minimal member has size $\ell(\mathcal F)\ge 2$,
$$p_c(\mathcal F) \le K\,q_f(\mathcal F)\ln\ell(\mathcal F), \qquad K = 12/\ln 2,$$
where $p_c$ is the threshold, $q_f$ the fractional expectation-threshold and $\ln$ the natural
logarithm.

Source: [K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds* (§1, Theorem 1.1, p. 1)][frankston2019thresholds], for the form of the
bound, with an unspecified constant and for every increasing family. The constant $12/\ln 2$ and
the passage to $q_f$ from the integral estimate with $L = 6$ of
[B. Park and J. Vondrák, *A simple proof of the non-uniform Kahn–Kalai conjecture*
(§2.3, pp. 5–6)][park2023nonuniform] are derived here. -/
theorem p_c_le_K_mul_q_f_mul_log {X : Type*} [Fintype X] (𝓕 : Set (Set X)) (h𝓕 : IsUpperSet 𝓕)
    (hl : 2 ≤ l 𝓕) : (p_c 𝓕 : ℝ) ≤ K * q_f 𝓕 * Real.log (l 𝓕) :=
  threshold_le_of_integral_bound
    (fun H _ _ _ hr hH => KahnKalai.threshold_le_six_mul_expectationThreshold H hr hH) 𝓕 h𝓕 hl

universe u

/-- **Thresholds versus fractional expectation-thresholds.** There is a real constant $C$ such that,
for every finite set $X$ and every increasing family $\mathcal F$ of subsets of $X$ whose largest
inclusion-minimal member has size $\ell(\mathcal F)\ge 2$,
$$p_c(\mathcal F) \le C\,q_f(\mathcal F)\ln\ell(\mathcal F),$$
where $p_c$ is the threshold, $q_f$ the fractional expectation-threshold and $\ln$ the natural
logarithm.

Source: [K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds* (§1, Theorem 1.1, p. 1)][frankston2019thresholds]. The source states the
bound for every increasing family; this statement uses the restriction $\ell(\mathcal F)\ge 2$. -/
theorem theorem_1_1 : ∃ C : ℝ, ∀ (X : Type u) [Fintype X] (𝓕 : Set (Set X)),
    IsUpperSet 𝓕 → 2 ≤ l 𝓕 → (p_c 𝓕 : ℝ) ≤ C * q_f 𝓕 * Real.log (l 𝓕) :=
  ⟨K, fun _ _ 𝓕 h𝓕 hl => p_c_le_K_mul_q_f_mul_log 𝓕 h𝓕 hl⟩

end FractionalExpectationThresholds
end MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
