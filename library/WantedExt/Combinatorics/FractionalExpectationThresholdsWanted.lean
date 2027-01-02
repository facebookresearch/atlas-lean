/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Thresholds versus fractional expectation-thresholds

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka

Portions of this file are taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module
`LeanEval.Combinatorics.FractionalExpectationThresholds` — annals_fractional_expectation_thresholds
(manifest `manifests/problems/annals_fractional_expectation_thresholds.toml`, rev 1,
submitter David Ledvinka, status active) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. The finite-family definitions, adapted from the benchmark, are imported from
`MathlibExt.Combinatorics.FractionalExpectationThresholds` under their existing names.
The imported module defines `K` as `12 / Real.log 2` for the reduction from the integral bound.
Theorem `theorem_1_1` remains open for this fixed `K`.

Mathematical source: K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus
fractional expectation-thresholds*, Annals of Mathematics 194 (2021), Theorem 1.1.
Benchmark source: https://github.com/ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
AnnalsChallenge/AnnalsOfMathematics/2021-194-2-FractionalExpectationThresholds.lean.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.FractionalExpectationThresholds

@[expose] public section

namespace MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
/-!
# A fixed coefficient for fractional expectation-thresholds

Frankston, Kahn, Narayanan and Park prove a bound with an unspecified universal constant.
The statement below asks for the particular coefficient obtained by reduction to the
Park–Vondrák integral estimate.
-/

set_option autoImplicit false

namespace FractionalExpectationThresholds

/-- **Thresholds versus fractional expectation-thresholds.** With $K=12/\ln 2$,
for every finite set $X$ and every increasing family $\mathcal F$ of subsets of $X$ whose largest
inclusion-minimal member has size $\ell(\mathcal F)\ge 2$,
$$p_c(\mathcal F) \le K\,q_f(\mathcal F)\ln\ell(\mathcal F),$$
where $p_c$ is the threshold, $q_f$ the fractional expectation-threshold and $\ln$ the natural
logarithm.

Source: [K. Frankston, J. Kahn, B. Narayanan and J. Park, *Thresholds versus fractional
expectation-thresholds* (§1, Theorem 1.1, p. 1)][frankston2019thresholds]. The original result
gives an unspecified universal constant. The choice $K=12/\ln 2$ for $\ell(\mathcal F)\ge 2$
follows from the Park–Vondrák integral estimate by `threshold_le_of_integral_bound`. -/
public theorem_wanted theorem_1_1 (X : Type*) [Fintype X] (𝓕 : Set (Set X)) (h𝓕 : IsUpperSet 𝓕)
    (hl𝓕 : 2 ≤ l 𝓕) : p_c 𝓕 ≤ K * q_f 𝓕 * Real.log (l 𝓕)

end FractionalExpectationThresholds

end MathlibExt.Combinatorics.FractionalExpectationThresholdsWanted
