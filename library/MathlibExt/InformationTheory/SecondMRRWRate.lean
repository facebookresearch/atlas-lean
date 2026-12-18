/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/B_BinaryCodes.lean` (OpenAI, `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`):
The source file and the applicable license files name no copyright holder.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Authors: OpenAI.
Adapted portions: the formulas in `mrrwG`, `mrrwObjective` and `mrrwRate`, and the
feasible-set and infimum specification in `secondMRRWRate`.
-/

module

public import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

@[expose] public section

namespace InformationTheory

-- `g(v) = h((1 - √(1 - v)) / 2)`, with `h` the binary entropy function in bits.
@[nolint docBlame]
noncomputable def mrrwG (v : ℝ) : ℝ :=
  Real.binEntropy ((1 - Real.sqrt (1 - v)) / 2) / Real.log 2

-- The objective `1 + g(r ^ 2) - g(r ^ 2 + 2 * δ * r + 2 * δ)` of the second rate.
@[nolint docBlame]
noncomputable def mrrwObjective (δ r : ℝ) : ℝ :=
  1 + mrrwG (r ^ 2) - mrrwG (r ^ 2 + 2 * δ * r + 2 * δ)

/-- **Second McEliece–Rodemich–Rumsey–Welch infimum for real δ.** For a real number $\delta$, let
$g(v) = h((1 - \sqrt{1 - v})/2)$, where $h(p) = -p\log_2 p - (1 - p)\log_2(1 - p)$ is the binary
entropy function in bits, read on all of $\mathbb{R}$ with $\sqrt{x} = 0$ for $x < 0$,
$\log_2 x = \log_2 |x|$ for $x \ne 0$ and $\log_2 0 = 0$. The value at $\delta$ is the infimum of
$1 + g(r^2) - g(r^2 + 2\delta r + 2\delta)$ over $0 \le r \le 1 - 2\delta$, endpoints included,
with the infimum of the empty set read as $0$. For $0 < \delta < 1/2$ it is the second
McEliece–Rodemich–Rumsey–Welch rate $R_2(\delta)$; for $\delta > 1/2$ no $r$ is allowed and the
value is $0$.

Source: [R. J. McEliece, E. R. Rodemich, H. Rumsey and L. R. Welch, *New upper bounds on the
rate of a code via the Delsarte–MacWilliams inequalities*][mceliece1977upperbounds], for the
second bound $R_2(\delta)$ for $0 < \delta < 1/2$ (not read; unverified); the bound in this form
is stated in [J. Pang, H. Mahdavifar and S. S. Pradhan, *New bounds on the size of binary codes
with large minimum distance* (Remark 1, (13), p. 2)][pang2022newbounds]; and [OpenAI, *Ten
Advances in Mathematics and Theoretical Computer Science* (ComparatorChallenges/B_BinaryCodes.lean,
lines 161–166)][openai2026tenproofs], which defines this infimum for every real $\delta$. -/
noncomputable def mrrwRate (δ : ℝ) : ℝ :=
  sInf {t : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - 2 * δ ∧ t = mrrwObjective δ r}

-- `mrrwRate` is the same infimum for every real `δ`; it needs neither `hδ` nor `hδ'`.
set_option linter.unusedVariables false in
/-- **Second McEliece–Rodemich–Rumsey–Welch rate.** For `0 < δ < 1 / 2`,
with `g(v) = h((1 - √(1 - v)) / 2)` where `h` is the binary entropy function
in bits, `R₂(δ)` is the infimum of `1 + g(r ^ 2) - g(r ^ 2 + 2 * δ * r + 2 * δ)`
over `0 ≤ r ≤ 1 - 2 * δ`, endpoints included. Logarithms and square roots are
Mathlib's total operations, so `0 * log 0 = 0`, matching the first comparison
rate's conventions.

Source: OpenAI, *Ten Advances in Mathematics and Theoretical Computer Science*,
`ComparatorChallenges/B_BinaryCodes.lean`, `mrrwG`, `mrrwObjective`,
`mrrwRateSet` and `mrrwRate`
(https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/B_BinaryCodes.lean#L154-L166). -/
@[nolint unusedArguments]
noncomputable def secondMRRWRate (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    { R : ℝ // R = sInf {t : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 - 2 * δ ∧
      t = mrrwObjective δ r} } :=
  ⟨mrrwRate δ, rfl⟩

end InformationTheory
