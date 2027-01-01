/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The logistic function of a log ratio

`Real.logOdds p` is `log (p / (1 - p))`, the log odds of a probability `p`.
`Real.sigmoid_log_sub_log`: for `a, b > 0`, `sigmoid (log a - log b) = a / (a + b)`. A two-class
posterior `a / (a + b)` is thus the logistic function of the log odds.
-/

@[expose] public section

namespace Real

/-- **Log-odds of a number.** For a real number $p$, the log-odds is $\log(p / (1 - p))$, with $\log
0 = 0$, $\log x = \log |x|$ for $x < 0$, and $p / 0 = 0$; for $p \in (0, 1)$ it is the usual
log-odds of a probability.

Source: introduced here as notation. -/
protected noncomputable def logOdds (p : ℝ) : ℝ := log (p / (1 - p))

/-- **The logistic function of the log odds.** For real numbers $a > 0$ and $b > 0$, the logistic
function $\sigma(z) = 1 / (1 + e^{-z})$ satisfies $\sigma(\log a - \log b) = a / (a + b)$. -/
theorem sigmoid_log_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    sigmoid (log a - log b) = a / (a + b) := by
  rw [sigmoid_def, neg_sub, exp_sub, exp_log hb, exp_log ha]
  field_simp

end Real
