/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The radiation-only tumour model

The model uses a net growth rate, an exponent, a burden and a candidate turning time.
For `lam > 0`, `logBurden` is a primitive of `rate`.
-/

@[expose] public section

namespace WantedExt.Biology.TumourBurdenRadiationWanted

/-- Net per-capita growth rate `p₁ - s₁ e^{-lam t}` at time `t`: exponential
growth at `p₁` minus radiation kill with exponentially decaying dose rate. -/
noncomputable def rate (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 - s1 * Real.exp (-lam * t)

/-- Log-burden `p₁ t - s₁/lam (1 - e^{-lam t})`, with `s₁/0 = 0`: the exponent of the
explicit burden. -/
noncomputable def logBurden (p1 s1 lam : ℝ) (t : ℝ) : ℝ :=
  p1 * t - s1 / lam * (1 - Real.exp (-lam * t))

/-- For real parameters $p_1, s_1, \lambda, x_0$ and real time $t$, the explicit tumour burden is

$$x_0 \exp\!\left(p_1 t - \frac{s_1}{\lambda}(1 - e^{-\lambda t})\right).$$

Division by zero is defined by $a/0 = 0$. -/
noncomputable def burden (p1 s1 lam x0 : ℝ) (t : ℝ) : ℝ :=
  x0 * Real.exp (logBurden p1 s1 lam t)

/-- For real parameters $p_1, s_1, \lambda$, the candidate turning time is
$t^\ast = \log(s_1/p_1)/\lambda$. Here $a/0 = 0$, $\log 0 = 0$ and
$\log a = \log |a|$ for negative $a$. -/
noncomputable def tStar (p1 s1 lam : ℝ) : ℝ :=
  Real.log (s1 / p1) / lam

end WantedExt.Biology.TumourBurdenRadiationWanted
