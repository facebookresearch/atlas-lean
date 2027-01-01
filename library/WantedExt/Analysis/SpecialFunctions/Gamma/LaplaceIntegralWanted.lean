/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # A Laplace integral for Euler's gamma function -/

public section

open Filter Topology

namespace Real

/-- **Laplace integral for the gamma function.** For real $t > 0$, write
$f_t(u) = e^{-t(u-1-\log u)}/u$ for $u > 0$. The two limits

$$
L = \lim_{a\downarrow 0} \int_a^1 f_t(u)\,du, \qquad
R = \lim_{b\to+\infty} \int_1^b f_t(u)\,du
$$

exist separately as real numbers, and $\Gamma(t) = (t/e)^t (L+R)$.

Source: Dan Romik, *Complex Analysis Lecture Notes*, MAT 205A, revision of 14 May 2020,
§17.4, proof of Theorem 39, printed pp. 67-68 (not read; unverified). -/
theorem_wanted Gamma_eq_laplace_integral {t : ℝ} (ht : 0 < t) :
    let f : ℝ → ℝ := fun u ↦ exp (-t * (u - 1 - log u)) / u
    ∃ L R : ℝ,
      Tendsto (fun a : ℝ ↦ ∫ u in a..1, f u) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun b : ℝ ↦ ∫ u in (1 : ℝ)..b, f u) atTop (𝓝 R) ∧
      Gamma t = (t / exp 1) ^ t * (L + R)

end Real
