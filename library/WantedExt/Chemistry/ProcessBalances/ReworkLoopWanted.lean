/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

namespace Domains.Chemistry.ProcessBalances

/-- **Steady throughput of a rework loop.** An operation receives fresh feed $f \ge 0$.
Its output splits into three disjoint streams: good product, scrap and rework. Their
fractions $g,s,r$ are nonnegative and satisfy $g+s+r=1$. With all rework returned to
the input, a throughput $x$ is steady exactly when $x=f+rx$.

If $r<1$, the unique real solution is $x=f/(1-r)$. The good and scrap flows $gx$ and
$sx$ then sum to $f$. If $r=1$, no real throughput solves the balance for $f>0$,
whereas every real throughput solves it for $f=0$.

Source: [J. B. Rawlings and J. G. Ekerdt, *Chemical Reactor Analysis and Design Fundamentals*
(2nd ed., seventh printing, §4.3, Eq. 4.36, p. 127)][rawlings2026reactor] (not read; unverified).
The citation is for the species balance, not the conclusions about the rework loop. -/
public theorem_wanted steady_rework_throughput (f g s r : ℝ) :
    0 ≤ f → 0 ≤ g → 0 ≤ s → 0 ≤ r → g + s + r = 1 →
    (r < 1 →
      let x := f / (1 - r)
      (∀ y : ℝ, y = f + r * y ↔ y = x) ∧ g * x + s * x = f) ∧
    (r = 1 → 0 < f → ¬ ∃ x : ℝ, x = f + r * x) ∧
    (r = 1 → f = 0 → ∀ x : ℝ, x = f + r * x)

end Domains.Chemistry.ProcessBalances
