/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`benchmark/level1/ma_proofbench_l1_74.lean` (openbmb/ma-proofbench),
at commit 31bab4c78fd1b0c464e767d62e9202163d1e9029: the theorem statement.
Authors: L. Pu et al. (MA-ProofBench, arXiv:2606.13782).
MIT License

Copyright (c) 2026 OpenBMB

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
module

public import Mathlib.Data.PNat.Notation
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed points of maps with contracting iterates

A null sequence of Lipschitz bounds gives a positive iterate with bound below one.
The fixed point of that contracting iterate is also fixed by the original map.
-/

open Filter Topology

namespace MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted

/-- **Fixed points of maps whose iterates have null Lipschitz constants.** Let $X$ be a nonempty
complete metric space, let $f : X \to X$, and write $f^n$ for the $n$-th iterate of $f$. Let
$(q_n)_{n \in \mathbb{N}}$ be a sequence of real numbers with $q_n \to 0$ such that
$d(f^n(x), f^n(y)) \le q_n \, d(x, y)$ for every $n \ge 1$ and all $x, y \in X$. Then $f$ has a
fixed point: there is $x \in X$ with $f(x) = x$.

The source's setting, with each $q_n$ nonnegative, is a special case: the sign of $q_n$ is not
needed, since $\max(q_n, 0)$ is also a Lipschitz bound for $f^n$.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level I (Operator theory; Nonlinear
operators and their properties), `benchmark/level1/ma_proofbench_l1_74.lean` at
openbmb/ma-proofbench@31bab4c.
-/
public theorem exists_fixedPoint_of_iterate_lipschitz_tendsto_zero
    (X : Type*) [MetricSpace X] [CompleteSpace X] [Nonempty X] (f : X → X) (q : ℕ → ℝ)
    (hLip : ∀ n : ℕ+, ∀ x y : X, dist ((f^[n]) x) ((f^[n]) y) ≤ q n * dist x y)
    (hq_null : Tendsto q atTop (𝓝 (0 : ℝ))) :
    ∃ x : X, f x = x := by
  have hlt : ∀ᶠ n in atTop, q n < 1 := hq_null.eventually_lt_const zero_lt_one
  obtain ⟨n, hn, hqn⟩ := ((eventually_gt_atTop 0).and hlt).exists
  have hc : ContractingWith ⟨max (q n) 0, le_max_right _ _⟩ f^[n] :=
    ⟨by
      change max (q n) 0 < 1
      exact max_lt hqn zero_lt_one,
     LipschitzWith.of_dist_le_mul fun x y =>
      (hLip ⟨n, hn⟩ x y).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)⟩
  exact ⟨_, hc.isFixedPt_fixedPoint_iterate⟩

end MathlibExt.Analysis.Calculus.IterateLipschitzNullFixedPointWanted
