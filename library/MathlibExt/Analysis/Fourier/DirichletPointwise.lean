/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Analysis/FourierConvergence.lean` (leanprover/lean-eval,
https://github.com/leanprover/lean-eval), problem `fourier_dirichlet_fejer`, at commit
38361be884302c7edce1908c4aef8296eb2cb27e (manifest
`manifests/problems/fourier_dirichlet_fejer.toml`, rev 1): the statement of
`dirichlet_pointwise` and its docstring.
Copyright 2026 Lean FRO, LLC.
Authors: Kim Morrison
Licensed under the Apache License, Version 2.0 (the "License"); you may not use these portions
except in compliance with the License. You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License
is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express
or implied. See the License for the specific language governing permissions and limitations under
the License. lean-eval ships no `NOTICE` file.

Modification notice (Apache License 2.0, Section 4). ATLAS first converted the benchmark
statement to a wanted declaration under its current namespace. This module moves the statement
from `WantedExt/Analysis/FourierConvergenceWanted.lean` and supplies its proof. ATLAS has since
weakened the benchmark hypothesis `ContDiff ℝ 1 f` to continuity of `f` together with bounded
variation on `[-π, π]`; the benchmark's continuously differentiable statement is a special case.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import MathlibExt.Analysis.Fourier.Fejer

import MathlibExt.Analysis.Fourier.DirichletJordan

/-!
# Dirichlet's pointwise convergence theorem for continuous functions of bounded variation

`dirichlet_pointwise` proves convergence of the symmetric Fourier partial sums of a
continuous, `2π`-periodic complex function of bounded variation on `[-π, π]` at every real
point. The proof specialises the Dirichlet–Jordan theorem
`MathlibExt.Analysis.Fourier.DirichletTheoremWanted.dirichlet_pointwise_convergence`: for a
continuous function both one-sided limits equal the value. The classical statement for
continuously differentiable functions is a special case.
-/

@[expose] public section

namespace MathlibExt.Analysis.FourierConvergenceWanted
namespace Analysis

open Filter Topology
open Fourier.AddCircle.C1FourierSummable

set_option linter.dupNamespace false in
/- **Dirichlet's pointwise convergence theorem** (§46). For every continuous
2π-periodic complex function `f` of bounded variation on `[-π, π]`, the symmetric Fourier
partial sums `S_N(f)(x)` converge to `f(x)` at every point `x ∈ ℝ`. The benchmark's `C¹`
statement is the special case of a continuously differentiable `f`. -/
/-- **Dirichlet's theorem on pointwise convergence of Fourier series.** Let
$f \colon \mathbb{R} \to \mathbb{C}$ be $2\pi$-periodic, continuous, and of bounded variation on
$[-\pi, \pi]$, and for $n \in \mathbb{Z}$ let
$\hat f_n = \frac{1}{2\pi} \int_0^{2\pi} e^{-int} f(t)\,dt$ be the $n$-th Fourier coefficient of
$f$ on $[0, 2\pi]$. Then for every $x \in \mathbb{R}$ the symmetric Fourier partial sums
$S_N(f)(x) = \sum_{n=-N}^{N} \hat f_n e^{inx}$ converge to $f(x)$ as $N \to \infty$.

The classical statement for continuously differentiable $f$ (the cited §46 and the lean-eval
problem) is a special case: a continuously differentiable function is Lipschitz on
$[-\pi, \pi]$, hence of bounded variation there.

Source: P. G. L. Dirichlet (1829) and L. Fejér (1900). Listed as §46 in O. Knill, Some Fundamental
Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `fourier_dirichlet_fejer`. -/
theorem dirichlet_pointwise
    {f : ℝ → ℂ} (_hperiod : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f)
    (hbv : BoundedVariationOn f (Set.Icc (-Real.pi) Real.pi)) (x : ℝ) :
    Tendsto (fun N : ℕ => fourierPartialSum f N x) atTop (𝓝 (f x)) := by
  obtain ⟨lp, lm, hp, hm, hs⟩ :=
    MathlibExt.Analysis.Fourier.DirichletTheoremWanted.dirichlet_pointwise_convergence
      f _hperiod hbv x
  have hp' : lp = f x := tendsto_nhds_unique hp (hcont.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)
  have hm' : lm = f x := tendsto_nhds_unique hm (hcont.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)
  rw [hp', hm', add_self_div_two] at hs
  exact hs

end Analysis

end MathlibExt.Analysis.FourierConvergenceWanted
