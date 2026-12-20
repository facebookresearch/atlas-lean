/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# A measure on shifted real paths

For a measure $P$ on a measurable space $\Omega$, a family of real functions
$X_t$ on $\Omega$ indexed by $t\geq 0$, and $x\in\mathbb R$, `levyProcessLaw X P x`
applies `Measure.map` to $P$ and the path map $\omega\mapsto(t\mapsto x+X_t(\omega))$.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace MathlibExt.Probability

/-- **Law of a Lévy process started at $x$.**

For a measure $P$ on a measurable space $\Omega$, a family $X = (X_t)_{t \ge 0}$ of real
functions on $\Omega$, and $x \in \mathbb{R}$, this is the pushforward of $P$ along the path map
$\omega \mapsto (t \mapsto x + X_t(\omega))$, a measure on path space
$\mathbb{R}_{\ge 0} \to \mathbb{R}$. When $P$ is a probability measure and every $X_t$ is
measurable, it is the law $P_x$ of the shifted process $x + X$ under $P$, and expectation $E_x$
is integration against it. As for Mathlib's `Measure.map`, if the path map is not almost
everywhere measurable it is instead the zero measure when $P = 0$ and otherwise the Dirac mass at
an unspecified path. -/
public noncomputable def levyProcessLaw {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (x : ℝ) : Measure (ℝ≥0 → ℝ) :=
  P.map fun ω t => x + X t ω

end MathlibExt.Probability

end
