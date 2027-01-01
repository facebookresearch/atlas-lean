/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.Process.PoissonProcess

/-!
# Processes under Poisson resetting

A process under Poisson resetting runs a base process between the epochs of an independent
Poisson clock and restarts it at each epoch. Given runs $X^{(0)}, X^{(1)}, \dots$ of the base
process and the durations $\Delta_1, \Delta_2, \dots$ between epochs, the process at time $t$ is
the run $X^{(N_t)}$ at the time $t - \tau_{N_t}$ elapsed since the last epoch, where
$\tau_k = \Delta_1 + \dots + \Delta_k$ and $N_t$ counts the epochs $\tau_k \le t$ with $k \ge 1$.

## Main definitions

* `ProbabilityTheory.PoissonResetting.process r hr X T`: the process under resetting at rate `r`
  built from the runs `X k` and the durations `T k` (the `k`-th run and the `(k + 1)`-th
  duration), through `PoissonProcess.count` and `PoissonProcess.arrivalTime`.
* `ProbabilityTheory.PoissonResetting.firstPassageTime r hr X T A`: its first-passage time to
  a set `A`, Mathlib's hitting time `MeasureTheory.hittingAfter` after time `0`.

## References

* [M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*][evans2011diffusion]
  (not read; unverified)
* [M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic resetting and
  applications*][evans2020stochastic] (Section 2) (not read; unverified)
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory.PoissonResetting

variable {Ω E : Type*}

/-- **Process under Poisson resetting.** Let $E$ be a Polish space, let $x_0, x_r \in E$ and
$r > 0$, and fix a time-homogeneous family of laws of a càdlàg process on $E$. Let $X^{(0)}$ be a
run of this process started at $x_0$ and $X^{(1)}, X^{(2)}, \dots$ runs started at $x_r$, all
independent, with $X^{(k)}_s$ the state of the $k$-th run at time $s \ge 0$. Let
$\Delta_1, \Delta_2, \dots$ be independent exponential durations of rate $r$, independent of the
runs, with reset epochs $\tau_0 = 0$ and $\tau_k = \Delta_1 + \dots + \Delta_k$, and let $N_t$ be
the number of $k \ge 1$ with $\tau_k \le t$. The process with Poisson resetting to $x_r$ at rate
$r$ is

$$X^{(r)}_t = X^{(N_t)}_{t - \tau_{N_t}} \qquad (t \ge 0).$$

A path with infinitely many epochs $\tau_k \le t$ has $N_t = 0$, and a negative elapsed time
$t - \tau_{N_t}$ is read as $0$. The rate $r$ and the
condition $r > 0$ are the page's parameters; the formula uses neither, since the rate enters only
through the law of the durations.

Allowing any runs and any durations is introduced here; the setting above is the intended one.
The Lean form is introduced here.

Source: as defined on the repository page `poisson-stochastic-resetting-process.md` in the folder
`poisson-resetting-and-renewal-theory/` of
`graph/roadmap/Probability/stochastic-processes/stochastic-resetting-and-active-particles/`, which
credits [M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*][evans2011diffusion]
(not read; unverified) and [M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic resetting and
applications*][evans2020stochastic] (Section 2) (not read; unverified). -/
noncomputable def process (r : ℝ≥0) (_hr : 0 < r) (X : ℕ → ℝ≥0 → Ω → E) (T : ℕ → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : E :=
  X (PoissonProcess.count T t ω)
    (Real.toNNReal (t - PoissonProcess.arrivalTime T (PoissonProcess.count T t ω) ω)) ω

/-- **First-passage time under resetting.** Let $X^{(r)}_t = X^{(N_t)}_{t - \tau_{N_t}}$ be the
process with Poisson resetting of the runs $X^{(k)}$, the run $X^{(0)}$ starting at $x_0$ and the
runs $X^{(k)}$, $k \ge 1$, at the resetting state $x_r$, where $\tau_0 = 0$ and
$\tau_k = \Delta_1 + \dots + \Delta_k$ for the inter-reset durations $\Delta_k$, and $N_t$ is the
number of $k \ge 1$ with $\tau_k \le t$. For an absorbing target set $A \subseteq E$ with
$x_0, x_r \notin A$, the first-passage time under resetting is

$$T_r = \inf\{t \ge 0 : X^{(r)}_t \in A\},$$

with $T_r = \infty$ when $X^{(r)}$ never enters $A$.

Allowing any set $A$ is introduced here; the absorbing target above is the intended one. The Lean
form, with values in $[0, \infty]$, is introduced here.

Source: as defined on the repository page `poisson-stochastic-resetting-process.md` in the folder
`poisson-resetting-and-renewal-theory/` of
`graph/roadmap/Probability/stochastic-processes/stochastic-resetting-and-active-particles/`, which
credits [M. R. Evans and S. N. Majumdar, *Diffusion with stochastic resetting*][evans2011diffusion]
(not read; unverified) and [M. R. Evans, S. N. Majumdar and G. Schehr, *Stochastic resetting and
applications*][evans2020stochastic] (Section 2) (not read; unverified). -/
noncomputable def firstPassageTime (r : ℝ≥0) (hr : 0 < r) (X : ℕ → ℝ≥0 → Ω → E)
    (T : ℕ → Ω → ℝ) (A : Set E) : Ω → WithTop ℝ≥0 :=
  hittingAfter (process r hr X T) A 0

end ProbabilityTheory.PoissonResetting
