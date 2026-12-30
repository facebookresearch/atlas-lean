/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Quasi-hyperbolic discounted utility

A decision maker with a short-term discount factor $\beta$ and a long-term discount factor
$\delta$ evaluates a finite utility stream $u = (u_0, \dots, u_T)$ at period $t$ by
$U_t^{\beta, \delta}(u) = u_t + \beta \sum_{\tau = 1}^{T - t} \delta^{\tau} u_{t + \tau}$: the
current period gets weight one and every later period $t + \tau$ gets weight
$\beta \delta^{\tau}$.

## Main definitions

* `Domains.Economics.IntertemporalChoice.quasiHyperbolicUtility`: the quasi-hyperbolic
  discounted utility $U_t^{\beta, \delta}(u)$ of a utility stream at a period.
* `Domains.Economics.IntertemporalChoice.exponentialDiscountedUtility`: the exponential
  discounted utility of a utility stream at a period.
* `Domains.Economics.IntertemporalChoice.QuasiHyperbolicWeaklyPrefers`: the ranking of utility
  streams at a period by their quasi-hyperbolic discounted utility.

## References

* [F. Schilbach, *14.13 Psychology and Economics*][schilbach2020time] (MIT OpenCourseWare,
  spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12 February
  2020): slide 11 (exponential discounted utility), slide 40 (exponential and quasi-hyperbolic
  discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and slide 41 (the
  usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$))
  (not read; unverified).
* [D. Laibson, *Golden eggs and hyperbolic discounting*][laibson1997golden]
  (not read; unverified).
* [P. A. Samuelson, *A note on measurement of utility*][samuelson1937note]
  (not read; unverified).
-/

@[expose] public section

namespace Domains.Economics.IntertemporalChoice

/-- **Quasi-hyperbolic discounted utility.** Fix a final period $T \in \mathbb{N}$, a
*short-term discount factor* $\beta$ and a *long-term discount factor* $\delta$ with
$0 < \beta \le 1$ and $0 < \delta \le 1$. A utility stream is a sequence
$u = (u_0, u_1, \dots, u_T)$ of real numbers, where $u_s$ is the instantaneous utility in period
$s$. For a period $t$ with $0 \le t \le T$, the quasi-hyperbolic discounted utility of $u$
evaluated at period $t$ is

$$
U_t^{\beta, \delta}(u) = u_t + \beta \sum_{\tau = 1}^{T - t} \delta^{\tau} u_{t + \tau}
  = u_t + \beta\delta\, u_{t+1} + \beta\delta^2 u_{t+2} + \dots + \beta\delta^{T-t} u_T,
$$

written here as a sum over the later periods $s = t + \tau$, $t < s \le T$, with weight
$\beta \delta^{s - t}$. Periods before $t$ do not enter $U_t^{\beta, \delta}(u)$. At the final
period the sum is empty and $U_T^{\beta, \delta}(u) = u_T$. Allowing any real $\beta$ and
$\delta$ is introduced here; the ranges above are the intended ones.

Source: as defined on the repository page `quasi-hyperbolic-discounted-utility.md` in
`graph/roadmap/Economics/macroeconomic-models/two-period-consumption-and-the-euler-equation/`,
which credits [F. Schilbach, *14.13 Psychology and Economics*][schilbach2020time] (MIT
OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12
February 2020): slide 11 (exponential discounted utility), slide 40 (exponential and
quasi-hyperbolic discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and
slide 41 (the usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$))
(not read; unverified); slides 40 and 41 attribute the quasi-hyperbolic form to
[D. Laibson, *Golden eggs and hyperbolic discounting*][laibson1997golden] (not read; unverified). -/
def quasiHyperbolicUtility {T : ℕ} (β δ : ℝ) (u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  u t + β * ∑ s ∈ Finset.Ioi t, δ ^ ((s : ℕ) - t) * u s

/-- **Exponential discounted utility.** Fix a final period $T \in \mathbb{N}$ and a discount
factor $\delta$ with $0 < \delta \le 1$. For a utility stream $u = (u_0, u_1, \dots, u_T)$ of real
numbers, where $u_s$ is the instantaneous utility in period $s$, and a period $t$ with
$0 \le t \le T$, the exponential discounted utility of $u$ evaluated at period $t$ is

$$
\sum_{\tau = 0}^{T - t} \delta^{\tau} u_{t + \tau},
$$

written here as a sum over the periods $s = t + \tau$, $t \le s \le T$, with weight
$\delta^{s - t}$. Allowing any real $\delta$ is introduced here; the range above is the intended
one.

Source: as defined on the repository page `quasi-hyperbolic-discounted-utility.md` in
`graph/roadmap/Economics/macroeconomic-models/two-period-consumption-and-the-euler-equation/`,
which credits [F. Schilbach, *14.13 Psychology and Economics*][schilbach2020time] (MIT
OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12
February 2020): slide 11 (exponential discounted utility), slide 40 (exponential and
quasi-hyperbolic discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and
slide 41 (the usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$))
(not read; unverified); slide 11 attributes exponential discounted utility to
[P. A. Samuelson, *A note on measurement of utility*][samuelson1937note] (not read; unverified). -/
def exponentialDiscountedUtility {T : ℕ} (δ : ℝ) (u : Fin (T + 1) → ℝ) (t : Fin (T + 1)) : ℝ :=
  ∑ s ∈ Finset.Ici t, δ ^ ((s : ℕ) - t) * u s

/-- **Quasi-hyperbolic weak preference at a period.** Fix a final period $T \in \mathbb{N}$, a
*short-term discount factor* $\beta$ and a *long-term discount factor* $\delta$ with
$0 < \beta \le 1$ and $0 < \delta \le 1$, and a period $t$ with $0 \le t \le T$. At period $t$
the decision maker ranks utility streams $u = (u_0, u_1, \dots, u_T)$ by their quasi-hyperbolic
discounted utility $U_t^{\beta, \delta}$ (`quasiHyperbolicUtility`): a stream $u$ is weakly
preferred to a stream $v$ at period $t$ when $U_t^{\beta, \delta}(u) \ge U_t^{\beta, \delta}(v)$.
Allowing any real $\beta$ and $\delta$ is introduced here; the ranges above are the intended
ones.

Source: as defined on the repository page `quasi-hyperbolic-discounted-utility.md` in
`graph/roadmap/Economics/macroeconomic-models/two-period-consumption-and-the-euler-equation/`,
which credits [F. Schilbach, *14.13 Psychology and Economics*][schilbach2020time] (MIT
OpenCourseWare, spring 2020, Lectures 3 and 4, "Time Preferences (Theory)" (slides dated 10 and 12
February 2020): slide 11 (exponential discounted utility), slide 40 (exponential and
quasi-hyperbolic discounting at period $t$, with $0 < \beta \le 1$ and $0 < \delta \le 1$) and
slide 41 (the usual parameter assumptions and the example $\beta = 2/3$, $\delta = 1$))
(not read; unverified). -/
def QuasiHyperbolicWeaklyPrefers {T : ℕ} (β δ : ℝ) (t : Fin (T + 1)) (u v : Fin (T + 1) → ℝ) :
    Prop :=
  quasiHyperbolicUtility β δ v t ≤ quasiHyperbolicUtility β δ u t

end Domains.Economics.IntertemporalChoice
