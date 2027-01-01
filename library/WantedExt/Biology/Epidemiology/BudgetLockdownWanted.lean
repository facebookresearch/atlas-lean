/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
public import MathlibExt.Analysis.Control.ScalarModelReferenceAdaptiveTracking

/-!
# Optimal SIR intervention with an integral budget

The intervention measures the fraction of contacts prevented. The control in
`FixedDurationLockdownFinalSize.IsFinalSusceptible` measures the fraction retained.
-/

@[expose] public section

open MeasureTheory Set
open Domains.Biology.Epidemiology.FixedDurationLockdownFinalSize
open WantedExt.Analysis.ScalarModelReferenceAdaptiveTrackingWanted

namespace WantedExt.Biology.Epidemiology.BudgetLockdownWanted

/-- **Total incidence and optimal lockdown under an integral budget.** Let $\beta,\gamma>0$ with
$\beta/\gamma>1$, and let $S_0,I_0>0$ with $S_0+I_0\le 1$. An intervention $u$ takes values in
$[0,1]$ on nonnegative times. It is piecewise continuous (finitely many discontinuities on each
compact interval, finite one-sided limits) and integrable over the whole half-line.

The roadmap attributes the following claims to Britton and Leskelä. For each such $u$ there is
a unique value $s_u$ that a susceptible trajectory tends to at infinity. Here $S,I$ are continuous
and solve $S'=-\beta(1-u)SI$, $I'=\beta(1-u)SI-\gamma I$ from $(S_0,I_0)$ in integral form:
the infection rate is integrable on each $[0,t]$, and integrating each right-hand side gives
the change from the initial value. With $s_0$ the limit without intervention, the bounds are

$$
1-\frac{\gamma}{\beta S_0} \le \frac{S_0-s_u}{S_0} \le 1-\frac{s_0}{S_0}.
$$

For any $B>0$ and $0<m\le 1$, impose $\int_0^\infty u(t)\,dt\le B$ and $u\le m$ almost
everywhere. There is exactly one start $a\ge 0$ for which applying $m$ on $(a,a+B/m]$ and zero
elsewhere is admissible and minimizes $S_0-s_u$ among all interventions under these constraints.

Source: ATLAS roadmap, *Optimal lockdown minimizing total SIR incidence under an $L^1$ budget*
(`optimal-lockdown-minimizing-total-incidence-under-an-l1-budget.md`, model and both theorem
paragraphs), citing [T. Britton and L. Leskelä, *Optimal intervention strategies for minimizing
total incidence during an epidemic* (arXiv:2202.07780, Theorems 1 and 2)][britton2022intervention]
(not read; unverified) and [T. Britton and L. Leskelä, *Optimal Intervention Strategies for
Minimizing Total Incidence During an Epidemic* (SIAM Journal on Applied Mathematics 83, 2023,
pp. 354–373)][britton2023intervention] (not read; unverified). -/
theorem_wanted optimal_lockdown_and_incidence_bounds (β γ S₀ I₀ : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hR : 1 < β / γ)
    (hS : 0 < S₀) (hI : 0 < I₀) (hpop : S₀ + I₀ ≤ 1) :
    let finiteCost := fun u : ℝ → ℝ => PiecewiseContinuousOnNonneg u ∧
      (∀ t, 0 ≤ t → u t ∈ Icc 0 1) ∧ IntegrableOn u (Ici 0)
    let final := fun u : ℝ → ℝ => IsFinalSusceptible β γ S₀ I₀ (fun t => 1 - u t)
    (∀ u, finiteCost u → ∃! s, final u s) ∧
    (∀ u s sFree, finiteCost u → final u s → final (fun _ => 0) sFree →
      1 - γ / (β * S₀) ≤ (S₀ - s) / S₀ ∧ (S₀ - s) / S₀ ≤ 1 - sFree / S₀) ∧
    ∀ B m : ℝ, 0 < B → 0 < m → m ≤ 1 →
      let admissible := fun u : ℝ → ℝ => finiteCost u ∧
        (∫ t in Ici (0 : ℝ), u t) ≤ B ∧ ∀ᵐ t ∂volume.restrict (Ici 0), u t ≤ m
      let block := fun a t : ℝ => if t ∈ Ioc a (a + B / m) then m else 0
      ∃! a : ℝ, 0 ≤ a ∧ admissible (block a) ∧
        ∃ s, final (block a) s ∧ ∀ u r, admissible u → final u r → S₀ - s ≤ S₀ - r

end WantedExt.Biology.Epidemiology.BudgetLockdownWanted
