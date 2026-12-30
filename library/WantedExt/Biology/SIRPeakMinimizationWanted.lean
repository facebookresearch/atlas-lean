/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.SIRPeakMinimizationWanted

open MeasureTheory Set

/-- **Null–singular–null feedback.** $\psi_{\bar I}(S, I)$ equals $1 - S_h/S$ when $I = \bar I$ and
$S > S_h$, and $0$ otherwise. -/
noncomputable def nsnFeedback (Sh Ibar S I : ℝ) : ℝ :=
  if (I = Ibar ∧ Sh < S) then 1 - Sh / S else 0

/-- **Controlled SIR trajectories.** $(S, I)$ follows the controlled SIR dynamics under the control
$u$ from $(S_0, I_0)$ when $S(0) = S_0$ and $I(0) = I_0$, both $S$ and $I$ are continuous on $[0,
\infty)$, and for every $t \ge 0$ the incidence rate $s \mapsto \beta S(s) I(s) (1 - u(s))$ and the
infected rate $s \mapsto \beta S(s) I(s) (1 - u(s)) - \gamma I(s)$ are integrable on $[0, t]$, with
$S(t) = S_0 - \int_0^t \beta S I (1 - u)$ and $I(t) = I_0 + \int_0^t (\beta S I (1 - u) - \gamma
I)$. -/
def IsControlledSIR (β γ S0 I0 : ℝ) (u S I : ℝ → ℝ) : Prop :=
  S 0 = S0 ∧ I 0 = I0 ∧
  ContinuousOn S (Ici 0) ∧ ContinuousOn I (Ici 0) ∧
  ∀ t ∈ Ici (0 : ℝ),
    IntervalIntegrable (fun s => β * S s * I s * (1 - u s)) volume 0 t ∧
    IntervalIntegrable (fun s => β * S s * I s * (1 - u s) - γ * I s) volume 0 t ∧
    S t = S0 - ∫ s in (0 : ℝ)..t, (β * S s * I s * (1 - u s)) ∧
    I t = I0 + ∫ s in (0 : ℝ)..t, (β * S s * I s * (1 - u s) - γ * I s)

/-- **Admissible controls.** $u$ is admissible for the budget $Q$ when $u(t) \in [0, 1]$ for almost
every $t > 0$, $u$ is integrable on $(0, \infty)$, and $\int_0^\infty u(t)\,dt \le Q$. -/
def IsAdmissible (Q : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), u t ∈ Icc (0 : ℝ) 1) ∧
  IntegrableOn u (Ioi (0 : ℝ)) ∧
  (∫ t in Ioi (0 : ℝ), u t) ≤ Q

/-- **Peak-minimizing intervention in the SIR model under an L1 budget.** In the SIR model with
transmission rate $\beta > 0$, removal rate $\gamma > 0$, reproduction number $\mathcal R_0 =
\beta/\gamma > 1$, herd-immunity threshold $S_h = \gamma/\beta$ and initial state $S_0 > 0$, $I_0 >
0$ with $S_0 + I_0 \le 1$ and $S_0 > S_h$, let $I_h = I_0 + S_0 - S_h - S_h\log(S_0/S_h)$ be the
uncontrolled peak. For every target $\bar I \in [I_0, I_h]$, the null–singular–null feedback
$\psi_{\bar I}$ drives a trajectory whose peak is exactly $\bar I$; its control never exceeds
$u_{\max}(\bar I) = 1 - S_h/\bar S < 1$, where $\bar S \in [S_h, S_0]$ solves $\bar S - S_h\log\bar
S = S_0 + I_0 - S_h\log S_0 - \bar I$; it holds $I \equiv \bar I$ on a singular arc that ends when
$S = S_h$, with no intervention before the arc and none after, and switches the control off
continuously there; and its total cost is exactly $(I_h - \bar I)/(\beta S_h \bar I)$. Moreover this
feedback is optimal: the least achievable peak under the budget $Q \ge 0$ is $I_h/(Q\beta S_h + 1)$
when $Q < (I_h - I_0)/(\beta S_h I_0)$ (attained by the null–singular–null feedback with the budget
exactly exhausted) and $I_0$ otherwise (attained at cost $(I_h - I_0)/(\beta S_h I_0)$).

The budget bound $Q \ge 0$ is the source's feasibility condition, made explicit.

Source: Emilio Molina and Alain Rapaport, "An optimal feedback control that minimizes the epidemic peak in the SIR model under a budget constraint", Automatica 146 (2022), 110596, https://doi.org/10.1016/j.automatica.2022.110596 (Section 2, Lemma 1, Proposition 1, Corollary 1 and Proposition 2 of arXiv:2203.05800, https://doi.org/10.48550/arXiv.2203.05800). -/
theorem_wanted sir_nsn_optimal_peak
    (β γ S0 I0 Q Sh Ih Iopt : ℝ)
    (hβ : 0 < β) (hγ : 0 < γ) (hR0 : 1 < β / γ)
    (hS0 : 0 < S0) (hI0 : 0 < I0) (hpop : S0 + I0 ≤ 1) (hSh : Sh < S0)
    (hQ : 0 ≤ Q)
    (hSh_def : Sh = γ / β)
    (hIh_def : Ih = I0 + S0 - Sh - Sh * Real.log (S0 / Sh))
    (hIopt : Iopt = if Q < (Ih - I0) / (β * Sh * I0) then Ih / (Q * β * Sh + 1) else I0) :
    (∀ Ibar ∈ Icc I0 Ih, ∃ u S I : ℝ → ℝ,
      IsControlledSIR β γ S0 I0 u S I ∧
      (∀ t ∈ Ici (0 : ℝ), u t = nsnFeedback Sh Ibar (S t) (I t)) ∧
      (∀ t ∈ Ici (0 : ℝ), I t ≤ Ibar) ∧
      (∃ t ∈ Ici (0 : ℝ), I t = Ibar) ∧
      (∃ Sbar ∈ Icc Sh S0,
        Sbar - Sh * Real.log Sbar = S0 + I0 - Sh * Real.log S0 - Ibar ∧
        (∀ t ∈ Ici (0 : ℝ), u t ≤ 1 - Sh / Sbar) ∧ 1 - Sh / Sbar < 1) ∧
      (∃ T ∈ Ici (0 : ℝ), ∃ t_entry ∈ Icc (0 : ℝ) T,
        S T = Sh ∧
        (∀ t ∈ Ico (0 : ℝ) t_entry, u t = 0) ∧
        (∀ t ∈ Icc t_entry T, I t = Ibar) ∧
        (∀ t ∈ Ici T, u t = 0) ∧ ContinuousAt u T) ∧
      IntegrableOn u (Ioi (0 : ℝ)) ∧
      (∫ t in Ioi (0 : ℝ), u t) = (Ih - Ibar) / (β * Sh * Ibar)) ∧
    (∃ u S I : ℝ → ℝ,
      IsControlledSIR β γ S0 I0 u S I ∧
      IsAdmissible Q u ∧
      (∀ t ∈ Ici (0 : ℝ), u t = nsnFeedback Sh Iopt (S t) (I t)) ∧
      (∀ t ∈ Ici (0 : ℝ), I t ≤ Iopt) ∧
      (Q < (Ih - I0) / (β * Sh * I0) →
        (∫ t in Ioi (0 : ℝ), u t) = Q) ∧
      ((Ih - I0) / (β * Sh * I0) ≤ Q →
        (∫ t in Ioi (0 : ℝ), u t) = (Ih - I0) / (β * Sh * I0))) ∧
    ∀ u S I : ℝ → ℝ, IsControlledSIR β γ S0 I0 u S I → IsAdmissible Q u →
      ∃ t ∈ Ici (0 : ℝ), Iopt ≤ I t

end WantedExt.Biology.SIRPeakMinimizationWanted
