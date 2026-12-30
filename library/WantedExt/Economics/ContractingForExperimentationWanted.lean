/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ContractingForExperimentation

/-!
# Contracting for experimentation with hidden ability and hidden effort

A wanted statement for the model of `Domains.Economics.ContractingForExperimentation`, after
[M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Theorems 1 and 2,
pp. 1049–1050)][halac2016optimal]. Its first part, the two benchmarks without moral hazard and
without adverse selection, in which some optimal menu implements the first best and leaves both
abilities a payoff of zero, is proved in that module as `firstBest_of_contractibleEffort` and
`firstBest_of_knownAbility`. Its second part, which is not proved here, says that in every optimal
menu the low type works in at most `t̄_L` periods and that, if an optimal menu exists, some optimal
menu has the high type work in `t̄_H` periods. The second clause assumes that an optimal menu
exists, as the proof of their Theorem 2 does (Appendix A.1). They construct optimal menus when
`t̄_H > t̄_L` (Theorem 3) (not read; unverified) and when `δ = 1` (Theorem 5), and do not prove that
an optimal menu exists when `δ < 1` and `t̄_H ≤ t̄_L` (not read; unverified).

## References

* [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2,
  pp. 1044–1046; Section 3.1, p. 1047; Section 3.2 and Theorem 1, pp. 1048–1049; Section 4 and
  Theorem 2, pp. 1049–1050; Theorem 5, p. 1061; the end of Section 6, p. 1064; Appendix A, the proof
  of Theorem 2, pp. 1066–1072)][halac2016optimal]; also Theorem 3 (p. 1051) (not read; unverified).
  -/

@[expose] public section

namespace WantedExt.Economics.ContractingForExperimentationWanted

open Domains.Economics.ContractingForExperimentation

/-- **First-best benchmarks and second-best work counts in contracting for experimentation.** A
principal employs an agent on a project that is good with common prior probability
$\beta_0 \in (0, 1)$. The agent privately knows his ability $\theta \in \{L, H\}$, and the
principal's prior that $\theta = H$ is $\mu_0 \in (0, 1)$. In each period $t = 1, 2, \dots$ the
agent works, at cost $c > 0$, or shirks; a period of work on a good project succeeds with
probability $\lambda_\theta$, where $0 < \lambda_L < \lambda_H < 1$, and no other period succeeds.
Success is public, worth $1$ to the principal and ends the need for effort. Both parties are risk
neutral and discount period $t$ by $\delta^t$, where $\delta \in (0, 1]$. Experimentation is
efficient for both abilities: $\beta_0 \lambda_\theta > c$ for $\theta \in \{L, H\}$.

A contract $C = (T, W_0, b, l)$ has a termination date $T \in \{0, 1, 2, \dots\}$, an up-front
transfer $W_0 \in \mathbb{R}$, and for $t = 1, \dots, T$ a payment $b_t \in \mathbb{R}$ in period
$t$ if the project succeeds in period $t$ and a payment $l_t \in \mathbb{R}$ in period $t$ if it
has not succeeded by period $t$. An agent of ability $\theta$ who accepts $C$ and follows an effort
plan $a \in \{0, 1\}^T$, working in period $t$ (as long as the project has not succeeded) exactly
when $a_t = 1$, has the expected discounted payoff at date zero

$$
U^\theta_0(C, a) = W_0 + (1 - \beta_0) \sum_{t=1}^T \delta^t (l_t - a_t c)
  + \beta_0 \sum_{t=1}^T \delta^t P^\theta_t(a)
  \big[a_t (\lambda_\theta b_t - c) + (1 - a_t \lambda_\theta) l_t\big],
$$

and gives the principal the expected discounted payoff

$$
\Pi^\theta_0(C, a) = -W_0 - (1 - \beta_0) \sum_{t=1}^T \delta^t l_t
  + \beta_0 \sum_{t=1}^T \delta^t P^\theta_t(a)
  \big[a_t \lambda_\theta (1 - b_t) - (1 - a_t \lambda_\theta) l_t\big],
$$

where $P^\theta_t(a) = \prod_{s=1}^{t-1} (1 - a_s \lambda_\theta)$. The belief that the project is
good after work without success in periods $1, \dots, t - 1$ is $\bar\beta^\theta_0 = \beta_0$ for
$t = 0$ and $\bar\beta^\theta_t = \beta_0 (1 - \lambda_\theta)^{t-1} / \bigl(\beta_0 (1 -
\lambda_\theta)^{t-1} + 1 - \beta_0\bigr)$ for $t \ge 1$, and
$\bar t_\theta = \max\{t \ge 0 : \bar\beta^\theta_t \lambda_\theta \ge c\}$ is the first-best
stopping time of $\theta$.

A menu assigns to each ability $\theta$ a contract $C^\theta$ and a recommended effort plan
$a^\theta$ of $C^\theta$, and gives the principal the expected payoff
$\mu_0 \Pi^H_0(C^H, a^H) + (1 - \mu_0) \Pi^L_0(C^L, a^L)$. Consider three programs, each maximizing
this payoff over the menus that satisfy its constraints. With hidden ability and hidden effort, a
menu must satisfy, for all abilities $\theta$ and $\theta'$, the effort incentive constraint
$U^\theta_0(C^\theta, a) \le U^\theta_0(C^\theta, a^\theta)$ for every effort plan $a$ of
$C^\theta$, the participation constraint $U^\theta_0(C^\theta, a^\theta) \ge 0$, and the
self-selection constraint $U^\theta_0(C^{\theta'}, a) \le U^\theta_0(C^\theta, a^\theta)$ for
every effort plan $a$ of $C^{\theta'}$; an optimal menu is a maximizer of this program. Without
moral hazard, effort is observable and contractible: a menu must satisfy the participation
constraints and $U^\theta_0(C^{\theta'}, a^{\theta'}) \le U^\theta_0(C^\theta, a^\theta)$ for all
$\theta$ and $\theta'$. Without adverse selection, the ability is known: a menu must satisfy the
effort incentive and participation constraints. A menu implements the first best if each $C^\theta$
has termination date $\bar t_\theta$ and $a^\theta$ prescribes work in each of its periods, and it
extracts all the surplus if $U^\theta_0(C^\theta, a^\theta) = 0$ for both abilities. Then:

1. without moral hazard, and also without adverse selection, some maximizer of the corresponding
   program implements the first best and also extracts all the surplus;
2. in every optimal menu the low type's recommended plan prescribes work in at most $\bar t_L$
   periods, and, if an optimal menu exists, some optimal menu recommends to the high type a plan
   that prescribes work in exactly $\bar t_H$ periods.

Sources:
- [M. Halac, N. Kartik and Q. Liu, *Optimal Contracts for Experimentation* (Section 2, (2.1) and
  (2.2), pp. 1044–1046; Section 3.1, (3.1), (3.2) and Assumption 1, p. 1047; Section 3.2 and
  Theorem 1, pp. 1048–1049; Section 4, the principal's program, p. 1049; Theorem 2,
  p. 1050)][halac2016optimal], with its proof in Appendix A, pp. 1066–1072. Theorem 2 there is a
  claim about every optimal menu: in it the low type works in at most $\bar t_L$ periods and the
  high type in exactly $\bar t_H$ periods (p. 1050). Its footnote 25 notes that the proof does not
  show the low type's periods of work to form a consecutive run from period $1$ (p. 1050), and the
  proof takes the high type's contract in an optimal menu to last $\bar t_H$ periods, with work in
  each of them (Appendix A.4, p. 1072). The clause on the high type assumes that an optimal menu
  exists, as the proof of Theorem 2 does: that proof starts from an optimal menu (Appendix A.1,
  p. 1066). The source does not prove that an optimal menu exists when $\delta < 1$ and
  $\bar t_H \le \bar t_L$ (not read; unverified); it constructs optimal menus when
  $\bar t_H > \bar t_L$ (Theorem 3, p. 1051) (not read; unverified) and when $\delta = 1$
  (Theorem 5, p. 1061), and it leaves the optimal contracts of the remaining case uncharacterized
  (end of Section 6, p. 1064).
- The ATLAS roadmap page *Contracting for experimentation with hidden ability and hidden effort*,
  whose items 1 and 2 the statement follows, with the clause on the high type under the existence of
  an optimal menu. -/
theorem_wanted firstBest_benchmarks_and_secondBest_workCount (E : Environment)
    (hE : E.IsAdmissible) (hc : E.ExperimentationIsEfficient) :
    ((∃ m, IsOptimalFor E (Menu.IsFeasibleWithContractibleEffort E) m ∧
        m.ImplementsFirstBest E ∧ m.ExtractsAllSurplus E) ∧
      ∃ m, IsOptimalFor E (Menu.IsFeasibleWithKnownAbility E) m ∧
        m.ImplementsFirstBest E ∧ m.ExtractsAllSurplus E) ∧
    (∀ m, IsOptimalMenu E m → (m.plan .low).workCount ≤ firstBestStop E .low) ∧
    ((∃ m, IsOptimalMenu E m) →
      ∃ m, IsOptimalMenu E m ∧ (m.plan .high).workCount = firstBestStop E .high)

end WantedExt.Economics.ContractingForExperimentationWanted
