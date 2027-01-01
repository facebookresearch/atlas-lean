/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.ConsumerResourceInvasion
public import Domains.Biology.Epidemiology.AMRMutationTransfer

/-!
# Local stability of the equilibria of the AMR mutation–transfer model

When each of the bacteria-free, resistant-only and coexistence states of the dimensionless model
of susceptible and resistant bacteria with mutation and horizontal gene transfer
(`Domains.Biology.Epidemiology.AMRMutationTransfer`) is locally asymptotically stable in the
triangle `Ω`, in terms of the thresholds `R_s`, `R_r` and `h_s`.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AMRLocalStabilityWanted

open Domains.Biology.Ecology.ConsumerResourceInvasion (IsLocallyAsymptoticallyStableOn)
open Domains.Biology.Epidemiology.AMRMutationTransfer

/-- **Local stability of the AMR model equilibria.** For the AMR mutation–transfer model with
$\gamma > 0$, $\alpha \ge 0$, $q \ge 0$ and $h_1 \le 1$, local asymptotic stability of a state
$e$ in the triangle $\Omega = \{x, y \ge 0,\ x + y \le 1\}$ is
`IsLocallyAsymptoticallyStableOn (vectorField p) triangle e`: $e$ lies in $\Omega$ and is an
equilibrium, it is Lyapunov stable for the integral curves on $[0, T]$ that start in $\Omega$,
and there is $\eta > 0$ such that from every state of $\Omega$ within $\eta$ of $e$ some integral
curve on $[0, \infty)$ starts and every such curve tends to $e$. Then:

* if $R_s \ne 1$ and $R_r \ne 1$, the bacteria-free state $P_0 = (0, 0)$ is locally
  asymptotically stable in $\Omega$ if and only if $R_s < 1$ and $R_r < 1$;
* if $h_2 \le 1$, $R_r > 1$ and $R_r > (R_s + h_s) / (1 + h_s)$, the resistant-only state
  $P_1 = (0, (R_r - 1) / R_r)$ is locally asymptotically stable in $\Omega$;
* if $\beta_r \le \beta_s$, $R_s > 1$, $0 < h_1 < 1$, $0 < h_2 < 1$ and
  $R_r < (R_s + h_s) / (1 + h_s)$, the point $P^* = (x^*, y^*)$ with
  $y^* = (a_1 + \sqrt{a_1^2 + 4 a_2 a_0}) / (2 a_2)$ and
  $x^* = (R_s - 1) / R_s - (R_s + h_s) y^* / R_s$ is locally asymptotically stable in $\Omega$.
  Under these hypotheses this point is the coexistence state, with $x^*, y^* > 0$, when $q > 0$,
  and the boundary point $((R_s - 1) / R_s, 0)$ when $q = 0$ and $a_1 \le 0$; the statement
  asserts neither.

The signs $\gamma > 0$, $\alpha \ge 0$ and $q \ge 0$ are those of the model's rates; the
repository page states $h_1, h_2 \in [0, 1]$ and $\beta_s \ge \beta_r$, and leaves out the
boundary cases $R_s = 1$ and $R_r = 1$ in the first part.

Source: Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya and Bouchra
Nasri, *Assessing the impact of mutations and horizontal gene transfer on the AMR control: a
mathematical model*, arXiv:2302.02280 (2023), Section 3 and Theorem 3 in Section 3.2,
https://doi.org/10.48550/arXiv.2302.02280; published in Computational and Applied Mathematics
44(2) (2025), article 82, https://doi.org/10.1007/s40314-024-03043-4. -/
public theorem_wanted amr_equilibria_local_stability (p : Params) (hγ : 0 < p.γ)
    (hα : 0 ≤ p.α) (hq : 0 ≤ p.q) (hh₁ : p.h₁ ≤ 1) :
    (p.Rs ≠ 1 → p.Rr ≠ 1 →
        (IsLocallyAsymptoticallyStableOn (vectorField p) triangle bacteriaFree ↔
          p.Rs < 1 ∧ p.Rr < 1)) ∧
      (p.h₂ ≤ 1 → 1 < p.Rr → (p.Rs + p.hs) / (1 + p.hs) < p.Rr →
        IsLocallyAsymptoticallyStableOn (vectorField p) triangle p.resistantOnly) ∧
      (p.βr ≤ p.βs → 1 < p.Rs → 0 < p.h₁ → p.h₁ < 1 → 0 < p.h₂ → p.h₂ < 1 →
        p.Rr < (p.Rs + p.hs) / (1 + p.hs) →
        IsLocallyAsymptoticallyStableOn (vectorField p) triangle p.coexistence)

end WantedExt.Biology.Epidemiology.AMRLocalStabilityWanted
