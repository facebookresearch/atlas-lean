/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.DegreeSIRDistributedDelay
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Local stability of the disease-free state of the degree-based SIR model with delay

`WantedExt.Biology.Epidemiology.DegreeSIRDistributedDelayWanted.diseaseFreeState_stability`
states the page's local stability of the disease-free equilibrium of the degree-based SIR model
with distributed infectivity delay: it is locally asymptotically stable when the basic
reproduction number is below `1` and unstable when it is above `1`. The model, its solutions and
its basic reproduction number are those of `Domains.Biology.Epidemiology.DegreeSIRDistributedDelay`,
which proves the page's statements on the equilibria and on the endemic prevalence, and stability
is that of `MathlibExt.Dynamics.DelayEquilibriumStability`.
-/

public section

namespace WantedExt.Biology.Epidemiology.DegreeSIRDistributedDelayWanted

open Domains.Biology.Epidemiology.DegreeSIRDistributedDelay
open MathlibExt.Dynamics.DelayEquilibriumStability

/-- **Local stability of the disease-free state of the degree-based SIR model with delay.** For
parameters as in the model (a degree distribution $P$ on the degrees $1, \dots, n$, rates
$\beta, \mu, \gamma > 0$ and a kernel $f \ge 0$ integrable on $[0, \infty)$), let
$\langle k \rangle = \sum_k k P(k)$ and $\langle k^2 \rangle = \sum_k k^2 P(k)$,
$\hat f = \int_0^\infty f(\tau) e^{-(\mu+\gamma)\tau}\, d\tau$ and
$\mathcal R_0 = \beta \hat f \langle k^2 \rangle / ((\mu + \gamma) \langle k \rangle)$. The
repository page states that the disease-free equilibrium $E_0$, with $S_k = 1$ and $I_k = 0$, is
locally asymptotically stable if $\mathcal R_0 < 1$ and unstable if $\mathcal R_0 > 1$.

The solutions are the paths $t \mapsto (S(t), I(t))$ on the whole real line that satisfy the model
at every $t \ge 0$, their values at negative times being their history. A history is $\delta$-close
to $E_0$ when $|S_k(s) - 1| < \delta$ and $|I_k(s)| < \delta$ for every degree $k$ and every
$s \le 0$. $E_0$ is Lyapunov stable when for every $\varepsilon > 0$ there is $\delta > 0$ such that
every solution whose history is $\delta$-close to $E_0$ satisfies $|S_k(t) - 1| < \varepsilon$ and
$|I_k(t)| < \varepsilon$ for every degree $k$ and every $t \ge 0$. Local asymptotic stability is
Lyapunov stability together with the convergence to $E_0$ of every solution whose history is close
enough to $E_0$, and instability is the failure of Lyapunov stability. This reading of the page's
stability is introduced here.

Source: as stated on the repository page
[Threshold of the degree-based SIR model with distributed infectivity delay](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/mean-field-and-pair-approximations/degree-based-sir-model-with-distributed-delay/threshold-of-the-degree-based-sir-model-with-distributed-infectivity-delay.md),
which credits [C. Huang, J. Cao, F. Wen and X. Yang, *Stability Analysis of SIR Model with
Distributed Delay on Complex Networks* (model (3), Eq. (6), Theorems 1–2, Remark
5)][huang2016stability] (not read; unverified). -/
public theorem_wanted diseaseFreeState_stability {n : ℕ} (p : Parameters n) :
    (p.reproductionNumber < 1 →
      IsLocallyAsymptoticallyStable p.IsSolution diseaseFreeState) ∧
    (1 < p.reproductionNumber → ¬ IsLyapunovStable p.IsSolution diseaseFreeState)

end WantedExt.Biology.Epidemiology.DegreeSIRDistributedDelayWanted
