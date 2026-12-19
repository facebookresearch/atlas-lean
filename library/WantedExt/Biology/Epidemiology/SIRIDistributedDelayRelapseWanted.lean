/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse

/-!
# Threshold stability of the delayed SIRI model

The phase space uses continuous, componentwise nonnegative histories on `[-h,0]`, not just
initial points. Stability measures the whole finite history. The stability region is the
interior of the feasible population simplex, whereas positive invariance includes its upper
face. In particular, the endemic equilibrium need not attract a disease-free history.

Source: A. Elazzouzi, A. Lamrani Alaoui, M. Tilioua and D. F. M. Torres, *Analysis of a SIRI
Epidemic Model with Distributed Delay and Relapse*, Stat. Optim. Inf. Comput. 7 (2019),
545–557, doi:10.19139/soic-2310-5070-831, Theorems 1, 3 and 4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted

open Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
open Set

/-- Let $f$ be an incidence function (`IsIncidence`: the source's hypotheses (H1)–(H3), $C^1$ on the
open quadrant and continuous on the closed nonnegative quadrant), and let the delay kernel
(`Kernel`) have horizon $h$. Every history $\varphi$ on $[-h, 0]$ that is continuous, componentwise
nonnegative, and strictly positive in all three compartments at $0$ (`AdmissibleHistory`) extends,
for every choice of the model's rates (`Rates`), to a solution for all $t \ge 0$ of the SIRI system
with distributed delay and relapse (`IsSolution`; equation (1) of the source) that agrees with
$\varphi$ on $[-h, 0]$.

Source: Elazzouzi et al. (2019), §§2–3 and the proof of Theorem 1. -/
theorem_wanted global_existence (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (φ : ℝ → State) (hcont : ContinuousOn φ (Icc (-K.h) 0)) (hφ : AdmissibleHistory K φ) :
    ∃ x : ℝ → State, EqOn x φ (Icc (-K.h) 0) ∧ IsSolution p K f x

/-- Let $f$ be an incidence function (`IsIncidence`: (H1)–(H3), $C^1$ on the open quadrant and
continuous on the closed nonnegative quadrant). Every solution $(s, i, r)$ of equation (1)
(`IsSolution`) whose history is componentwise nonnegative on $[-h, 0]$, with
$s(0), i(0), r(0) > 0$, satisfies $s(t), i(t), r(t) > 0$ for all $t \ge 0$; if moreover
$s(0) + i(0) + r(0) \le \Lambda/\mu$, then $s(t) + i(t) + r(t) \le \Lambda/\mu$ for all $t \ge 0$.
Here $h$ is the horizon of the delay kernel, $\Lambda$ the recruitment rate and $\mu$ the natural
death rate.

Source: Elazzouzi et al. (2019), Theorem 1. -/
theorem_wanted positive_invariant (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (x : ℝ → State) (hx : IsSolution p K f x) (hφ : AdmissibleHistory K x) :
    ∀ t ≥ 0, 0 < (x t).1 ∧ 0 < (x t).2.1 ∧ 0 < (x t).2.2 ∧
      ((x 0).1 + (x 0).2.1 + (x 0).2.2 ≤ p.Λ / p.μ →
        (x t).1 + (x t).2.1 + (x t).2.2 ≤ p.Λ / p.μ)

/-- Let $\Lambda, \mu, \beta, \gamma > 0$ and $c, \delta \ge 0$ be the recruitment, natural death,
transmission, recovery, disease-death and relapse rates (`Rates`), let $g \ge 0$ be continuous on
$[0, h]$, $h > 0$, with $\int_0^h g = 1$ (`Kernel`), and let $f$ be an incidence function
(`IsIncidence`: (H1)–(H3), $C^1$ on the open quadrant and continuous on the closed nonnegative
quadrant). Consider the solutions $(s, i, r)$ of the SIRI system with distributed delay and relapse
(`IsSolution`) whose history is nonnegative on $[-h, 0]$ and which satisfy $s(0), i(0), r(0) > 0$
and $s(0) + i(0) + r(0) < \Lambda/\mu$ (`InteriorSolution`). Let
$R_0 = \beta\, \partial_i^+ f(\Lambda/\mu, 0) / \bigl(\mu + c + \gamma - \delta\gamma/(\mu +
\delta)\bigr)$, where $\partial_i^+ f(\Lambda/\mu, 0)$ is the right derivative of
$i \mapsto f(\Lambda/\mu, i)$ at $0$ (`reproductionNumber`). Then the disease-free equilibrium
$E_0 = (\Lambda/\mu, 0, 0)$ is globally asymptotically stable for these solutions
(`GloballyAsymptoticallyStable`: for every $\varepsilon > 0$ there is $\eta > 0$ such that every
such solution within $\eta$ of $E_0$ on $[-h, 0]$ stays within $\varepsilon$ of $E_0$ for all
$t \ge 0$, in the max distance on $\mathbb{R}^3$, and every such solution tends to $E_0$ as
$t \to \infty$) if and only if $R_0 \le 1$.

Source: Elazzouzi et al. (2019), §4.2, Theorem 3. -/
theorem_wanted diseaseFree_stable_iff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ)
    (hf : IsIncidence f) :
    GloballyAsymptoticallyStable p K f (diseaseFree p) ↔ reproductionNumber p f ≤ 1

/-- For any rates (`Rates`) and delay kernel (`Kernel`), let $f$ be an incidence function
(`IsIncidence`: the source's hypotheses (H1)–(H3), $C^1$ on the open quadrant and continuous on
the closed nonnegative quadrant). If the basic reproduction number $R_0$
(`reproductionNumber`) satisfies $R_0 > 1$, every equilibrium $e$ with all three compartments
strictly positive (`IsEndemic`) is globally asymptotically stable relative to the feasible
interior (`GloballyAsymptoticallyStable`). `existsUnique_endemic` states that there is exactly one
such equilibrium.

Source: Elazzouzi et al. (2019), §4.3, Theorem 4. -/
theorem_wanted endemic_stable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) (e : State) (he : IsEndemic p f e) :
    GloballyAsymptoticallyStable p K f e

end WantedExt.Biology.Epidemiology.SIRIDistributedDelayRelapseWanted
