/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous
public import MathlibExt.Dynamics.DelayEquilibriumStability

/-!
# Threshold, endemic equilibrium and targeted baits in the paratransgenic bait model

`WantedExt.Biology.Epidemiology.ParatransgenicBaitsWanted.reproductionNumber_threshold` states the
page's theorem on the Ross–Macdonald model with paratransgenic sugar baits: with homogeneous
mixing, the equilibria and the stability of the disease-free state for `R₀ ≤ 1` and for `R₀ > 1`,
and the reduction without baits; with attractiveness classes, the stability threshold and the
positivity of the other equilibria; and, for targeted baits, the monotonicity of the reproduction
number in the effective bait density and the greedy optimal allocation. The model is that of
`Domains.Biology.Epidemiology.ParatransgenicBaits` and
`Domains.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous`, and stability is that of
`MathlibExt.Dynamics.DelayEquilibriumStability` for the solutions whose values stay in the feasible
region.

The equilibrium statements with homogeneous mixing and the reduction without baits are proved in
`Domains.Biology.Epidemiology.ParatransgenicBaits` (`Params.equilibria`,
`Params.reproductionNumber_of_x_eq_zero`); the positivity of the equilibria with attractiveness
classes and the targeted-bait statements are proved in
`Domains.Biology.Epidemiology.ParatransgenicBaitsHeterogeneous` (`Params.equilibria_heterogeneous`,
`Params.targetedBaits`). The stability statements are not proved.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ParatransgenicBaitsWanted

open Domains.Biology.Epidemiology.ParatransgenicBaits
open MathlibExt.Dynamics.DelayEquilibriumStability

-- The solutions are restricted to the feasible region, where the variables are proportions.
-- Outside it the threshold claim at `R₀ = 1` can fail, as for `y' = -y²`, whose equilibrium `0`
-- attracts nonnegative initial values but not negative ones.
/-- **Threshold, endemic equilibrium and targeted baits in the paratransgenic bait model.** For
the parameters of the model (meal rate $a$, infection probabilities $b$ and $c$, mosquitoes per
human $m$, blood-meal fraction $p$ with $q = 1 - p$, bait density $x$, death rate $\delta$,
recovery rate $\mu$ and incubation period $\tau$), with the basic reproduction number $R_0$, the
disease-free proportion $r_{df}$ of removed mosquitoes and the hazard $\Lambda$ during the
incubation period, and for attractiveness classes $i$ with attractiveness values $k_i$ and the
basic reproduction number of the model with these classes, let

$$i_h^\ast = \frac{(R_0 - 1) \delta \mu (p + q x)^2}{(1 - r_{df}) a c p e^{-\Lambda \tau}
(a b m p + \mu (p + q x))}.$$

Stability of the disease-free state is Lyapunov stability for the solutions of the delay system
whose values stay in the feasible region: the proportions $i_h$ of infected humans (with classes,
$i_{h,i}$ in each class $i$) lie in $[0, 1]$, and the proportions $i_m$ of infectious and $r_m$ of
removed mosquitoes satisfy $i_m, r_m \ge 0$ and $i_m + r_m \le 1$. The repository page states the
following.

1. If $R_0 \le 1$, the disease-free state $(0, 0, r_{df})$ is the only equilibrium with
   $i_h \ge 0$, and it is stable. If $R_0 > 1$, the disease-free state is an equilibrium,
   $0 < i_h^\ast < 1$, there is $i_m^\ast$ with $0 < i_m^\ast < 1$ such that
   $(i_h^\ast, i_m^\ast, r_{df}(1 - i_m^\ast))$ is an equilibrium, and the disease-free state is
   unstable. Without baits ($x = 0$), $R_0 = a^2 b c m e^{-\delta \tau}/(\mu \delta)$.
2. With attractiveness classes, the disease-free state is stable exactly when the reproduction
   number of the classes is at most $1$, and every equilibrium other than the disease-free state
   with $i_m \ge 0$ has $i_m > 0$ and $i_{h,i} > 0$ for every class $i$.
3. If $p < 1$, the attractiveness values $k_i$ are distinct, the caps $C_i$ are nonnegative and
   $N x < \sum_i C_i$ for $N > 0$ humans, then the reproduction number with targeted baits is
   strictly decreasing in the effective bait density $y$, exactly one allocation of the $N x$
   baits minimizes it, and that allocation fills the classes greedily in decreasing order of
   $k_i$ up to their caps.

Restricting to the solutions that stay in the feasible region is the reading introduced here.
The restrictions to equilibria with $i_h \ge 0$ in item 1 and with $i_m \ge 0$ in item 2 are also
introduced here, since equilibria with negative components exist, and the page leaves the
hypotheses $p < 1$, $N > 0$ and $C_i \ge 0$ of item 3 implicit. The form
$r_m^\ast = r_{df}(1 - i_m^\ast)$ is the page's correction; the page notes that the source's
Theorem 1 writes $r_{df}(1 - i_h^\ast)$.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.1 (reduced delay system, $r_{df}$, $R_0$, Theorem 1), Section 3.2
(Theorem 2), Section 3.3 (targeted bait optimization, Theorem 3))][kotnis2013evaluating] (not
read; unverified). -/
public theorem_wanted reproductionNumber_threshold {ι : Type*} [Fintype ι] (P : Params)
    (cl : Classes ι) :
    (P.reproductionNumber ≤ 1 →
      (∀ ih im rm, 0 ≤ ih →
        (P.IsEquilibrium ih im rm ↔ ih = 0 ∧ im = 0 ∧ rm = P.removedFraction)) ∧
      IsLyapunovStable (fun u : ℝ → ℝ × ℝ × ℝ =>
        P.IsSolution (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) ∧
          ∀ t, 0 ≤ (u t).1 ∧ (u t).1 ≤ 1 ∧ 0 ≤ (u t).2.1 ∧ 0 ≤ (u t).2.2 ∧
            (u t).2.1 + (u t).2.2 ≤ 1) (0, 0, P.removedFraction)) ∧
    (1 < P.reproductionNumber →
      P.IsEquilibrium 0 0 P.removedFraction ∧
      (let ihStar := (P.reproductionNumber - 1) * P.δ * P.μ * (P.p + (1 - P.p) * P.x) ^ 2 /
          ((1 - P.removedFraction) * P.a * P.c * P.p * Real.exp (-(P.incubationHazard * P.τ)) *
            (P.a * P.b * P.m * P.p + P.μ * (P.p + (1 - P.p) * P.x)));
        0 < ihStar ∧ ihStar < 1 ∧ ∃ imStar, 0 < imStar ∧ imStar < 1 ∧
          P.IsEquilibrium ihStar imStar (P.removedFraction * (1 - imStar))) ∧
      ¬ IsLyapunovStable (fun u : ℝ → ℝ × ℝ × ℝ =>
        P.IsSolution (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) ∧
          ∀ t, 0 ≤ (u t).1 ∧ (u t).1 ≤ 1 ∧ 0 ≤ (u t).2.1 ∧ 0 ≤ (u t).2.2 ∧
            (u t).2.1 + (u t).2.2 ≤ 1) (0, 0, P.removedFraction)) ∧
    (P.x = 0 → P.reproductionNumber =
      P.a ^ 2 * P.b * P.c * P.m * Real.exp (-(P.δ * P.τ)) / (P.μ * P.δ)) ∧
    (IsLyapunovStable (fun u : ℝ → (ι → ℝ) × ℝ × ℝ =>
        P.IsSolutionHet cl (fun t => (u t).1) (fun t => (u t).2.1) (fun t => (u t).2.2) ∧
          ∀ t, (∀ i, 0 ≤ (u t).1 i ∧ (u t).1 i ≤ 1) ∧ 0 ≤ (u t).2.1 ∧ 0 ≤ (u t).2.2 ∧
            (u t).2.1 + (u t).2.2 ≤ 1) (0, 0, P.removedFractionHet cl) ↔
      P.reproductionNumberHet cl ≤ 1) ∧
    (∀ ih im rm, P.IsEquilibriumHet cl ih im rm → 0 ≤ im →
      ¬ (ih = 0 ∧ im = 0 ∧ rm = P.removedFractionHet cl) → 0 < im ∧ ∀ i, 0 < ih i) ∧
    (P.p < 1 → Function.Injective cl.k → ∀ (N : Set.Ioi (0 : ℝ)) (C : ι → ℝ),
      (∀ i, 0 ≤ C i) → (N : ℝ) * P.x < ∑ i, C i →
      StrictAnti (P.targetedReproductionNumber cl) ∧
      (∃! B, IsAllocation C (N * P.x) B ∧ ∀ B', IsAllocation C (N * P.x) B' →
        P.targetedReproductionNumber cl (baitWeight cl N B) ≤
          P.targetedReproductionNumber cl (baitWeight cl N B')) ∧
      ∀ B, IsAllocation C (N * P.x) B → (∀ B', IsAllocation C (N * P.x) B' →
        P.targetedReproductionNumber cl (baitWeight cl N B) ≤
          P.targetedReproductionNumber cl (baitWeight cl N B')) → IsGreedy cl.k C B)

end WantedExt.Biology.Epidemiology.ParatransgenicBaitsWanted
