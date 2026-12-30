/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ParatransgenicBaits
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Paratransgenic sugar baits with heterogeneous attractiveness and targeted baits

The parameters and the model with homogeneous mixing are those of
`Domains.Biology.Epidemiology.ParatransgenicBaits`.

* `Domains.Biology.Epidemiology.ParatransgenicBaits.Classes`, with
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Classes.meanAttractiveness` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Classes.secondMoment`: classes of humans with
  attractiveness $k_i$ and the first and second moments $\bar k$ and $\hat k$.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.removedFractionHet`,
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.incubationHazardHet` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.reproductionNumberHet`: the page's
  $r_{df}$, $\zeta$ and $R_0$ with heterogeneous attractiveness.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.IsSolutionHet` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.IsEquilibriumHet`: the delay system
  with attractiveness classes and its equilibria.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.equilibria_heterogeneous`: the
  disease-free state is an equilibrium, and every other equilibrium with $i_m \ge 0$ has
  $i_m > 0$ and every $i_{h,i} > 0$.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.targetedReproductionNumber`,
  `Domains.Biology.Epidemiology.ParatransgenicBaits.baitWeight`,
  `Domains.Biology.Epidemiology.ParatransgenicBaits.IsAllocation` and
  `Domains.Biology.Epidemiology.ParatransgenicBaits.IsGreedy`: targeted baits.
* `Domains.Biology.Epidemiology.ParatransgenicBaits.Params.targetedBaits`: for $p < 1$, distinct
  attractiveness values $k_i$, caps $C_i \ge 0$ and $N x < \sum_i C_i$, the reproduction number
  with targeted baits is strictly decreasing in $y$, and the unique allocation minimizing it is the
  greedy one.

The equations of the delay systems are introduced here; the page describes the models in words.
-/

public section

namespace Domains.Biology.Epidemiology.ParatransgenicBaits

open Real Set Finset

variable {ι : Type*} [Fintype ι]

/-- **Attractiveness classes of the paratransgenic bait model.** For a finite index type $\iota$,
the humans are divided into classes $i \in \iota$: class $i$ holds the fraction $n_i > 0$ of the
humans, with $\sum_i n_i = 1$, and its members have attractiveness $k_i > 0$ to mosquitoes. The
class fractions $n_i$ and the ranges $n_i, k_i > 0$ are introduced here; the page gives the
attractiveness values and their first and second moments.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
structure Classes (ι : Type*) [Fintype ι] where
  /-- The fraction $n_i$ of humans in class $i$. -/
  n : ι → ℝ
  /-- The attractiveness $k_i$ of the humans in class $i$. -/
  k : ι → ℝ
  n_pos : ∀ i, 0 < n i
  sum_n : ∑ i, n i = 1
  k_pos : ∀ i, 0 < k i

namespace Classes

variable (cl : Classes ι)

/-- **Mean attractiveness in the paratransgenic bait model.** For attractiveness classes with
fractions $n_i$ and attractiveness $k_i$, the first moment is $\bar k = \sum_i n_i k_i$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def meanAttractiveness : ℝ := ∑ i, cl.n i * cl.k i

/-- **Second moment of attractiveness in the paratransgenic bait model.** For attractiveness
classes with fractions $n_i$ and attractiveness $k_i$, the second moment is
$\hat k = \sum_i n_i k_i^2$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def secondMoment : ℝ := ∑ i, cl.n i * cl.k i ^ 2

private theorem nonempty (cl : Classes ι) : Nonempty ι := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := cl.sum_n
  rw [Finset.univ_eq_empty, Finset.sum_empty] at this
  exact zero_ne_one this

private theorem meanAttractiveness_pos : 0 < cl.meanAttractiveness := by
  have := cl.nonempty
  rw [meanAttractiveness]
  exact Finset.sum_pos (fun i _ => mul_pos (cl.n_pos i) (cl.k_pos i)) Finset.univ_nonempty

private theorem secondMoment_pos : 0 < cl.secondMoment := by
  have := cl.nonempty
  rw [secondMoment]
  exact Finset.sum_pos (fun i _ => mul_pos (cl.n_pos i) (pow_pos (cl.k_pos i) 2))
    Finset.univ_nonempty

end Classes

namespace Params

variable (P : Params) (cl : Classes ι)

/-- **Disease-free proportion of removed mosquitoes, paratransgenic bait model with classes.**
For the parameters of the model (meal rate $a$, removal probability $\gamma$, blood-meal fraction
$p$ with $q = 1 - p$, bait density $x$, death rate $\delta$ and reversion rate $\theta$) and
attractiveness classes with mean attractiveness $\bar k$,

$$r_{df} = \frac{a \gamma q x}{(p \bar k + q x)(\delta + \theta) + a \gamma q x}.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def removedFractionHet : ℝ :=
  P.a * P.γ * (1 - P.p) * P.x /
    ((P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x)

/-- **Incubation-period hazard of the paratransgenic bait model with classes.** For the parameters
of the model (meal rate $a$, removal probability $\gamma$, blood-meal fraction $p$ with $q = 1 - p$,
bait density $x$ and death rate $\delta$) and attractiveness classes with mean attractiveness
$\bar k$,

$$\zeta = \delta + \frac{a \gamma q x}{p \bar k + q x}.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def incubationHazardHet : ℝ :=
  P.δ + P.a * P.γ * (1 - P.p) * P.x / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x)

/-- **Basic reproduction number of the paratransgenic bait model with classes.** For the
parameters of the model
(meal rate $a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal fraction
$p$ with $q = 1 - p$, bait density $x$, death rate $\delta$, recovery rate $\mu$ and incubation
period $\tau$) and attractiveness classes with moments $\bar k$ and $\hat k$, with the
disease-free proportion $r_{df}$ of removed mosquitoes and the hazard $\zeta$ during the
incubation period of the classes,

$$R_0 = \frac{a^2 b c m p^2 \hat k (1 - r_{df}) e^{-\zeta \tau}}{\delta \mu (\bar k p + q x)^2}.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def reproductionNumberHet : ℝ :=
  P.a ^ 2 * P.b * P.c * P.m * P.p ^ 2 * cl.secondMoment * (1 - P.removedFractionHet cl) *
      exp (-(P.incubationHazardHet cl * P.τ)) /
    (P.δ * P.μ * (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) ^ 2)

/-- **Delay system of the paratransgenic bait model with classes.** For the parameters of the
model (meal rate
$a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal fraction $p$ with
$q = 1 - p$, bait density $x$, removal probability $\gamma$, reversion rate $\theta$, death rate
$\delta$, recovery rate $\mu$ and incubation period $\tau$) and attractiveness classes with
fractions $n_i$, attractiveness $k_i$, mean attractiveness $\bar k$ and hazard $\zeta$ during the
incubation period, real functions $i_{h,i}$ ($i \in \iota$, the proportion of infected humans in
class $i$), $i_m$ and $r_m$ of time solve the delay system when they are continuous on the whole
line and, at every $t \ge 0$, have the right derivatives

$$i_{h,i}' = \frac{a b m p k_i}{p \bar k + q x} i_m (1 - i_{h,i}) - \mu i_{h,i}, \qquad
r_m' = \frac{a q x}{p \bar k + q x} \gamma (1 - i_m - r_m) - (\delta + \theta) r_m,$$

$$i_m' = \frac{a c p}{p \bar k + q x} e^{-\zeta \tau}
\Big(\sum_j n_j k_j i_{h,j}(t - \tau)\Big) (1 - i_m(t - \tau) - r_m(t - \tau)) - \delta i_m,$$

with the values for $t \le 0$ as their history. The class model is introduced here: a mosquito
chooses a human of class $i$ with weight $p k_i$ and a bait with weight $q x$ per human, as in the
model with homogeneous mixing, and the page's $r_{df}$, $\zeta$ and $R_0$ are reproduced.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
structure IsSolutionHet (ih : ℝ → ι → ℝ) (im rm : ℝ → ℝ) : Prop where
  continuous_ih : ∀ i, Continuous fun t => ih t i
  continuous_im : Continuous im
  continuous_rm : Continuous rm
  hasDerivWithinAt_ih : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s => ih s i)
    (P.a * P.b * P.m * P.p * cl.k i / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * im t *
      (1 - ih t i) - P.μ * ih t i) (Ici t) t
  hasDerivWithinAt_im : ∀ t, 0 ≤ t → HasDerivWithinAt im
    (P.a * P.c * P.p / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) *
      exp (-(P.incubationHazardHet cl * P.τ)) * (∑ j, cl.n j * cl.k j * ih (t - P.τ) j) *
      (1 - im (t - P.τ) - rm (t - P.τ)) - P.δ * im t) (Ici t) t
  hasDerivWithinAt_rm : ∀ t, 0 ≤ t → HasDerivWithinAt rm
    (P.a * (1 - P.p) * P.x / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * P.γ *
      (1 - im t - rm t) - (P.δ + P.θ) * rm t) (Ici t) t

/-- **Equilibria of the paratransgenic bait model with classes.** For the parameters of the
model (meal rate $a$, infection probabilities $b$ and $c$, mosquitoes per human $m$, blood-meal
fraction $p$ with $q = 1 - p$, bait density $x$, removal probability $\gamma$, reversion rate
$\theta$, death rate $\delta$, recovery rate $\mu$ and incubation period $\tau$) and attractiveness
classes with fractions $n_i$, attractiveness $k_i$, mean attractiveness $\bar k$ and hazard
$\zeta$ during the incubation period, the state $((i_{h,i})_i, i_m, r_m)$ is an equilibrium when
the right-hand sides of the delay system vanish at the constant state: for every class $i$,

$$\frac{a b m p k_i}{p \bar k + q x} i_m (1 - i_{h,i}) = \mu i_{h,i},$$

and

$$\frac{a c p}{p \bar k + q x} e^{-\zeta \tau} \Big(\sum_j n_j k_j i_{h,j}\Big)
(1 - i_m - r_m) = \delta i_m, \qquad
\frac{a q x}{p \bar k + q x} \gamma (1 - i_m - r_m) = (\delta + \theta) r_m.$$

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2)][kotnis2013evaluating] (not read; unverified). -/
@[expose] def IsEquilibriumHet (ih : ι → ℝ) (im rm : ℝ) : Prop :=
  (∀ i, P.a * P.b * P.m * P.p * cl.k i / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * im *
      (1 - ih i) - P.μ * ih i = 0) ∧
    P.a * P.c * P.p / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) *
      exp (-(P.incubationHazardHet cl * P.τ)) * (∑ j, cl.n j * cl.k j * ih j) * (1 - im - rm) -
      P.δ * im = 0 ∧
    P.a * (1 - P.p) * P.x / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * P.γ *
      (1 - im - rm) - (P.δ + P.θ) * rm = 0

private theorem mealHet_pos : 0 < P.p * cl.meanAttractiveness + (1 - P.p) * P.x := by
  have := P.p_pos; have := P.p_le_one; have := P.x_nonneg; have := cl.meanAttractiveness_pos
  nlinarith

-- The third equation determines $r_m$ from $i_m$.
private theorem removed_eq_iff (im rm : ℝ) :
    P.a * (1 - P.p) * P.x / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * P.γ *
      (1 - im - rm) - (P.δ + P.θ) * rm = 0 ↔ rm = P.removedFractionHet cl * (1 - im) := by
  have hw := P.mealHet_pos cl
  have hb : 0 ≤ P.a * P.γ * (1 - P.p) * P.x := by
    have := P.a_pos; have := P.γ_nonneg; have := P.p_le_one; have := P.x_nonneg
    have h1 : 0 ≤ 1 - P.p := by linarith
    positivity
  have hD : 0 < (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * (P.δ + P.θ) +
      P.a * P.γ * (1 - P.p) * P.x := by
    have := P.δ_pos; have := P.θ_nonneg; nlinarith
  have hrD : P.removedFractionHet cl * ((P.p * cl.meanAttractiveness + (1 - P.p) * P.x) *
      (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * P.x) = P.a * P.γ * (1 - P.p) * P.x := by
    rw [removedFractionHet, div_mul_cancel₀ _ hD.ne']
  have key : P.a * (1 - P.p) * P.x / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * P.γ *
      (1 - im - rm) - (P.δ + P.θ) * rm =
      ((P.p * cl.meanAttractiveness + (1 - P.p) * P.x) * (P.δ + P.θ) +
        P.a * P.γ * (1 - P.p) * P.x) / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) *
        (P.removedFractionHet cl * (1 - im) - rm) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_sub' hw.ne',
      div_eq_div_iff hw.ne' hw.ne']
    linear_combination (-(1 - im) * (P.p * cl.meanAttractiveness + (1 - P.p) * P.x)) * hrD
  rw [key, mul_eq_zero, or_iff_right (div_pos hD hw).ne', sub_eq_zero, eq_comm]

/-- **Positivity of the equilibria of the bait model with attractiveness classes.** For the
parameters of the model and attractiveness classes, with the disease-free proportion $r_{df}$ of
removed mosquitoes of the model with classes, the disease-free state ($i_{h,i} = 0$ for every
class $i$, $i_m = 0$ and $r_m = r_{df}$) is an equilibrium, and every other equilibrium with
$i_m \ge 0$ has $i_m > 0$ and $i_{h,i} > 0$ for every class $i$.

The page states the positivity for every other equilibrium, without the restriction $i_m \ge 0$,
and also that the disease-free state is stable exactly when the reproduction number of the model
with classes is at most $1$, which this statement does not include.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.2, Theorem 2)][kotnis2013evaluating] (not read; unverified). -/
theorem equilibria_heterogeneous :
    P.IsEquilibriumHet cl 0 0 (P.removedFractionHet cl) ∧
    ∀ ih im rm, P.IsEquilibriumHet cl ih im rm → 0 ≤ im →
      ¬ (ih = 0 ∧ im = 0 ∧ rm = P.removedFractionHet cl) → 0 < im ∧ ∀ i, 0 < ih i := by
  have hw := P.mealHet_pos cl
  have hμ := P.μ_pos
  refine ⟨?_, ?_⟩
  · rw [IsEquilibriumHet]
    refine ⟨fun i => by simp, by simp, ?_⟩
    rw [removed_eq_iff]; ring
  · intro ih im rm h him hne
    rw [IsEquilibriumHet, removed_eq_iff] at h
    obtain ⟨h1, -, h3⟩ := h
    have hB : ∀ i, 0 < P.a * P.b * P.m * P.p * cl.k i /
        (P.p * cl.meanAttractiveness + (1 - P.p) * P.x) := fun i => by
      have := P.a_pos; have := P.b_pos; have := P.m_pos; have := P.p_pos; have := cl.k_pos i
      positivity
    have hpos : 0 < im := by
      rcases eq_or_lt_of_le him with h0 | h0
      · exfalso
        apply hne
        subst h0
        refine ⟨funext fun i => ?_, rfl, by rw [h3]; ring⟩
        have := h1 i
        simp only [mul_zero, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at this
        rcases this with h | h
        · exact absurd h hμ.ne'
        · exact h
      · exact h0
    refine ⟨hpos, fun i => ?_⟩
    have e := h1 i
    have hBi := hB i
    set B := P.a * P.b * P.m * P.p * cl.k i / (P.p * cl.meanAttractiveness + (1 - P.p) * P.x)
    have hden : 0 < P.μ + B * im := by positivity
    have : ih i = B * im / (P.μ + B * im) := by
      field_simp; linarith
    rw [this]; positivity

/-! ### Targeted baits -/

/-- **Reproduction number of the paratransgenic bait model with targeted baits.** For the
parameters of the model and
attractiveness classes, let baits placed near class $i$ inherit its attractiveness $k_i$, so
that a bait near class $i$ is chosen with weight $q k_i$, and let $y \ge 0$ be the effective
bait density $\sum_i k_i B_i / N$ for $B_i$ baits near class $i$ and $N$ humans. The reproduction
number with targeted baits is the reproduction number with attractiveness classes with $y$ in
place of $x$. Inheriting attractiveness is the page's assumption; that a bait near class $i$ has
weight $q k_i$ is the reading introduced here.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.3)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def targetedReproductionNumber (y : Ici (0 : ℝ)) : ℝ :=
  reproductionNumberHet { P with x := y, x_nonneg := y.2 } cl

end Params

/-- **Effective density of targeted baits.** For attractiveness classes with attractiveness $k_i$,
$N > 0$ humans and $B_i \ge 0$ baits near class $i$, the effective bait density is
$y = \sum_i k_i B_i / N$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.3)][kotnis2013evaluating] (not read; unverified). -/
@[expose] noncomputable def baitWeight (cl : Classes ι) (N : Ioi (0 : ℝ)) (B : ι → Ici (0 : ℝ)) :
    Ici (0 : ℝ) :=
  ⟨(∑ i, cl.k i * B i) / N, div_nonneg (Finset.sum_nonneg fun i _ =>
    mul_nonneg (cl.k_pos i).le (B i).2) (le_of_lt N.2)⟩

/-- **Allocation of targeted baits.** For caps $C_i$ and a budget $s$, nonnegative numbers $B_i$
of baits near the classes $i$ form an allocation when $B_i \le C_i$ for every class $i$ and
$\sum_i B_i = s$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.3)][kotnis2013evaluating] (not read; unverified). -/
@[expose] def IsAllocation (C : ι → ℝ) (s : ℝ) (B : ι → Ici (0 : ℝ)) : Prop :=
  (∀ i, (B i : ℝ) ≤ C i) ∧ ∑ i, (B i : ℝ) = s

/-- **Greedy allocation of targeted baits.** For attractiveness $k_i$ and caps $C_i$,
nonnegative numbers $B_i$ of baits near the classes $i$ fill the classes greedily in decreasing
order of attractiveness up to their caps when a class receives baits only if every more
attractive class is full: if $k_j < k_i$ and $B_j > 0$, then $B_i = C_i$.

Source: as defined on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.3)][kotnis2013evaluating] (not read; unverified). -/
@[expose] def IsGreedy (k C : ι → ℝ) (B : ι → Ici (0 : ℝ)) : Prop :=
  ∀ i j, k j < k i → 0 < (B j : ℝ) → (B i : ℝ) = C i

omit [Fintype ι] in
/-! ### The greedy allocation maximizes the attractiveness-weighted total -/

-- Main's fractional knapsack (`CSLibExt.Algorithms.Lean.Approximation.KnapsackDensity`) has
-- natural-number weights and values and proves optimality only, so the greedy allocation with real
-- caps and attractiveness values, and its uniqueness, are proved here.

-- A non-greedy allocation can be improved by moving baits to a more attractive class.
private theorem exists_better_of_not_greedy {k C : ι → ℝ} {s : ℝ} {B : ι → Ici (0 : ℝ)}
    (hB : IsAllocation C s B) (hg : ¬ IsGreedy k C B) :
    ∃ B', IsAllocation C s B' ∧ ∑ l, k l * (B l : ℝ) < ∑ l, k l * (B' l : ℝ) := by
  classical
  rw [IsGreedy] at hg
  push Not at hg
  obtain ⟨i, j, hk, hj, hi⟩ := hg
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hk
  have hiC : (B i : ℝ) < C i := lt_of_le_of_ne (hB.1 i) hi
  set ε := min (B j : ℝ) (C i - B i) with hε
  have hε0 : 0 < ε := lt_min hj (by linarith)
  have hεj : ε ≤ B j := min_le_left _ _
  have hεi : ε ≤ C i - B i := min_le_right _ _
  let v : ι → ℝ := fun l => B l + ε * ((if l = i then 1 else 0) - (if l = j then 1 else 0))
  have hv : ∀ l, 0 ≤ v l ∧ v l ≤ C l := by
    intro l
    have h0 : (0 : ℝ) ≤ B l := (B l).2
    have hC := hB.1 l
    have hj0 : (0 : ℝ) ≤ B j := (B j).2
    simp only [v]
    split_ifs with h1 h2 h2
    · exact absurd (h1.symm.trans h2) hij
    · subst h1; constructor <;> linarith
    · subst h2; constructor <;> linarith [hB.1 l]
    · constructor <;> linarith
  refine ⟨fun l => ⟨v l, (hv l).1⟩, ⟨fun l => (hv l).2, ?_⟩, ?_⟩
  · simp only [v, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, mul_zero, add_zero]
    exact hB.2
  · simp only [v, mul_add, Finset.sum_add_distrib, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    nlinarith

-- Two greedy allocations with the same caps and budget are equal, for distinct attractiveness.
private theorem eq_of_greedy {k C : ι → ℝ} (hk : Function.Injective k) {s : ℝ}
    {B B' : ι → Ici (0 : ℝ)} (hB : IsAllocation C s B) (hB' : IsAllocation C s B')
    (hg : IsGreedy k C B) (hg' : IsGreedy k C B') : B = B' := by
  classical
  -- If the most attractive class where they differ has $B_i < B'_i$, then $\sum B < \sum B'$.
  have main : ∀ {B B' : ι → Ici (0 : ℝ)}, IsAllocation C s B → IsAllocation C s B' →
      IsGreedy k C B → IsGreedy k C B' → ∀ i, (B i : ℝ) < B' i →
      (∀ l, k i < k l → (B l : ℝ) = B' l) → False := by
    intro B B' hB hB' hg hg' i hi hmax
    have hiC : (B i : ℝ) < C i := lt_of_lt_of_le hi (hB'.1 i)
    have hle : ∀ l ∈ Finset.univ, (B l : ℝ) ≤ B' l := by
      intro l _
      rcases lt_trichotomy (k l) (k i) with h | h | h
      · have hz : (B l : ℝ) = 0 := by
          by_contra hne
          have := hg i l h (lt_of_le_of_ne (B l).2 (Ne.symm hne))
          exact absurd this hiC.ne
        rw [hz]; exact (B' l).2
      · rw [hk h]; exact hi.le
      · exact (hmax l h).le
    have := Finset.sum_lt_sum hle ⟨i, Finset.mem_univ _, hi⟩
    rw [hB.2, hB'.2] at this
    exact lt_irrefl _ this
  by_contra hne
  have hD : (Finset.univ.filter fun l => (B l : ℝ) ≠ B' l).Nonempty := by
    by_contra hemp
    apply hne
    funext l
    apply Subtype.ext
    by_contra hl
    exact hemp ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image _ k hD
  have hdi : (B i : ℝ) ≠ B' i := (Finset.mem_filter.1 hi).2
  have hagree : ∀ l, k i < k l → (B l : ℝ) = B' l := by
    intro l hl
    by_contra hne'
    exact absurd (himax l (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne'⟩)) (not_le.2 hl)
  rcases lt_or_gt_of_ne hdi with h | h
  · exact main hB hB' hg hg' i h hagree
  · exact main hB' hB hg' hg i h fun l hl => (hagree l hl).symm

-- Some allocation maximizes the attractiveness-weighted total.
private theorem exists_max (k C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) {s : ℝ} (hs : 0 ≤ s)
    (hsC : s < ∑ i, C i) :
    ∃ B, IsAllocation C s B ∧ ∀ B', IsAllocation C s B' →
      ∑ l, k l * (B' l : ℝ) ≤ ∑ l, k l * (B l : ℝ) := by
  have hsum : 0 < ∑ i, C i := lt_of_le_of_lt hs hsC
  let S : Set (ι → ℝ) := Set.Icc 0 C ∩ {b | ∑ i, b i = s}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hne : S.Nonempty := by
    refine ⟨fun i => C i * (s / ∑ i, C i), ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · exact mul_nonneg (hC i) (div_nonneg hs hsum.le)
    · exact mul_le_of_le_one_right (hC i) ((div_le_one hsum).2 hsC.le)
    · simp only [Set.mem_ofPred_eq, ← Finset.sum_mul]
      field_simp
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hne
    (show Continuous fun b : ι → ℝ => ∑ l, k l * b l by fun_prop).continuousOn
  refine ⟨fun l => ⟨b l, hb.1.1 l⟩, ⟨fun l => hb.1.2 l, hb.2⟩, fun B' hB' => ?_⟩
  have hmem : (fun l => (B' l : ℝ)) ∈ S := ⟨⟨fun l => (B' l).2, hB'.1⟩, hB'.2⟩
  exact hmax hmem

namespace Params

variable (P : Params) (cl : Classes ι)

-- The reproduction number with targeted baits as an explicit function of $y$.
private theorem targeted_eq (y : Ici (0 : ℝ)) : P.targetedReproductionNumber cl y =
    P.a ^ 2 * P.b * P.c * P.m * P.p ^ 2 * cl.secondMoment / (P.δ * P.μ) *
      ((P.δ + P.θ) / ((P.p * cl.meanAttractiveness + (1 - P.p) * y) *
        ((P.p * cl.meanAttractiveness + (1 - P.p) * y) * (P.δ + P.θ) +
          P.a * P.γ * (1 - P.p) * y))) *
      exp (-((P.δ + P.a * P.γ * (1 - P.p) * y / (P.p * cl.meanAttractiveness + (1 - P.p) * y)) *
        P.τ)) := by
  have hw : 0 < P.p * cl.meanAttractiveness + (1 - P.p) * y :=
    ({ P with x := y, x_nonneg := y.2 } : Params).mealHet_pos cl
  have hb : 0 ≤ P.a * P.γ * (1 - P.p) * y := by
    have := P.a_pos; have := P.γ_nonneg; have := P.p_le_one; have := y.2
    have h1 : 0 ≤ 1 - P.p := by linarith
    have : (0 : ℝ) ≤ y := y.2
    positivity
  have hD : 0 < (P.p * cl.meanAttractiveness + (1 - P.p) * y) * (P.δ + P.θ) +
      P.a * P.γ * (1 - P.p) * y := by
    have := P.δ_pos; have := P.θ_nonneg; nlinarith
  have := P.δ_pos; have := P.μ_pos
  rw [targetedReproductionNumber, reproductionNumberHet, removedFractionHet,
    incubationHazardHet]
  field_simp
  ring

/-- **Optimal targeting of paratransgenic baits.** For the parameters of the model with $p < 1$,
attractiveness classes with distinct attractiveness values $k_i$, $N > 0$ humans, caps $C_i \ge 0$
and $N x < \sum_i C_i$, the reproduction number with targeted baits is strictly decreasing in the
effective bait density $y$; exactly one allocation of the $N x$ baits minimizes it, and an
allocation minimizes it exactly when it is greedy.

The page leaves the hypotheses $p < 1$ (for $p = 1$ there are no sugar meals and the reproduction
number does not depend on $y$), $N > 0$ and $C_i \ge 0$ implicit.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`vector-borne-disease-models/paratransgenesis-for-malaria-control/`
`reproduction-number-of-the-ross-macdonald-model-with-paratransgenic-baits.md`,
which credits [Bhushan Kotnis and Joy Kuri, *Evaluating the usefulness of paratransgenesis for
malaria control* (Section 3.3, Theorem 3)][kotnis2013evaluating] (not read; unverified). -/
theorem targetedBaits (hp : P.p < 1) (hk : Function.Injective cl.k) (N : Ioi (0 : ℝ))
    (C : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hNC : (N : ℝ) * P.x < ∑ i, C i) :
    StrictAnti (P.targetedReproductionNumber cl) ∧
    (∃! B, IsAllocation C (N * P.x) B ∧ ∀ B', IsAllocation C (N * P.x) B' →
      P.targetedReproductionNumber cl (baitWeight cl N B) ≤
        P.targetedReproductionNumber cl (baitWeight cl N B')) ∧
    ∀ B, IsAllocation C (N * P.x) B →
      ((∀ B', IsAllocation C (N * P.x) B' →
        P.targetedReproductionNumber cl (baitWeight cl N B) ≤
          P.targetedReproductionNumber cl (baitWeight cl N B')) ↔ IsGreedy cl.k C B) := by
  have hanti : StrictAnti (P.targetedReproductionNumber cl) := by
    intro y₁ y₂ h12
    have h12' : (y₁ : ℝ) < y₂ := h12
    have hy₁ : (0 : ℝ) ≤ y₁ := y₁.2
    rw [targeted_eq, targeted_eq]
    have hq : 0 < 1 - P.p := by linarith
    have hk' := cl.meanAttractiveness_pos
    have hpk : 0 < P.p * cl.meanAttractiveness := mul_pos P.p_pos hk'
    have hδθ : 0 < P.δ + P.θ := by have := P.δ_pos; have := P.θ_nonneg; linarith
    have hc : 0 ≤ P.a * P.γ * (1 - P.p) := by
      have := P.a_pos; have := P.γ_nonneg; positivity
    set u₁ := P.p * cl.meanAttractiveness + (1 - P.p) * y₁
    set u₂ := P.p * cl.meanAttractiveness + (1 - P.p) * y₂
    have hu₁ : 0 < u₁ := by positivity
    have hu12 : u₁ < u₂ := by have := mul_lt_mul_of_pos_left h12' hq; linarith
    have hu₂ : 0 < u₂ := hu₁.trans hu12
    have hK0 : 0 < P.a ^ 2 * P.b * P.c * P.m * P.p ^ 2 * cl.secondMoment / (P.δ * P.μ) := by
      have := P.a_pos; have := P.b_pos; have := P.c_pos; have := P.m_pos; have := P.p_pos
      have := cl.secondMoment_pos; have := P.δ_pos; have := P.μ_pos
      positivity
    have hD₁ : 0 < u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁ := by
      have : 0 ≤ P.a * P.γ * (1 - P.p) * y₁ := mul_nonneg hc hy₁
      nlinarith
    have hD12 : u₁ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁) <
        u₂ * (u₂ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₂) := by
      have h1 : P.a * P.γ * (1 - P.p) * y₁ ≤ P.a * P.γ * (1 - P.p) * y₂ :=
        mul_le_mul_of_nonneg_left h12'.le hc
      have h2 : u₁ * (P.δ + P.θ) < u₂ * (P.δ + P.θ) := mul_lt_mul_of_pos_right hu12 hδθ
      have h3 : u₁ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁) <
          u₂ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁) :=
        mul_lt_mul_of_pos_right hu12 hD₁
      have h4 : u₂ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁) ≤
          u₂ * (u₂ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₂) :=
        mul_le_mul_of_nonneg_left (by linarith) hu₂.le
      linarith
    have hg : (P.δ + P.θ) / (u₂ * (u₂ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₂)) <
        (P.δ + P.θ) / (u₁ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁)) :=
      div_lt_div_of_pos_left hδθ (mul_pos hu₁ hD₁) hD12
    have hz : P.a * P.γ * (1 - P.p) * y₁ / u₁ ≤ P.a * P.γ * (1 - P.p) * y₂ / u₂ := by
      rw [div_le_div_iff₀ hu₁ hu₂]
      have : y₁ * u₂ ≤ y₂ * u₁ := by
        have : y₁ * (P.p * cl.meanAttractiveness) ≤ y₂ * (P.p * cl.meanAttractiveness) :=
          mul_le_mul_of_nonneg_right h12'.le hpk.le
        simp only [u₁, u₂]; nlinarith
      calc P.a * P.γ * (1 - P.p) * y₁ * u₂ = P.a * P.γ * (1 - P.p) * (y₁ * u₂) := by ring
        _ ≤ P.a * P.γ * (1 - P.p) * (y₂ * u₁) := mul_le_mul_of_nonneg_left this hc
        _ = P.a * P.γ * (1 - P.p) * y₂ * u₁ := by ring
    have hE : exp (-((P.δ + P.a * P.γ * (1 - P.p) * y₂ / u₂) * P.τ)) ≤
        exp (-((P.δ + P.a * P.γ * (1 - P.p) * y₁ / u₁) * P.τ)) := by
      apply exp_le_exp.2
      have := P.τ_nonneg
      nlinarith
    have hE₂ := exp_pos (-((P.δ + P.a * P.γ * (1 - P.p) * y₂ / u₂) * P.τ))
    have hg₁ : 0 < (P.δ + P.θ) / (u₁ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁)) := by
      positivity
    calc _ < P.a ^ 2 * P.b * P.c * P.m * P.p ^ 2 * cl.secondMoment / (P.δ * P.μ) *
          ((P.δ + P.θ) / (u₁ * (u₁ * (P.δ + P.θ) + P.a * P.γ * (1 - P.p) * y₁))) *
          exp (-((P.δ + P.a * P.γ * (1 - P.p) * y₂ / u₂) * P.τ)) := by
          gcongr
      _ ≤ _ := by gcongr
  -- Minimizing the reproduction number is maximizing the attractiveness-weighted total.
  have hmin : ∀ B B' : ι → Ici (0 : ℝ),
      P.targetedReproductionNumber cl (baitWeight cl N B) ≤
        P.targetedReproductionNumber cl (baitWeight cl N B') ↔
      ∑ l, cl.k l * (B' l : ℝ) ≤ ∑ l, cl.k l * (B l : ℝ) := by
    intro B B'
    rw [hanti.le_iff_ge, ← Subtype.coe_le_coe, baitWeight, baitWeight,
      div_le_div_iff_of_pos_right N.2]
  have hs : 0 ≤ (N : ℝ) * P.x := mul_nonneg (le_of_lt N.2) P.x_nonneg
  obtain ⟨Bs, hBs, hBsmax⟩ := exists_max cl.k C hC hs hNC
  -- A maximizer is greedy.
  have hgreedy : ∀ B, IsAllocation C (N * P.x) B → (∀ B', IsAllocation C (N * P.x) B' →
      ∑ l, cl.k l * (B' l : ℝ) ≤ ∑ l, cl.k l * (B l : ℝ)) → IsGreedy cl.k C B := by
    intro B hB hmax
    by_contra hng
    obtain ⟨B', hB', hlt⟩ := exists_better_of_not_greedy hB hng
    exact absurd (hmax B' hB') (not_le.2 hlt)
  have hBsg := hgreedy Bs hBs hBsmax
  refine ⟨hanti, ⟨Bs, ⟨hBs, fun B' hB' => (hmin Bs B').2 (hBsmax B' hB')⟩, ?_⟩, ?_⟩
  · rintro B ⟨hB, hBmin⟩
    exact eq_of_greedy hk hB hBs (hgreedy B hB fun B' hB' => (hmin B B').1 (hBmin B' hB')) hBsg
  · intro B hB
    constructor
    · intro hBmin
      exact hgreedy B hB fun B' hB' => (hmin B B').1 (hBmin B' hB')
    · intro hBg B' hB'
      rw [eq_of_greedy hk hB hBs hBg hBsg]
      exact (hmin Bs B').2 (hBsmax B' hB')

end Params

end Domains.Biology.Epidemiology.ParatransgenicBaits
