/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import MathlibExt.Probability.Causality.SelectionBias

/-!
# Staggered-adoption panel designs

A staggered-adoption panel design follows the units of a population, modelled as a probability
space, over the periods $1, \dots, T$ with $T \ge 2$. Treatment is binary and irreversible: no
unit is treated in the first period, and a treated unit stays treated. The adoption cohort $G$ of
a unit is its first treated period, or $\infty$ if it is never treated. A unit has a potential
outcome $Y_t(g)$ in each period $t$ for each first treatment period $g$ and for $g = \infty$, and
its observed outcome is $Y_t(G)$. The design assumes no anticipation, and parallel trends of the
untreated potential outcomes with the never-treated units, which have positive probability, as
the comparison group. Its parameters of interest are the group-time average treatment effects
$\operatorname{ATT}(g, t) = \mathbb{E}[Y_t(g) - Y_t(\infty) \mid G = g]$.

## Main definitions

* `StaggeredAdoptionDesign μ T`: a staggered-adoption panel design on the probability space
  `(Ω, μ)` with `T` periods, together with its no-anticipation and parallel-trends assumptions.
* `StaggeredAdoptionDesign.observedOutcome`: the observed outcome $Y_t = Y_t(G)$.
* `StaggeredAdoptionDesign.groupTimeATT`: the group-time average treatment effect
  $\operatorname{ATT}(g, t)$.

## Main results

* `StaggeredAdoptionDesign.groupTimeATT_eq_zero_of_lt`: under no anticipation, the group-time
  average treatment effect of a cohort vanishes in every period before its adoption.

## Implementation notes

* The period $t$ is the element $t - 1$ of `Fin T`, and the cohort $\infty$ is `⊤` in
  `WithTop (Fin T)`. A treatment indicator takes values in `Bool`, `true` standing for $1$. The
  cohort of a unit is the least period in which it is treated (`cohort`, through `Finset.min`).
* $\mathbb{E}[X \mid G = g]$ is the integral of $X$ against Mathlib's conditional probability
  `μ[|cohort D ← g]`, which is the zero measure when $\mathbb{P}(G = g) = 0$. The group-time
  effect is the average treatment effect on the treated of
  `MathlibExt.Probability.Causality.att`, taken on the cohort event $\{G = g\}$. The support
  $\mathcal{G}$ of the cohort is the set of cohorts of positive probability (`cohortSupport`), and
  both assumptions are imposed on the cohorts of $\mathcal{G}$ only.
* A potential outcome is given for every first treatment period, the first period included,
  although no unit is treated then. The potential outcomes of a cohort outside $\mathcal{G}$
  enter neither the assumptions nor the group-time effects, and enter the observed outcome only
  on a null set.
* `cohort` and `cohortSupport` carry no docstring and get no page. The basic facts about them are
  proved below: the cohort is never the first period (`StaggeredAdoptionDesign.pos_of_cohort_eq`),
  so $\mathcal{G} \subseteq \{2, \dots, T\} \cup \{\infty\}$
  (`StaggeredAdoptionDesign.pos_of_mem_cohortSupport`); a unit is treated in period $t$ exactly
  when its cohort is at most $t$ (`treatment_eq_true_iff_cohort_le`); the cohort lies in
  $\mathcal{G}$ almost surely (`ae_cohort_mem_cohortSupport`) and $\infty \in \mathcal{G}$
  (`StaggeredAdoptionDesign.top_mem_cohortSupport`).

## References

* [B. Callaway and P. H. C. Sant'Anna, *Difference-in-Differences with Multiple Time Periods*
  (§2)][callaway2020did].
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Domains.Economics.StaggeredAdoption

variable {Ω : Type*} {T : ℕ}

-- The adoption cohort of a unit under the treatment indicators `D`: its first treated period,
-- or `⊤` (the cohort `∞`) when it is treated in no period.
@[nolint docBlame]
def cohort (D : Fin T → Ω → Bool) (ω : Ω) : WithTop (Fin T) :=
  (Finset.univ.filter fun t => D t ω).min

theorem cohort_eq_top_iff {D : Fin T → Ω → Bool} {ω : Ω} :
    cohort D ω = ⊤ ↔ ∀ t, D t ω = false := by
  simp [cohort, Finset.min_eq_top, Finset.filter_eq_empty_iff]

theorem treatment_eq_true_iff_cohort_le {D : Fin T → Ω → Bool} {ω : Ω}
    (hD : Monotone fun t => D t ω) (t : Fin T) : D t ω = true ↔ cohort D ω ≤ t := by
  constructor
  · intro h
    exact Finset.min_le (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)
  · intro h
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    have hDa : D a ω = true := (Finset.mem_filter.mp (Finset.mem_of_min ha.symm)).2
    have hat : D a ω ≤ D t ω := hD (WithTop.coe_le_coe.mp (ha ▸ h))
    rw [hDa] at hat
    exact top_le_iff.mp hat

variable [MeasurableSpace Ω]

-- The support of the cohort under `μ`: the cohorts of positive probability.
@[nolint docBlame]
def cohortSupport (μ : Measure Ω) (D : Fin T → Ω → Bool) : Set (WithTop (Fin T)) :=
  {g | 0 < μ (cohort D ⁻¹' {g})}

/-- **Staggered-adoption panel design.** The units form a probability space $(\Omega, \mathbb{P})$,
a unit being a point $\omega \in \Omega$, and are followed over the periods $1, \dots, T$, where
$T \ge 2$. A staggered-adoption panel design consists of:

- for each period $t$, a measurable treatment indicator $D_t : \Omega \to \{0, 1\}$, such that
  every unit has $D_1 = 0$ and $D_t \le D_{t'}$ whenever $t \le t'$;
- for each period $t$ and each $g \in \{1, \dots, T\} \cup \{\infty\}$, an integrable potential
  outcome $Y_t(g) : \Omega \to \mathbb{R}$, the outcome in period $t$ had the unit been first
  treated in period $g$, or never treated if $g = \infty$;
- positive probability $\mathbb{P}(G = \infty) > 0$ of the never-treated units;
- no anticipation: $\mathbb{E}[Y_t(g) \mid G = g] = \mathbb{E}[Y_t(\infty) \mid G = g]$ for every
  $g \in \mathcal{G} \setminus \{\infty\}$ and every period $t < g$;
- parallel trends with the never-treated units as the comparison group:
  $\mathbb{E}[\Delta_t \mid G = g] = \mathbb{E}[\Delta_t \mid G = \infty]$ for every
  $g \in \mathcal{G} \setminus \{\infty\}$ and every period $t \ge g$ other than the first, where
  $\Delta_t = Y_t(\infty) - Y_{t-1}(\infty)$.

Here the adoption cohort of a unit is its first treated period, $G = \min\{t : D_t = 1\}$, with
$G = \infty$ when $D_t = 0$ in every period; $\mathcal{G} = \{g : \mathbb{P}(G = g) > 0\}$ is the
support of $G$; and $\mathbb{E}[X \mid G = g]$ is the expectation of $X$ under the conditional
probability $\mathbb{P}(\cdot \mid G = g)$.

Source: [B. Callaway and P. H. C. Sant'Anna, *Difference-in-Differences with Multiple Time
Periods* (§2.1 with Assumption 1, pp. 5–6; footnote 6, p. 7; §2.3, Assumptions 3 and 4,
p. 8)][callaway2020did], with $\delta = 0$ and without covariates in Assumptions 3 and 4, and
with a never-treated group (footnote 5, p. 6). There, treatment is irreversible almost surely,
potential outcomes are given for $g \in \{2, \dots, T\}$ and for never being treated (written
$Y_t(0)$), and $\mathcal{G}$ denotes the support of $G$ without $\infty$. -/
structure StaggeredAdoptionDesign (μ : Measure Ω) [IsProbabilityMeasure μ] (T : ℕ) where
  /-- There are at least two periods. -/
  two_le : 2 ≤ T
  /-- The treatment indicators: `treatment t ω` holds when the unit `ω` is treated in period
  `t`. -/
  treatment : Fin T → Ω → Bool
  /-- Each treatment indicator is measurable. -/
  measurable_treatment : ∀ t, Measurable (treatment t)
  /-- No unit is treated in the first period. -/
  treatment_first : ∀ ω, treatment ⟨0, by omega⟩ ω = false
  /-- Treatment is irreversible. -/
  monotone_treatment : ∀ ω, Monotone fun t => treatment t ω
  /-- The potential outcomes: `potentialOutcome t g ω` is the outcome of the unit `ω` in period
  `t` had it been first treated in period `g`, or never treated if `g = ⊤`. -/
  potentialOutcome : Fin T → WithTop (Fin T) → Ω → ℝ
  /-- Each potential outcome is integrable. -/
  integrable_potentialOutcome : ∀ t g, Integrable (potentialOutcome t g) μ
  /-- The never-treated units have positive probability. -/
  never_treated_pos : 0 < μ (cohort treatment ⁻¹' {⊤})
  /-- No anticipation, for the cohorts of positive probability. -/
  no_anticipation : ∀ g t : Fin T, (g : WithTop (Fin T)) ∈ cohortSupport μ treatment → t < g →
    ∫ ω, potentialOutcome t g ω ∂μ[|cohort treatment ← (g : WithTop (Fin T))] =
      ∫ ω, potentialOutcome t ⊤ ω ∂μ[|cohort treatment ← (g : WithTop (Fin T))]
  /-- Parallel trends with the never-treated comparison group, for the cohorts of positive
  probability: `s` is the period before `t`. -/
  parallel_trends : ∀ g s t : Fin T, (g : WithTop (Fin T)) ∈ cohortSupport μ treatment →
    (s : ℕ) + 1 = t → g ≤ t →
    ∫ ω, (potentialOutcome t ⊤ ω - potentialOutcome s ⊤ ω)
        ∂μ[|cohort treatment ← (g : WithTop (Fin T))] =
      ∫ ω, (potentialOutcome t ⊤ ω - potentialOutcome s ⊤ ω) ∂μ[|cohort treatment ← ⊤]

theorem measurableSet_cohort_preimage {D : Fin T → Ω → Bool} (hD : ∀ t, Measurable (D t))
    (s : Set (WithTop (Fin T))) : MeasurableSet (cohort D ⁻¹' s) := by
  have hm : Measurable fun ω (t : Fin T) => D t ω := measurable_pi_iff.mpr hD
  exact hm
    (Set.toFinite {p : Fin T → Bool | (Finset.univ.filter fun t => p t).min ∈ s}).measurableSet

theorem ae_cohort_mem_cohortSupport (μ : Measure Ω) (D : Fin T → Ω → Bool) :
    ∀ᵐ ω ∂μ, cohort D ω ∈ cohortSupport μ D := by
  rw [ae_iff]
  have h : {ω | cohort D ω ∉ cohortSupport μ D} =
      ⋃ g ∈ (cohortSupport μ D)ᶜ, cohort D ⁻¹' {g} := by
    ext ω
    simp
  rw [h, measure_biUnion_null_iff (Set.to_countable _)]
  intro g hg
  simpa [cohortSupport] using hg

namespace StaggeredAdoptionDesign

variable {μ : Measure Ω} [IsProbabilityMeasure μ] (P : StaggeredAdoptionDesign μ T)

/-- **Observed outcome in a staggered-adoption panel design.** In a staggered-adoption panel
design, a unit $\omega$ of the probability space of units has a potential outcome $Y_t(g)$ in each
period $t$ for each first treatment period $g \in \{1, \dots, T\}$ and for $g = \infty$ (never
treated), and an adoption cohort $G$: its first treated period, or $\infty$ if it is never
treated. Its observed outcome in period $t$ is the potential outcome of its own cohort,
$Y_t = Y_t(G)$.

Source: [B. Callaway and P. H. C. Sant'Anna, *Difference-in-Differences with Multiple Time
Periods* (§2.1, equation (2.1), p. 6)][callaway2020did], where it is written, with the unit
index dropped, $Y_t = Y_t(0) + \sum_{g=2}^{T} (Y_t(g) - Y_t(0)) G_g$, with the indicator
$G_g = \mathbf{1}\{G = g\}$ and $Y_t(0)$ the potential outcome of never being treated. -/
def observedOutcome (t : Fin T) (ω : Ω) : ℝ :=
  P.potentialOutcome t (cohort P.treatment ω) ω

/-- **Group-time average treatment effect.** In a staggered-adoption panel design, let
$\mathbb{P}$ be the probability on the units, $G$ the adoption cohort of a unit (its first treated
period, or $\infty$ if it is never treated) and $Y_t(g)$ its potential outcomes (its outcome in
period $t$ had it been first treated in period $g$, or never treated if $g = \infty$). The
group-time average treatment effect of the cohort first treated in period $g$, in period $t$, is

$$\operatorname{ATT}(g, t) = \mathbb{E}[Y_t(g) - Y_t(\infty) \mid G = g],$$

the expectation under the conditional probability $\mathbb{P}(\cdot \mid G = g)$, for any two
periods $g$ and $t$, with the convention that the expectation is $0$ when
$\mathbb{P}(G = g) = 0$.

Source: [B. Callaway and P. H. C. Sant'Anna, *Difference-in-Differences with Multiple Time
Periods* (§2.2, p. 7)][callaway2020did], where $Y_t(\infty)$ is written $Y_t(0)$. -/
noncomputable def groupTimeATT (g t : Fin T) : ℝ :=
  MathlibExt.Probability.Causality.att μ (cohort P.treatment ⁻¹' {(g : WithTop (Fin T))})
    (P.potentialOutcome t ⊤) (P.potentialOutcome t g)

theorem observedOutcome_of_cohort_eq {t : Fin T} {ω : Ω} {g : WithTop (Fin T)}
    (h : cohort P.treatment ω = g) : P.observedOutcome t ω = P.potentialOutcome t g ω := by
  rw [observedOutcome, h]

theorem pos_of_cohort_eq {ω : Ω} {g : Fin T} (h : cohort P.treatment ω = g) : 0 < (g : ℕ) := by
  have hg : P.treatment g ω = true := (Finset.mem_filter.mp (Finset.mem_of_min h)).2
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have : g = ⟨0, by have := P.two_le; omega⟩ := Fin.ext h0
  rw [this, P.treatment_first ω] at hg
  exact Bool.false_ne_true hg

theorem pos_of_mem_cohortSupport {g : Fin T}
    (hg : (g : WithTop (Fin T)) ∈ cohortSupport μ P.treatment) : 0 < (g : ℕ) := by
  by_contra h0
  have hempty : cohort P.treatment ⁻¹' {(g : WithTop (Fin T))} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω => h0 (P.pos_of_cohort_eq hω)
  simp [cohortSupport, hempty] at hg

theorem top_mem_cohortSupport : ⊤ ∈ cohortSupport μ P.treatment :=
  P.never_treated_pos

/-- **Group-time effects vanish before adoption.** In a staggered-adoption panel design, let
$\mathbb{P}$ be the probability on the units, $G$ the adoption cohort of a unit (its first treated
period, or $\infty$ if it is never treated), $Y_t(g)$ its potential outcomes (its outcome in
period $t$ had it been first treated in period $g$, or never treated if $g = \infty$), and
$\operatorname{ATT}(g, t) = \mathbb{E}[Y_t(g) - Y_t(\infty) \mid G = g]$, the expectation under
the conditional probability given $G = g$, which is $0$ when $\mathbb{P}(G = g) = 0$. The design
assumes no anticipation: $\mathbb{E}[Y_t(g) \mid G = g] = \mathbb{E}[Y_t(\infty) \mid G = g]$
whenever $\mathbb{P}(G = g) > 0$ and $t < g$. Then $\operatorname{ATT}(g, t) = 0$ for all
periods $g$ and $t$ with $t < g$.

Source: [B. Callaway and P. H. C. Sant'Anna, *Difference-in-Differences with Multiple Time
Periods* (§2.3, p. 8)][callaway2020did], with $\delta = 0$ and without covariates, where it is
stated under Assumption 3 alone, for the cohorts $g$ in the support of $G$. -/
theorem groupTimeATT_eq_zero_of_lt {g t : Fin T} (h : t < g) : P.groupTimeATT g t = 0 := by
  by_cases hg : (g : WithTop (Fin T)) ∈ cohortSupport μ P.treatment
  · have hs : μ (cohort P.treatment ⁻¹' {(g : WithTop (Fin T))}) ≠ 0 := ne_of_gt hg
    have hint (g' : WithTop (Fin T)) :
        Integrable (P.potentialOutcome t g') μ[|cohort P.treatment ← (g : WithTop (Fin T))] :=
      (P.integrable_potentialOutcome t g').restrict.smul_measure (ENNReal.inv_ne_top.2 hs)
    rw [groupTimeATT, MathlibExt.Probability.Causality.att, integral_sub (hint _) (hint _),
      P.no_anticipation g t hg h, sub_self]
  · have hs : μ (cohort P.treatment ⁻¹' {(g : WithTop (Fin T))}) = 0 := by
      simpa [cohortSupport] using hg
    rw [groupTimeATT, MathlibExt.Probability.Causality.att, cond_eq_zero_of_meas_eq_zero hs,
      integral_zero_measure]

end StaggeredAdoptionDesign

end Domains.Economics.StaggeredAdoption
