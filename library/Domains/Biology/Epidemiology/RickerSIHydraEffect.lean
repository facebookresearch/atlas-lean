/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infection-induced hydra effect in a Ricker SI model

Hosts reproduce with Ricker growth $g(x) = r x e^{-bx}$, survive each generation with probability
$1 - d$, and susceptibles escape infection with probability $e^{-\beta I}$. Infected hosts have
relative fecundity $w$ and extra mortality probability $\mu$. Without disease the host population
$\bar S$ has the positive fixed point $\bar S^* = \frac1b \ln\frac rd$ when $r > d$. With disease,
for $0 \le w \le 1$ and $\mu \ge 0$, an endemic fixed point $(S^*, I^*)$ exists exactly when
$d/r < e^{-C}$, with $C = b(1 - \nu)/(\beta(1 - d))$ and $\nu = (1 - d)(1 - \mu)$, and it is then
unique. Its effective reproducing population $S^* + wI^*$ never exceeds $\bar S^*$, and falls
short of it exactly when infection carries a fitness cost, $(1 - w, \mu) \ne (0, 0)$. When
moreover $w < 1 - \beta/b$ and $d \ge 1/2$, the total population $S^* + I^*$ exceeds $\bar S^*$:
an infection-induced hydra effect.

The hypothesis of the page's statement that a hydra effect in the extra mortality implies one in
the fecundity reduction, $\ln\frac rd < \frac{wbd}{\beta(1 - d)}$, is incompatible with any endemic
fixed point, so that statement is not formalized. The page's closing sentence, a numerical
observation about cycling populations, is not formalized either.
-/

public section

open Real Set Filter Topology

namespace Domains.Biology.Epidemiology.RickerSIHydraEffect

/-- **Parameters of the Ricker SI model.** The maximal per-capita growth $r > 0$ and the density
dependence $b > 0$ of Ricker reproduction, the probability $d$ of natural death in a generation,
with $0 < d < 1$, and the transmission coefficient $\beta > 0$. The page's $\bar S^*$ and $C$
divide by $d$ and by $1 - d$, and the page gives no sign for $\beta$; the restrictions
$0 < d < 1$ and $\beta > 0$ are ours. The relative fecundity $w$ and the extra mortality
probability $\mu$ of infected hosts are kept as separate arguments, since the page varies them.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
structure Params where
  /-- The maximal per-capita growth. -/
  r : ℝ
  /-- The density dependence of reproduction. -/
  b : ℝ
  /-- The probability of natural death in a generation. -/
  d : ℝ
  /-- The transmission coefficient. -/
  β : ℝ
  /-- The maximal per-capita growth is positive. -/
  r_pos : 0 < r
  /-- The density dependence is positive. -/
  b_pos : 0 < b
  /-- The natural death probability is positive. -/
  d_pos : 0 < d
  /-- The natural death probability is less than one. -/
  d_lt_one : d < 1
  /-- The transmission coefficient is positive. -/
  β_pos : 0 < β

namespace Params

variable (p : Params)

/-- **The disease-free system.** The page's map
$\bar S \mapsto r\bar S e^{-b\bar S} + (1 - d)\bar S$ of the host population without disease.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
noncomputable def diseaseFreeMap (S : ℝ) : ℝ := p.r * S * exp (-(p.b * S)) + (1 - p.d) * S

/-- **The disease-free fixed point.** The page's $\bar S^* = \frac1b \ln\frac rd$, a fixed point of
the disease-free system when $r > d$.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
noncomputable def diseaseFreeLevel : ℝ := log (p.r / p.d) / p.b

/-- **The disease-free fixed point.** A positive host population is a fixed point of the
disease-free system exactly when it equals $\bar S^* = \frac1b \ln\frac rd$.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
theorem diseaseFreeMap_eq_self_iff {S : ℝ} (hS : 0 < S) :
    p.diseaseFreeMap S = S ↔ S = p.diseaseFreeLevel := by
  have hb := p.b_pos
  have hd := p.d_pos
  have hr := p.r_pos
  rw [diseaseFreeMap, diseaseFreeLevel, eq_div_iff hb.ne']
  constructor
  · intro h
    have h1 : p.r * exp (-(p.b * S)) = p.d := by
      have : S * (p.r * exp (-(p.b * S)) - p.d) = 0 := by linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hS.ne'
      · linarith
    have h2 : exp (p.b * S) = p.r / p.d := by
      rw [eq_div_iff hd.ne', ← h1, mul_comm p.r, ← mul_assoc, ← exp_add]
      simp
    rw [← h2, log_exp, mul_comm]
  · intro h
    have h2 : exp (p.b * S) = p.r / p.d := by
      rw [mul_comm, h, exp_log (div_pos hr hd)]
    have h1 : p.r * exp (-(p.b * S)) = p.d := by
      rw [exp_neg, h2]; field_simp
    linear_combination S * h1

/-- **The disease-free fixed point is positive exactly when $r > d$.** The level
$\bar S^* = \frac1b \ln\frac rd$ is positive exactly when the maximal growth $r$ exceeds the death
probability $d$.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
theorem diseaseFreeLevel_pos_iff : 0 < p.diseaseFreeLevel ↔ p.d < p.r := by
  rw [diseaseFreeLevel, div_pos_iff_of_pos_right p.b_pos, log_pos_iff (div_pos p.r_pos p.d_pos).le,
    one_lt_div p.d_pos]

/-- **The system with disease.** The page's map
$(S, I) \mapsto (S', I')$ with

$$S' = r(S + wI)e^{-b(S + wI)} + (1 - d)Se^{-\beta I}, \qquad
I' = (1 - d)S\bigl(1 - e^{-\beta I}\bigr) + (1 - d)(1 - \mu)I,$$

for infected hosts of relative fecundity $w$ and extra mortality probability $\mu$. The page takes
$w$ and $\mu$ in $[0, 1]$; the map takes any reals.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
noncomputable def map (w μ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.r * (x.1 + w * x.2) * exp (-(p.b * (x.1 + w * x.2))) +
      (1 - p.d) * x.1 * exp (-(p.β * x.2)),
    (1 - p.d) * x.1 * (1 - exp (-(p.β * x.2))) + (1 - p.d) * (1 - μ) * x.2)

/-- **The survival of infected hosts.** The page's $\nu = (1 - d)(1 - \mu)$.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
noncomputable def infectedSurvival (μ : ℝ) : ℝ := (1 - p.d) * (1 - μ)

/-- **The endemic threshold constant.** The page's $C = b(1 - \nu)/(\beta(1 - d))$, with
$\nu = (1 - d)(1 - \mu)$ the survival of infected hosts.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
noncomputable def endemicThreshold (μ : ℝ) : ℝ :=
  p.b * (1 - p.infectedSurvival μ) / (p.β * (1 - p.d))

theorem diseaseFreeMap_apply (S : ℝ) :
    p.diseaseFreeMap S = p.r * S * exp (-(p.b * S)) + (1 - p.d) * S := by rw [diseaseFreeMap]

theorem diseaseFreeLevel_eq : p.diseaseFreeLevel = log (p.r / p.d) / p.b := by
  rw [diseaseFreeLevel]

theorem map_apply (w μ : ℝ) (x : ℝ × ℝ) :
    p.map w μ x = (p.r * (x.1 + w * x.2) * exp (-(p.b * (x.1 + w * x.2))) +
      (1 - p.d) * x.1 * exp (-(p.β * x.2)),
    (1 - p.d) * x.1 * (1 - exp (-(p.β * x.2))) + (1 - p.d) * (1 - μ) * x.2) := by rw [map]

theorem infectedSurvival_eq (μ : ℝ) : p.infectedSurvival μ = (1 - p.d) * (1 - μ) := by
  rw [infectedSurvival]

theorem endemicThreshold_eq_div (μ : ℝ) :
    p.endemicThreshold μ = p.b * (1 - p.infectedSurvival μ) / (p.β * (1 - p.d)) := by
  rw [endemicThreshold]

/-- **Endemic fixed points.** A fixed point $(S^*, I^*)$ of the system with disease with
$I^* > 0$.

Source: as defined on the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
def IsEndemicFixedPoint (w μ : ℝ) (x : ℝ × ℝ) : Prop := p.map w μ x = x ∧ 0 < x.2

variable {p}

theorem IsEndemicFixedPoint.fst_eq {w μ : ℝ} {x : ℝ × ℝ} (h : p.IsEndemicFixedPoint w μ x) :
    p.r * (x.1 + w * x.2) * exp (-(p.b * (x.1 + w * x.2))) +
      (1 - p.d) * x.1 * exp (-(p.β * x.2)) = x.1 :=
  congrArg Prod.fst h.1

theorem IsEndemicFixedPoint.snd_eq {w μ : ℝ} {x : ℝ × ℝ} (h : p.IsEndemicFixedPoint w μ x) :
    (1 - p.d) * x.1 * (1 - exp (-(p.β * x.2))) + (1 - p.d) * (1 - μ) * x.2 = x.2 :=
  congrArg Prod.snd h.1

-- The infection equation: `(1 - ν) I = (1 - d) S (1 - e^{-βI})`.
private theorem IsEndemicFixedPoint.infection {w μ : ℝ} {x : ℝ × ℝ}
    (h : p.IsEndemicFixedPoint w μ x) :
    (p.d + μ * (1 - p.d)) * x.2 = (1 - p.d) * x.1 * (1 - exp (-(p.β * x.2))) := by
  have := h.snd_eq; linarith

-- The sum of the two equations: `r N e^{-bN} = d S + (1 - ν) I`.
private theorem IsEndemicFixedPoint.reproduction {w μ : ℝ} {x : ℝ × ℝ}
    (h : p.IsEndemicFixedPoint w μ x) :
    p.r * (x.1 + w * x.2) * exp (-(p.b * (x.1 + w * x.2))) =
      p.d * x.1 + (p.d + μ * (1 - p.d)) * x.2 := by
  have h1 := h.fst_eq; have h2 := h.snd_eq; linarith

theorem IsEndemicFixedPoint.fst_pos {w μ : ℝ} {x : ℝ × ℝ} (hμ : 0 ≤ μ)
    (h : p.IsEndemicFixedPoint w μ x) : 0 < x.1 := by
  have hd := p.d_pos; have hd1 := p.d_lt_one
  have hI := h.2
  have hy : 0 < 1 - exp (-(p.β * x.2)) := by
    have : exp (-(p.β * x.2)) < 1 := exp_lt_one_iff.2 (by nlinarith [p.β_pos])
    linarith
  have hlhs : 0 < (p.d + μ * (1 - p.d)) * x.2 := by
    have : 0 < p.d + μ * (1 - p.d) := by nlinarith
    positivity
  rw [h.infection] at hlhs
  by_contra hS
  push Not at hS
  have : (1 - p.d) * x.1 * (1 - exp (-(p.β * x.2))) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hS) hy.le
  linarith

-- The key identity behind the comparison with the disease-free level.
private theorem IsEndemicFixedPoint.effective_mul {w μ : ℝ} {x : ℝ × ℝ}
    (h : p.IsEndemicFixedPoint w μ x) :
    (x.1 + w * x.2) * (p.r * exp (-(p.b * (x.1 + w * x.2))) - p.d) =
      (p.d * (1 - w) + μ * (1 - p.d)) * x.2 := by
  have := h.reproduction; linear_combination this

/-- **The effective reproducing population never exceeds the disease-free level.** For
$w, \mu$ with $0 \le w \le 1$ and $\mu \ge 0$, an endemic fixed point satisfies
$S^* + wI^* \le \bar S^*$, where $\bar S^* = \frac1b \ln\frac rd$ is the disease-free fixed point.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
theorem IsEndemicFixedPoint.effective_le_diseaseFreeLevel {w μ : ℝ} {x : ℝ × ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hμ : 0 ≤ μ) (h : p.IsEndemicFixedPoint w μ x) :
    x.1 + w * x.2 ≤ p.diseaseFreeLevel := by
  have hS := h.fst_pos hμ
  have hN : 0 < x.1 + w * x.2 := by nlinarith [h.2]
  have hd1 := p.d_lt_one; have hd := p.d_pos
  have hc : 0 ≤ (p.d * (1 - w) + μ * (1 - p.d)) * x.2 :=
    mul_nonneg (by nlinarith) h.2.le
  rw [← h.effective_mul] at hc
  have hb := p.b_pos; have hr := p.r_pos
  have hiff : x.1 + w * x.2 ≤ p.diseaseFreeLevel ↔
      p.d ≤ p.r * exp (-(p.b * (x.1 + w * x.2))) := by
    rw [diseaseFreeLevel, le_div_iff₀ hb, ← exp_le_exp, exp_log (div_pos hr hd), le_div_iff₀ hd,
      exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm (x.1 + w * x.2),
      mul_comm (exp _)]
  rw [hiff]
  linarith [nonneg_of_mul_nonneg_right hc hN]

/-- **The inequality is strict exactly when infection costs fitness.** For $w, \mu$ with
$0 \le w \le 1$ and $\mu \ge 0$, at an endemic fixed point the inequality $S^* + wI^* < \bar S^*$,
where $\bar S^* = \frac1b \ln\frac rd$ is the disease-free fixed point, holds exactly when
$d\tilde w + \mu(1 - d) > 0$, with $\tilde w = 1 - w$ the fecundity reduction, that is, unless
$\tilde w = \mu = 0$.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
theorem IsEndemicFixedPoint.effective_lt_diseaseFreeLevel_iff {w μ : ℝ} {x : ℝ × ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ) (h : p.IsEndemicFixedPoint w μ x) :
    (x.1 + w * x.2 < p.diseaseFreeLevel ↔ 0 < p.d * (1 - w) + μ * (1 - p.d)) ∧
      (x.1 + w * x.2 < p.diseaseFreeLevel ↔ 1 - w ≠ 0 ∨ μ ≠ 0) := by
  have hS := h.fst_pos hμ
  have hI := h.2
  have hN : 0 < x.1 + w * x.2 := by nlinarith
  have hd1 := p.d_lt_one; have hd := p.d_pos
  have key := h.effective_mul
  have hb := p.b_pos; have hr := p.r_pos
  have hiff : x.1 + w * x.2 < p.diseaseFreeLevel ↔
      p.d < p.r * exp (-(p.b * (x.1 + w * x.2))) := by
    rw [diseaseFreeLevel, lt_div_iff₀ hb, ← exp_lt_exp, exp_log (div_pos hr hd), lt_div_iff₀ hd,
      exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (exp_pos _), mul_comm (x.1 + w * x.2),
      mul_comm (exp _)]
  have h1 : x.1 + w * x.2 < p.diseaseFreeLevel ↔ 0 < p.d * (1 - w) + μ * (1 - p.d) := by
    rw [hiff]
    constructor
    · intro hlt
      have : 0 < (x.1 + w * x.2) * (p.r * exp (-(p.b * (x.1 + w * x.2))) - p.d) :=
        mul_pos hN (by linarith)
      rw [key] at this
      exact pos_of_mul_pos_left this hI.le
    · intro hpos
      have : 0 < (p.d * (1 - w) + μ * (1 - p.d)) * x.2 := mul_pos hpos hI
      rw [← key] at this
      linarith [pos_of_mul_pos_right this hN.le]
  refine ⟨h1, h1.trans ?_⟩
  constructor
  · intro hpos
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at hpos
    simp at hpos
  · rintro (hw | hμ')
    · have : 0 < 1 - w := lt_of_le_of_ne (by linarith) (Ne.symm hw)
      nlinarith
    · have : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ')
      nlinarith

/-- **A sufficient condition for an infection-induced hydra effect.** For $0 \le w$ and
$\mu \ge 0$, if $w < 1 - \beta/b$ and $d \ge 1/2$, every endemic fixed point has
$S^* + I^* > \bar S^*$, whatever the disease-induced mortality $\mu$, where
$\bar S^* = \frac1b \ln\frac rd$ is the disease-free fixed point.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which credits [L. F. Strube, S. Elgart and L. M. Childs, *Infection-induced increases to
population size during cycles in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7),
Theorem 1, Lemmas 2–4, Theorem 5) and Appendix B)][strube2024infection] (not read; unverified). -/
theorem IsEndemicFixedPoint.diseaseFreeLevel_lt_total {w μ : ℝ} {x : ℝ × ℝ} (hw0 : 0 ≤ w)
    (hw : w < 1 - p.β / p.b) (hd2 : 1 / 2 ≤ p.d) (hμ : 0 ≤ μ) (h : p.IsEndemicFixedPoint w μ x) :
    p.diseaseFreeLevel < x.1 + x.2 := by
  have hb := p.b_pos; have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos
  have hβ := p.β_pos
  have hS := h.fst_pos hμ
  have hI := h.2
  set S := x.1 with hSdef
  set I := x.2 with hIdef
  set k := p.d + μ * (1 - p.d) with hk
  have hk0 : 0 < k := by rw [hk]; nlinarith
  set N := S + w * I with hN
  have hNpos : 0 < N := by rw [hN]; nlinarith
  have hrep : p.r * N * exp (-(p.b * N)) = p.d * S + k * I := h.reproduction
  have hinf : k * I = (1 - p.d) * S * (1 - exp (-(p.β * I))) := h.infection
  -- `S > k / ((1 - d) β)`, from `1 - e^{-βI} < βI`.
  have hexp : 1 - exp (-(p.β * I)) < p.β * I := by
    have := add_one_lt_exp (x := -(p.β * I)) (by nlinarith)
    linarith
  have hSk : k < (1 - p.d) * p.β * S := by
    have h1 : k * I < (1 - p.d) * S * (p.β * I) := by
      rw [hinf]; exact mul_lt_mul_of_pos_left hexp (by nlinarith)
    nlinarith
  have hβw : p.β < p.b * (1 - w) := by
    have h1 : p.β / p.b < 1 - w := by linarith
    rwa [div_lt_iff₀ hb, mul_comm] at h1
  have hw1 : w < 1 := by nlinarith
  -- `k - d w < b (1 - w) d N`.
  have hmain : k - p.d * w < p.b * (1 - w) * p.d * N := by
    have h1 : (1 - p.d) * (k - p.d * w) ≤ p.d * k := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * p.d - 1) hk0.le,
        mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - p.d) hd.le) hw0]
    have h2 : p.d * k < p.d * ((1 - p.d) * p.β * S) := mul_lt_mul_of_pos_left hSk hd
    have h3 : p.d * ((1 - p.d) * p.β * S) ≤ p.d * ((1 - p.d) * (p.b * (1 - w)) * S) := by
      have : 0 ≤ p.d * (1 - p.d) * S := by positivity
      nlinarith
    have h4 : S ≤ N := by rw [hN]; nlinarith
    have h5 : (1 - p.d) * (k - p.d * w) < (1 - p.d) * (p.b * (1 - w) * p.d * N) := by
      have : 0 ≤ p.d * (1 - p.d) * (p.b * (1 - w)) := by
        have : 0 < 1 - w := by linarith
        positivity
      nlinarith
    exact lt_of_mul_lt_mul_left h5 (by linarith)
  -- `log (r / d) = b N + log (M / (d N))` with `M = d S + k I`.
  have hM : 0 < p.d * S + k * I := by positivity
  have hrd : p.r / p.d = (p.d * S + k * I) / (p.d * N) * exp (p.b * N) := by
    rw [← hrep]
    field_simp
    rw [← exp_add]
    simp
  have hlog : log (p.r / p.d) = log ((p.d * S + k * I) / (p.d * N)) + p.b * N := by
    rw [hrd, log_mul (by positivity) (exp_pos _).ne', log_exp]
  have hle := log_le_sub_one_of_pos (show 0 < (p.d * S + k * I) / (p.d * N) by positivity)
  have hdiff : (p.d * S + k * I) / (p.d * N) - 1 = (k - p.d * w) * I / (p.d * N) := by
    rw [hN]; field_simp; ring
  have hfrac : (k - p.d * w) * I / (p.d * N) < p.b * (1 - w) * I := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  rw [diseaseFreeLevel, div_lt_iff₀ hb]
  have : p.b * N + p.b * (1 - w) * I = (S + I) * p.b := by rw [hN]; ring
  linarith

/-! ### Existence and uniqueness of the endemic fixed point -/

-- `u / (1 - e^{-u})` is strictly increasing on `(0, ∞)`.
private theorem strictMonoOn_div_one_sub_exp_neg :
    StrictMonoOn (fun u : ℝ => u / (1 - exp (-u))) (Ioi 0) := by
  have hne : ∀ u : ℝ, 0 < u → 1 - exp (-u) ≠ 0 := fun u hu => by
    have : exp (-u) < 1 := exp_lt_one_iff.2 (by linarith)
    linarith
  have hderiv : ∀ u : ℝ, 0 < u → HasDerivAt (fun u : ℝ => u / (1 - exp (-u)))
      ((1 * (1 - exp (-u)) - u * -(exp (-u) * -1)) / (1 - exp (-u)) ^ 2) u := fun u hu =>
    (hasDerivAt_id' u).div (((hasDerivAt_neg u).exp).const_sub 1) (hne u hu)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioi] at hu
    rw [(hderiv u hu).deriv]
    have hpos : 0 < 1 - exp (-u) - u * exp (-u) := by
      have h1 := add_one_lt_exp (x := u) hu.ne'
      have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
      have h3 : 0 < exp (-u) := exp_pos _
      nlinarith [mul_pos (sub_pos.2 h1) h3]
    have : (1 * (1 - exp (-u)) - u * -(exp (-u) * -1)) = 1 - exp (-u) - u * exp (-u) := by ring
    rw [this]
    exact div_pos hpos (pow_pos (sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu))) 2)

private theorem div_one_sub_exp_neg_le {u : ℝ} (hu : 0 < u) : u / (1 - exp (-u)) ≤ 1 + u := by
  rw [div_le_iff₀ (sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu)))]
  have h1 := add_one_le_exp u
  have h2 : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have h3 : 0 < exp (-u) := exp_pos _
  nlinarith

-- The coefficient `a = (1 - ν) / (1 - d)`.
private noncomputable def coeffA (μ : ℝ) : ℝ := p.d / (1 - p.d) + μ

private theorem coeffA_pos {μ : ℝ} (hμ : 0 ≤ μ) : 0 < p.coeffA μ := by
  have := p.d_pos; have := p.d_lt_one
  unfold coeffA
  have : 0 < p.d / (1 - p.d) := div_pos p.d_pos (by linarith)
  linarith

private theorem one_sub_d_mul_coeffA (μ : ℝ) :
    (1 - p.d) * p.coeffA μ = p.d + μ * (1 - p.d) := by
  have := p.d_lt_one
  unfold coeffA; field_simp

private theorem endemicThreshold_eq (μ : ℝ) :
    p.endemicThreshold μ = p.b / p.β * p.coeffA μ := by
  have := p.d_lt_one; have := p.β_pos
  have h := p.one_sub_d_mul_coeffA μ
  unfold endemicThreshold infectedSurvival
  rw [show 1 - (1 - p.d) * (1 - μ) = p.d + μ * (1 - p.d) by ring, ← h]
  field_simp

-- The scalar equation of the endemic fixed points in `u = β I`.
private noncomputable def eqn (w μ u : ℝ) : ℝ :=
  p.b / p.β * (u / (1 - exp (-u))) * (p.coeffA μ + w * (1 - exp (-u))) -
    log (p.r * (p.coeffA μ + w * (1 - exp (-u))) /
      (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u)))))

private theorem eqn_strictMonoOn {w μ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ) :
    StrictMonoOn (p.eqn w μ) (Ioi 0) := by
  intro u hu v hv huv
  have hu' : 0 < u := hu
  have hv' : 0 < v := hv
  have hA := p.coeffA_pos hμ
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos
  have hbβ : 0 < p.b / p.β := div_pos p.b_pos p.β_pos
  have hyu := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu'))
  have hyv := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hv'))
  have hyuv : 1 - exp (-u) < 1 - exp (-v) := by
    have : exp (-v) < exp (-u) := exp_lt_exp.2 (by linarith)
    linarith
  have hyv1 := sub_lt_self (1 : ℝ) (exp_pos (-v))
  have hg := strictMonoOn_div_one_sub_exp_neg hu hv huv
  simp only at hg
  have hgu : 0 < u / (1 - exp (-u)) := div_pos hu' hyu
  -- the first term increases strictly
  have ht : p.b / p.β * (u / (1 - exp (-u))) * (p.coeffA μ + w * (1 - exp (-u))) <
      p.b / p.β * (v / (1 - exp (-v))) * (p.coeffA μ + w * (1 - exp (-v))) := by
    have h1 : 0 < p.coeffA μ + w * (1 - exp (-u)) := by positivity
    have h2 : p.coeffA μ + w * (1 - exp (-u)) ≤ p.coeffA μ + w * (1 - exp (-v)) := by nlinarith
    have h3 : u / (1 - exp (-u)) * (p.coeffA μ + w * (1 - exp (-u))) <
        v / (1 - exp (-v)) * (p.coeffA μ + w * (1 - exp (-v))) := by
      calc u / (1 - exp (-u)) * (p.coeffA μ + w * (1 - exp (-u)))
          < v / (1 - exp (-v)) * (p.coeffA μ + w * (1 - exp (-u))) :=
            mul_lt_mul_of_pos_right hg h1
        _ ≤ v / (1 - exp (-v)) * (p.coeffA μ + w * (1 - exp (-v))) :=
            mul_le_mul_of_nonneg_left h2 (div_pos hv' hyv).le
    rw [mul_assoc, mul_assoc]
    exact mul_lt_mul_of_pos_left h3 hbβ
  -- the logarithm does not increase
  have hl : log (p.r * (p.coeffA μ + w * (1 - exp (-v))) /
        (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-v))))) ≤
      log (p.r * (p.coeffA μ + w * (1 - exp (-u))) /
        (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u))))) := by
    have hA1 : w * p.d ≤ (1 - p.d) * p.coeffA μ := by
      rw [one_sub_d_mul_coeffA]; nlinarith
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have key : (p.coeffA μ + w * (1 - exp (-v))) * (p.d + (1 - p.d) * (1 - exp (-u))) ≤
        (p.coeffA μ + w * (1 - exp (-u))) * (p.d + (1 - p.d) * (1 - exp (-v))) := by
      nlinarith
    have hrA : 0 < p.r * p.coeffA μ := mul_pos hr hA
    nlinarith
  unfold eqn
  linarith

-- An endemic fixed point gives a root of the scalar equation, and determines `S` from `u = β I`.
private theorem IsEndemicFixedPoint.eqn_eq_zero {w μ : ℝ} {x : ℝ × ℝ} (hw0 : 0 ≤ w)
    (hμ : 0 ≤ μ) (h : p.IsEndemicFixedPoint w μ x) :
    x.1 = p.coeffA μ / p.β * (p.β * x.2 / (1 - exp (-(p.β * x.2)))) ∧
      p.eqn w μ (p.β * x.2) = 0 := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos; have hβ := p.β_pos
  have hb := p.b_pos
  have hA := p.coeffA_pos hμ
  have hI := h.2
  have hS := h.fst_pos hμ
  have hinf := h.infection
  have hrep := h.reproduction
  rw [← one_sub_d_mul_coeffA] at hinf hrep
  have hu0 : 0 < p.β * x.2 := by positivity
  have hy0 : 0 < 1 - exp (-(p.β * x.2)) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu0))
  have h2 : p.coeffA μ * x.2 = x.1 * (1 - exp (-(p.β * x.2))) := by
    have : (1 - p.d) * (p.coeffA μ * x.2) = (1 - p.d) * (x.1 * (1 - exp (-(p.β * x.2)))) := by
      linear_combination hinf
    exact mul_left_cancel₀ (by linarith) this
  have hSeq : x.1 = p.coeffA μ / p.β * (p.β * x.2 / (1 - exp (-(p.β * x.2)))) := by
    field_simp
    linear_combination -h2
  refine ⟨hSeq, ?_⟩
  set u := p.β * x.2 with hu
  set y := 1 - exp (-u) with hy
  have hNeq : x.1 + w * x.2 = u / (p.β * y) * (p.coeffA μ + w * y) := by
    rw [hSeq, hu]; field_simp
  have hM : p.d * x.1 + (1 - p.d) * p.coeffA μ * x.2 =
      u / (p.β * y) * (p.coeffA μ * (p.d + (1 - p.d) * y)) := by
    rw [hSeq, hu]; field_simp
  have hdy : 0 < p.d + (1 - p.d) * y := by nlinarith
  have hk : 0 < p.coeffA μ + w * y := by positivity
  have hc : 0 < u / (p.β * y) := by positivity
  have h1 : p.r * (p.coeffA μ + w * y) * exp (-(p.b * (x.1 + w * x.2))) =
      p.coeffA μ * (p.d + (1 - p.d) * y) := by
    have h0 : u / (p.β * y) * (p.r * (p.coeffA μ + w * y) * exp (-(p.b * (x.1 + w * x.2)))) =
        u / (p.β * y) * (p.coeffA μ * (p.d + (1 - p.d) * y)) := by
      rw [← hM, ← hrep, hNeq]; ring
    exact mul_left_cancel₀ hc.ne' h0
  have hexp : exp (-(p.b * (x.1 + w * x.2))) =
      (p.r * (p.coeffA μ + w * y) / (p.coeffA μ * (p.d + (1 - p.d) * y)))⁻¹ := by
    rw [inv_div, eq_div_iff (by positivity)]
    linear_combination h1
  have hbN : p.b * (x.1 + w * x.2) =
      log (p.r * (p.coeffA μ + w * y) / (p.coeffA μ * (p.d + (1 - p.d) * y))) := by
    rw [← neg_neg (p.b * (x.1 + w * x.2)), ← log_exp (-(p.b * (x.1 + w * x.2))), hexp, log_inv,
      neg_neg]
  unfold eqn
  rw [← hy, ← hbN, hNeq]
  field_simp
  ring

-- A positive root of the scalar equation gives an endemic fixed point.
private theorem isEndemicFixedPoint_of_eqn {w μ u : ℝ} (hw0 : 0 ≤ w) (hμ : 0 ≤ μ) (hu : 0 < u)
    (he : p.eqn w μ u = 0) :
    p.IsEndemicFixedPoint w μ (p.coeffA μ / p.β * (u / (1 - exp (-u))), u / p.β) := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos; have hβ := p.β_pos
  have hb := p.b_pos
  have hA := p.coeffA_pos hμ
  have hcA := p.one_sub_d_mul_coeffA μ
  set y := 1 - exp (-u) with hy
  have hy0 : 0 < y := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu))
  have hey : exp (-u) = 1 - y := by rw [hy]; ring
  have hβu : p.β * (u / p.β) = u := by field_simp
  have hdy : 0 < p.d + (1 - p.d) * y := by nlinarith
  have hk : 0 < p.coeffA μ + w * y := by positivity
  have hX : 0 < p.r * (p.coeffA μ + w * y) / (p.coeffA μ * (p.d + (1 - p.d) * y)) := by
    positivity
  have hNeq : p.coeffA μ / p.β * (u / y) + w * (u / p.β) =
      u / (p.β * y) * (p.coeffA μ + w * y) := by field_simp
  have hbN : p.b * (p.coeffA μ / p.β * (u / y) + w * (u / p.β)) =
      log (p.r * (p.coeffA μ + w * y) / (p.coeffA μ * (p.d + (1 - p.d) * y))) := by
    unfold eqn at he
    rw [← hy] at he
    rw [hNeq]
    have : p.b * (u / (p.β * y) * (p.coeffA μ + w * y)) =
        p.b / p.β * (u / y) * (p.coeffA μ + w * y) := by field_simp
    linarith
  have hexp : exp (-(p.b * (p.coeffA μ / p.β * (u / y) + w * (u / p.β)))) =
      p.coeffA μ * (p.d + (1 - p.d) * y) / (p.r * (p.coeffA μ + w * y)) := by
    rw [hbN, exp_neg, exp_log hX, inv_div]
  refine ⟨Prod.ext ?_ ?_, by simp only; positivity⟩
  · simp only [map]
    rw [hβu, hexp, hey, hNeq]
    field_simp
    ring
  · simp only [map]
    rw [hβu, ← hy]
    field_simp
    linear_combination hcA

private theorem eqn_continuousAt {w μ u : ℝ} (hw0 : 0 ≤ w) (hμ : 0 ≤ μ) (hu : 0 < u) :
    ContinuousAt (p.eqn w μ) u := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos
  have hA := p.coeffA_pos hμ
  have hy0 := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu))
  have hdy : 0 < p.d + (1 - p.d) * (1 - exp (-u)) := by nlinarith
  have hden : p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u))) ≠ 0 := by positivity
  have hX : p.r * (p.coeffA μ + w * (1 - exp (-u))) /
      (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u)))) ≠ 0 := by positivity
  have : ContinuousAt (fun v => p.eqn w μ v) u := by
    unfold eqn
    apply ContinuousAt.sub
    · fun_prop (disch := exact hy0.ne')
    · exact ContinuousAt.log (by fun_prop (disch := exact hden)) hX
  exact this

-- Below the threshold the scalar equation is negative near `0`.
private theorem exists_eqn_neg {w μ : ℝ} (hw0 : 0 ≤ w) (hμ : 0 ≤ μ)
    (h : p.endemicThreshold μ < log (p.r / p.d)) : ∃ u, 0 < u ∧ p.eqn w μ u < 0 := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos
  have hA := p.coeffA_pos hμ
  have hbβ : 0 < p.b / p.β := div_pos p.b_pos p.β_pos
  set Ψ : ℝ → ℝ := fun u => p.b / p.β * (1 + u) * (p.coeffA μ + w * u) -
    log (p.r / (p.d + (1 - p.d) * u)) with hΨ
  have hΨ0 : Ψ 0 < 0 := by
    simp only [hΨ, mul_zero, add_zero, mul_one]
    rw [endemicThreshold_eq] at h
    linarith
  have hcont : ContinuousAt Ψ 0 := by
    apply ContinuousAt.sub (by fun_prop)
    apply ContinuousAt.log
    · exact continuousAt_const.div (by fun_prop) (by simp only [mul_zero, add_zero]; exact hd.ne')
    · simp only [mul_zero, add_zero]; exact (div_pos hr hd).ne'
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), Ψ u < 0 ∧ 0 < u :=
    ((hcont.eventually (gt_mem_nhds hΨ0)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨u, hΨu, hu⟩ := hev.exists
  refine ⟨u, hu, lt_of_le_of_lt ?_ hΨu⟩
  have hy0 := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu))
  have hyu : 1 - exp (-u) < u := by linarith [one_sub_lt_exp_neg hu.ne']
  have hy1 := sub_lt_self (1 : ℝ) (exp_pos (-u))
  have hdy : 0 < p.d + (1 - p.d) * (1 - exp (-u)) := by nlinarith
  have h1 : u / (1 - exp (-u)) * (p.coeffA μ + w * (1 - exp (-u))) ≤
      (1 + u) * (p.coeffA μ + w * u) :=
    mul_le_mul (div_one_sub_exp_neg_le hu) (by nlinarith) (by positivity) (by linarith)
  have h2 : log (p.r / (p.d + (1 - p.d) * u)) ≤ log (p.r * (p.coeffA μ + w * (1 - exp (-u))) /
      (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u))))) := by
    apply log_le_log (div_pos hr (by nlinarith))
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    have h3 : p.d + (1 - p.d) * (1 - exp (-u)) ≤ p.d + (1 - p.d) * u := by nlinarith
    have h4 : 0 ≤ w * (1 - exp (-u)) * (p.d + (1 - p.d) * u) := by
      have : 0 < p.d + (1 - p.d) * u := by nlinarith
      positivity
    have : p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u))) ≤
        (p.coeffA μ + w * (1 - exp (-u))) * (p.d + (1 - p.d) * u) := by
      nlinarith [mul_le_mul_of_nonneg_left h3 hA.le]
    nlinarith
  unfold eqn
  simp only [hΨ]
  have := mul_le_mul_of_nonneg_left h1 hbβ.le
  rw [← mul_assoc, ← mul_assoc] at this
  linarith

-- The scalar equation is positive for large `u`.
private theorem exists_eqn_pos {w μ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ) (u₀ : ℝ) :
    ∃ u, u₀ < u ∧ 0 < u ∧ 0 < p.eqn w μ u := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hr := p.r_pos
  have hA := p.coeffA_pos hμ
  have hbβ : 0 < p.b / p.β := div_pos p.b_pos p.β_pos
  set L := log (p.r * (p.coeffA μ + 1) / (p.coeffA μ * p.d)) with hL
  set u := max (max u₀ 0) (L / (p.b / p.β * p.coeffA μ)) + 1 with huu
  have hu : 0 < u := by
    have := le_max_left (max u₀ 0) (L / (p.b / p.β * p.coeffA μ))
    have := le_max_right u₀ 0
    linarith
  have hu₀ : u₀ < u := by
    have := le_max_left (max u₀ 0) (L / (p.b / p.β * p.coeffA μ))
    have := le_max_left u₀ 0
    linarith
  have hLu : L < p.b / p.β * p.coeffA μ * u := by
    have h1 : L / (p.b / p.β * p.coeffA μ) < u := by
      have := le_max_right (max u₀ 0) (L / (p.b / p.β * p.coeffA μ))
      linarith
    rwa [div_lt_iff₀ (by positivity), mul_comm] at h1
  refine ⟨u, hu₀, hu, ?_⟩
  have hy0 := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hu))
  have hy1 := sub_lt_self (1 : ℝ) (exp_pos (-u))
  have hdy : 0 < p.d + (1 - p.d) * (1 - exp (-u)) := by nlinarith
  have h1 : p.coeffA μ * u ≤ u / (1 - exp (-u)) * (p.coeffA μ + w * (1 - exp (-u))) := by
    have h2 : u ≤ u / (1 - exp (-u)) := by
      rw [le_div_iff₀ hy0]; nlinarith
    have h3 : p.coeffA μ ≤ p.coeffA μ + w * (1 - exp (-u)) := by nlinarith
    nlinarith [mul_le_mul h2 h3 hA.le (div_pos hu hy0).le]
  have h2 : log (p.r * (p.coeffA μ + w * (1 - exp (-u))) /
      (p.coeffA μ * (p.d + (1 - p.d) * (1 - exp (-u))))) ≤ L := by
    apply log_le_log (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : p.coeffA μ + w * (1 - exp (-u)) ≤ p.coeffA μ + 1 := by nlinarith
    have h5 : p.d ≤ p.d + (1 - p.d) * (1 - exp (-u)) := by nlinarith
    have hrA : 0 < p.r * p.coeffA μ := mul_pos hr hA
    nlinarith [mul_le_mul h4 h5 hd.le (by positivity : (0 : ℝ) ≤ p.coeffA μ + 1)]
  unfold eqn
  have := mul_le_mul_of_nonneg_left h1 hbβ.le
  rw [← mul_assoc, ← mul_assoc] at this
  linarith

-- `C < b S` at an endemic fixed point.
private theorem IsEndemicFixedPoint.endemicThreshold_lt {w μ : ℝ} {x : ℝ × ℝ} (hμ : 0 ≤ μ)
    (h : p.IsEndemicFixedPoint w μ x) : p.endemicThreshold μ < p.b * x.1 := by
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hβ := p.β_pos; have hb := p.b_pos
  have hS := h.fst_pos hμ
  have hI := h.2
  have hinf := h.infection
  have hexp : 1 - exp (-(p.β * x.2)) < p.β * x.2 := by
    linarith [one_sub_lt_exp_neg (show p.β * x.2 ≠ 0 by positivity)]
  have hk : p.d + μ * (1 - p.d) < (1 - p.d) * p.β * x.1 := by
    have h1 : (p.d + μ * (1 - p.d)) * x.2 < (1 - p.d) * x.1 * (p.β * x.2) := by
      rw [hinf]; exact mul_lt_mul_of_pos_left hexp (by nlinarith)
    nlinarith
  unfold endemicThreshold infectedSurvival
  rw [div_lt_iff₀ (by nlinarith)]
  nlinarith

-- `C < ln (r / d)` at an endemic fixed point.
private theorem IsEndemicFixedPoint.endemicThreshold_lt_log {w μ : ℝ} {x : ℝ × ℝ} (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (hμ : 0 ≤ μ) (h : p.IsEndemicFixedPoint w μ x) :
    p.endemicThreshold μ < log (p.r / p.d) := by
  have h1 := h.endemicThreshold_lt hμ
  have h2 := h.effective_le_diseaseFreeLevel hw0 hw1 hμ
  have hb := p.b_pos
  rw [diseaseFreeLevel, le_div_iff₀ hb] at h2
  nlinarith [mul_nonneg (mul_nonneg hb.le hw0) h.2.le]

/-- **An endemic fixed point exists exactly below the threshold.** For $0 \le w \le 1$ and
$\mu \ge 0$, the system with disease has an endemic fixed point exactly when $d/r < e^{-C}$, where
$C = b(1 - \nu)/(\beta(1 - d))$ and $\nu = (1 - d)(1 - \mu)$ is the survival of infected hosts.
The fecundity reduction of infected hosts is $\tilde w = 1 - w$.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which states it for $\tilde w = 0$, and for $\tilde w > 0$ when $C \ge 3$, and credits [L. F.
Strube, S. Elgart and L. M. Childs, *Infection-induced increases to population size during cycles
in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5)
and Appendix B)][strube2024infection] (not read; unverified). -/
theorem exists_isEndemicFixedPoint_iff {w μ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ) :
    (∃ x, p.IsEndemicFixedPoint w μ x) ↔ p.d / p.r < exp (-p.endemicThreshold μ) := by
  have hiff : p.d / p.r < exp (-p.endemicThreshold μ) ↔ p.endemicThreshold μ < log (p.r / p.d) := by
    rw [← log_lt_iff_lt_exp (div_pos p.d_pos p.r_pos), ← neg_lt_neg_iff, ← log_inv, inv_div,
      neg_neg]
  rw [hiff]
  constructor
  · rintro ⟨x, h⟩
    exact h.endemicThreshold_lt_log hw0 hw1 hμ
  · intro h
    obtain ⟨u₁, hu₁, he₁⟩ := p.exists_eqn_neg hw0 hμ h
    obtain ⟨u₂, hu₁₂, -, he₂⟩ := p.exists_eqn_pos hw0 hw1 hμ u₁
    have hcont : ContinuousOn (p.eqn w μ) (Icc u₁ u₂) := fun v hv =>
      (p.eqn_continuousAt hw0 hμ (lt_of_lt_of_le hu₁ hv.1)).continuousWithinAt
    obtain ⟨u, hu, hroot⟩ := intermediate_value_Icc hu₁₂.le hcont ⟨he₁.le, he₂.le⟩
    exact ⟨_, p.isEndemicFixedPoint_of_eqn hw0 hμ (lt_of_lt_of_le hu₁ hu.1) hroot⟩

/-- **Uniqueness of the endemic fixed point.** For $0 \le w \le 1$ and $\mu \ge 0$, if
$d/r < e^{-C}$, where $C = b(1 - \nu)/(\beta(1 - d))$ and $\nu = (1 - d)(1 - \mu)$ is the survival
of infected hosts, the system with disease has exactly one endemic fixed point. The fecundity
reduction of infected hosts is $\tilde w = 1 - w$.

Source: Derived here from the repository page [Infection-induced hydra effect in a Ricker SI model](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/epidemiology/fractional-spatial-and-discrete-sir-type-models/hydra-effects-in-discrete-time-epidemic-models/infection-induced-hydra-effect-in-a-ricker-si-model.md),
which states it for $\tilde w = 0$, and for $\tilde w > 0$ when $C \ge 3$, and credits [L. F.
Strube, S. Elgart and L. M. Childs, *Infection-induced increases to population size during cycles
in a discrete-time epidemic model* (Sections 2–3 (Eqs. (1)–(7), Theorem 1, Lemmas 2–4, Theorem 5)
and Appendix B)][strube2024infection] (not read; unverified). -/
theorem existsUnique_isEndemicFixedPoint {w μ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ)
    (h : p.d / p.r < exp (-p.endemicThreshold μ)) : ∃! x, p.IsEndemicFixedPoint w μ x := by
  obtain ⟨x, hx⟩ := (p.exists_isEndemicFixedPoint_iff hw0 hw1 hμ).2 h
  refine ⟨x, hx, fun y hy => ?_⟩
  have hβ := p.β_pos
  obtain ⟨hx1, hx2⟩ := hx.eqn_eq_zero hw0 hμ
  obtain ⟨hy1, hy2⟩ := hy.eqn_eq_zero hw0 hμ
  have hu : p.β * y.2 = p.β * x.2 :=
    (p.eqn_strictMonoOn hw0 hw1 hμ).injOn (show 0 < p.β * y.2 from mul_pos hβ hy.2)
      (show 0 < p.β * x.2 from mul_pos hβ hx.2) (hy2.trans hx2.symm)
  have h2 : y.2 = x.2 := mul_left_cancel₀ hβ.ne' hu
  exact Prod.ext (by rw [hy1, hx1, h2]) h2

theorem not_isEndemicFixedPoint_of_log_lt {w μ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hμ : 0 ≤ μ)
    (hbound : log (p.r / p.d) < w * p.b * p.d / (p.β * (1 - p.d))) (x : ℝ × ℝ) :
    ¬ p.IsEndemicFixedPoint w μ x := by
  intro h
  have hC := (h.endemicThreshold_lt_log hw0 hw1 hμ).trans hbound
  have hd := p.d_pos; have hd1 := p.d_lt_one; have hβ := p.β_pos; have hb := p.b_pos
  have hden : 0 < p.β * (1 - p.d) := mul_pos hβ (by linarith)
  have hCeq : p.endemicThreshold μ = p.b * (p.d + μ * (1 - p.d)) / (p.β * (1 - p.d)) := by
    rw [endemicThreshold_eq_div, infectedSurvival_eq]; ring
  rw [hCeq, div_lt_div_iff_of_pos_right hden] at hC
  nlinarith [mul_nonneg (mul_nonneg hb.le hd.le) (sub_nonneg.2 hw1),
    mul_nonneg (mul_nonneg hb.le hμ) (sub_nonneg.2 hd1.le)]

end Params

end Domains.Biology.Epidemiology.RickerSIHydraEffect
