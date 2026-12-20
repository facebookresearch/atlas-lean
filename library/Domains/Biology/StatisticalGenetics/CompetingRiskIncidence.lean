/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disease risk with death as a competing risk

An individual of age at least `τ` develops a disease with hazard `λ_α` and dies with hazard
`λ_death`; death precludes the disease. The probability of developing the disease by age `t` is
the cumulative incidence `∫_τ^t λ_α(u) S_β(u) du`, where `S_β(u) = exp(-∫_τ^u β)` with
`β = λ_α + λ_death`. For hazards that are constant on the intervals of a grid of ages, the
incidence has a closed form, interval by interval.

## Main results

* `Domains.Biology.StatisticalGenetics.CompetingRiskIncidence.diseaseRisk_piecewise_constant`:
  the closed form of the disease risk under piecewise-constant hazards.

## Conventions

* `lamA` and `lamD` are the disease and death hazards, as real functions of age.
* The grid is `c 0 = τ < c 1 < ⋯ < c N`; interval `j` is `(c j, c (j + 1)]`, where the hazards
  `lamA` and `lamA + lamD` take the values `α j` and `b j` (the page's $\alpha_{j+1}$ and
  $\beta_{j+1}$).
-/

@[expose] public section

open MeasureTheory Set intervalIntegral
open scoped Interval

namespace Domains.Biology.StatisticalGenetics.CompetingRiskIncidence

-- The probability `S_β(u) = exp(-∫_τ^u β)` of being alive and disease-free at age `u`, for the
-- disease hazard `lamA` and the death hazard `lamD`, with `β = lamA + lamD`.
@[nolint docBlame]
noncomputable def eventFree (lamA lamD : ℝ → ℝ) (τ u : ℝ) : ℝ :=
  Real.exp (-∫ s in τ..u, (lamA s + lamD s))

-- The disease risk `∫_a^t lamA(u) S_β(u) du` accrued over the ages from `a` to `t`.
@[nolint docBlame]
noncomputable def diseaseRisk (lamA lamD : ℝ → ℝ) (τ a t : ℝ) : ℝ :=
  ∫ u in a..t, lamA u * eventFree lamA lamD τ u

section PiecewiseConstant

variable {lamA lamD : ℝ → ℝ} {N : ℕ} {c α b : ℕ → ℝ}

-- On an interval of the grid, the all-cause hazard integrates to its constant value times the
-- elapsed age.
private theorem integral_hazard_piece
    (hB : ∀ j < N, ∀ u ∈ Ioc (c j) (c (j + 1)), lamA u + lamD u = b j)
    {j : ℕ} (hj : j < N) {t : ℝ} (ht : t ∈ Icc (c j) (c (j + 1))) :
    IntervalIntegrable (fun s => lamA s + lamD s) volume (c j) t ∧
      ∫ s in c j..t, (lamA s + lamD s) = b j * (t - c j) := by
  have hpt : ∀ s ∈ Ι (c j) t, (fun _ => b j) s = lamA s + lamD s := by
    intro s hs
    rw [uIoc_of_le ht.1] at hs
    exact (hB j hj s ⟨hs.1, hs.2.trans ht.2⟩).symm
  refine ⟨(intervalIntegrable_const (c := b j)).congr hpt, ?_⟩
  rw [← intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall hpt),
    intervalIntegral.integral_const, smul_eq_mul]
  ring

-- The all-cause hazard is integrable from `c 0` to every grid age `c k` with `k ≤ N`.
private theorem intervalIntegrable_hazard (hc : ∀ j < N, c j < c (j + 1))
    (hB : ∀ j < N, ∀ u ∈ Ioc (c j) (c (j + 1)), lamA u + lamD u = b j) :
    ∀ k ≤ N, IntervalIntegrable (fun s => lamA s + lamD s) volume (c 0) (c k) := by
  intro k hk
  induction k with
  | zero => exact IntervalIntegrable.refl
  | succ k ih =>
    exact (ih (by omega)).trans (integral_hazard_piece hB (by omega)
      ⟨(hc k (by omega)).le, le_rfl⟩).1

-- On an interval of the grid, event-free survival decays exponentially at the constant rate.
private theorem eventFree_piece (hc : ∀ j < N, c j < c (j + 1))
    (hB : ∀ j < N, ∀ u ∈ Ioc (c j) (c (j + 1)), lamA u + lamD u = b j)
    {j : ℕ} (hj : j < N) {u : ℝ} (hu : u ∈ Icc (c j) (c (j + 1))) :
    eventFree lamA lamD (c 0) u =
      eventFree lamA lamD (c 0) (c j) * Real.exp (-(b j * (u - c j))) := by
  obtain ⟨hint, hval⟩ := integral_hazard_piece hB hj hu
  rw [eventFree, eventFree, ← integral_add_adjacent_intervals
    (intervalIntegrable_hazard hc hB j hj.le) hint, hval, ← Real.exp_add]
  ring_nf

/-- **Disease risk with death as a competing risk.** Let an individual have disease hazard
$\lambda_\alpha(t)$ and death hazard $\lambda_{\mathrm{death}}(t)$ for $t \ge \tau$. Death
precludes the disease, so the probability of developing the disease by age $t$ is the cumulative
incidence

$$P(\text{disease by } t) = \int_\tau^t \lambda_\alpha(u)\,S_\beta(u)\,du, \qquad
S_\beta(u) = \exp\Bigl(-\int_\tau^u \beta(s)\,ds\Bigr), \quad
\beta = \lambda_\alpha + \lambda_{\mathrm{death}},$$

where $S_\beta(u)$ is the probability of being alive and disease-free at age $u$. Let
$\tau = c_0 < c_1 < \dots < c_N$ be a grid on whose intervals $(c_{j-1}, c_j]$ the hazards
$\lambda_\alpha$ and $\beta$ are constant, equal to $\alpha_j$ and $\beta_j > 0$. Then, for
$1 \le j \le N$ and $t \in (c_{j-1}, c_j]$,

$$\int_{c_{j-1}}^t \lambda_\alpha(u)\,S_\beta(u)\,du =
\frac{\alpha_j}{\beta_j}\bigl(S_\beta(c_{j-1}) - S_\beta(t)\bigr),$$

$S_\beta(c_j) = S_\beta(c_{j-1})\,e^{-\beta_j(c_j - c_{j-1})}$, and for $0 \le k \le N$ the risk
by $c_k$ is $\sum_{j \le k} (\alpha_j/\beta_j)\bigl(S_\beta(c_{j-1}) - S_\beta(c_j)\bigr)$.

The encoding of the hazards as real functions of age and of the risk as an interval integral is
introduced here.

Source: as stated on the repository page [Disease risk with death as a competing risk](https://github.com/facebookresearch/atlas-lean/blob/e6512cab6298f3711bd58196aaa983ef19bb701a/graph/roadmap/Biology/statistical-genetics/family-based-and-pedigree-methods/risch-recurrence-risk-ratios-for-multilocus-trai/family-history-risk-with-competing-risks/disease-risk-with-death-as-a-competing-risk.md),
which credits [G. Nuel, A. Lefebvre and O. Bouaziz, *Computing individual risks based on family
history in genetic disease in the presence of competing risks* (Section 2.3, Lemma 3
(Equation (12)) and the step-by-step computation that follows it)][nuel2017computing] (not read;
unverified). -/
theorem diseaseRisk_piecewise_constant (hc : ∀ j < N, c j < c (j + 1))
    (hb : ∀ j < N, 0 < b j)
    (hA : ∀ j < N, ∀ u ∈ Ioc (c j) (c (j + 1)), lamA u = α j)
    (hB : ∀ j < N, ∀ u ∈ Ioc (c j) (c (j + 1)), lamA u + lamD u = b j) :
    (∀ j < N, ∀ t ∈ Ioc (c j) (c (j + 1)),
      diseaseRisk lamA lamD (c 0) (c j) t =
        α j / b j * (eventFree lamA lamD (c 0) (c j) - eventFree lamA lamD (c 0) t)) ∧
    (∀ j < N, eventFree lamA lamD (c 0) (c (j + 1)) =
      eventFree lamA lamD (c 0) (c j) * Real.exp (-(b j * (c (j + 1) - c j)))) ∧
    (∀ k ≤ N, diseaseRisk lamA lamD (c 0) (c 0) (c k) =
      ∑ j ∈ Finset.range k, α j / b j *
        (eventFree lamA lamD (c 0) (c j) - eventFree lamA lamD (c 0) (c (j + 1)))) := by
  -- On interval `j`, the integrand agrees almost everywhere with an explicit exponential.
  have hpt : ∀ j < N, ∀ t ∈ Ioc (c j) (c (j + 1)), ∀ u ∈ Ι (c j) t,
      lamA u * eventFree lamA lamD (c 0) u =
        α j * eventFree lamA lamD (c 0) (c j) * Real.exp (-b j * u + b j * c j) := by
    intro j hj t ht u hu
    rw [uIoc_of_le ht.1.le] at hu
    have hu' : u ∈ Ioc (c j) (c (j + 1)) := ⟨hu.1, hu.2.trans ht.2⟩
    rw [hA j hj u hu', eventFree_piece hc hB hj ⟨hu'.1.le, hu'.2⟩]
    ring_nf
  have piece : ∀ j < N, ∀ t ∈ Ioc (c j) (c (j + 1)),
      diseaseRisk lamA lamD (c 0) (c j) t =
        α j / b j * (eventFree lamA lamD (c 0) (c j) - eventFree lamA lamD (c 0) t) := by
    intro j hj t ht
    have hbj : b j ≠ 0 := (hb j hj).ne'
    rw [diseaseRisk,
      intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (hpt j hj t ht)),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun x => Real.exp x) (neg_ne_zero.2 hbj),
      integral_exp, eventFree_piece hc hB hj ⟨ht.1.le, ht.2⟩]
    have e1 : -b j * c j + b j * c j = 0 := by ring
    have e2 : -b j * t + b j * c j = -(b j * (t - c j)) := by ring
    rw [e1, e2, Real.exp_zero, smul_eq_mul]
    field_simp
    ring
  refine ⟨piece, fun j hj => eventFree_piece hc hB hj ⟨(hc j hj).le, le_rfl⟩, fun k hk => ?_⟩
  rw [diseaseRisk, ← intervalIntegral.sum_integral_adjacent_intervals]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := by have := Finset.mem_range.1 hj; omega
    exact piece j hjN (c (j + 1)) ⟨hc j hjN, le_rfl⟩
  · intro j hj
    have hjN : j < N := by omega
    have hcont : Continuous fun u : ℝ =>
        α j * eventFree lamA lamD (c 0) (c j) * Real.exp (-b j * u + b j * c j) := by
      fun_prop
    exact (hcont.intervalIntegrable _ _).congr fun u hu =>
      (hpt j hjN (c (j + 1)) ⟨hc j hjN, le_rfl⟩ u hu).symm

end PiecewiseConstant

end Domains.Biology.StatisticalGenetics.CompetingRiskIncidence
