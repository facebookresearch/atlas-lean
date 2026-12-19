/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A pituitary integrate-and-fire model of HPA pulsatility

`IsTrajectory` relates hormone concentrations and a pituitary potential to a modulated
CRH input and a possibly finite sequence of firings. Time is in minutes. This specifies
model equations, not an initial-value problem: in particular, the delayed argument reads
`A` at negative times without prescribing a history.

## References

* ATLAS, *Integrate-and-fire model of HPA pulsatility* (`af_6f8d01b5d61a80a3aa075c81`),
  Definition and Expansion. The article credits [A. N. Churilov and J. G. Milton,
  *Modeling pulsativity in the hypothalamic–pituitary–adrenal hormonal axis*
  (Model, Eqs. (1)–(9)) (not read; unverified)][churilov2022pulsativity].
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Biology.Physiology.HPAIntegrateAndFire

/-- Positive constants for hormone clearance and coupling, potential decay, hypothalamic
stimulation, basal secretion and charging, synthesis delay, firing threshold, pulse shape
and the periodic CRH drive, together with cortisol feedback strictly decreasing on `[0, ∞)`.
`V₀` is a rate, not `V 0`. -/
structure Parameters where
  kc : ℝ
  kca : ℝ
  ka : ℝ
  kv : ℝ
  kah : ℝ
  kvh : ℝ
  A₀ : ℝ
  V₀ : ℝ
  τ : ℝ
  Δ : ℝ
  feedback : ℝ → ℝ
  ks : ℝ
  Tr : ℝ
  kr : ℝ
  rates_pos : 0 < kc ∧ 0 < kca ∧ 0 < ka ∧ 0 < kv
  stimulation_pos : 0 < kah ∧ 0 < kvh ∧ 0 < A₀ ∧ 0 < V₀
  delay_pos : 0 < τ
  threshold_pos : 0 < Δ
  feedback_decreasing : StrictAntiOn feedback (Ici 0)
  shape_pos : 0 < ks
  drive_pos : 0 < Tr ∧ 0 < kr

/-- The model's rational cortisol feedback with positive `F₀` and `hc`, evaluated at `c`.

Source: ATLAS, *Integrate-and-fire model of HPA pulsatility* (`af_6f8d01b5d61a80a3aa075c81`),
Definition. -/
def cortisolFeedback (F₀ hc : Ioi (0 : ℝ)) (c : ℝ) : ℝ :=
  F₀.val + 1 / (1 + c / hc.val)

/-- The rational feedback factor decreases strictly on the nonnegative concentration range. -/
theorem cortisolFeedback_strictAntiOn (F₀ hc : Ioi (0 : ℝ)) :
    StrictAntiOn (cortisolFeedback F₀ hc) (Ici 0) := by
  intro x hx y _ hxy
  have hpos : 0 < hc.val := hc.property
  exact add_lt_add_right (one_div_lt_one_div_of_lt
    (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hx hpos.le))
    (add_lt_add_right (div_lt_div_of_pos_right hxy hpos) 1)) F₀.val

/-- The cosine choice `0.55 - 0.45 * cos (2π / 1440 * (t - tc))` with phase shift `tc`
in minutes, one possible circadian modulator.

Source: ATLAS, *Integrate-and-fire model of HPA pulsatility* (`af_6f8d01b5d61a80a3aa075c81`),
Definition. -/
def simulatedCircadian (tc t : ℝ) : ℝ :=
  0.55 - 0.45 * Real.cos (2 * Real.pi / 1440 * (t - tc))

/-- **Integrate-and-fire model of HPA pulsatility.** On forward time, ACTH `A` and
cortisol `C` are continuous and nonnegative. The potential `V` lies in `[0, Δ]` and
starts below `Δ`. From `time 0 = some 0`, each next time is the first strictly later
hit of `Δ`, or `none` forever if there is no such hit. At a hit the value and left
limit are `Δ` and the right limit is zero. There is no initial reset.

The input `H` multiplies a nonnegative 1440-minute periodic `Hc` by the exponential
`exp (-kr * (t - n * Tr))` on each `[n * Tr, (n + 1) * Tr)`. The pulse shape `Fv` is
one fixed choice of `exp (-ks * v)` or `v * exp (-ks * v)`. Between firings, at `t > 0`,
`C' = -kc * C + kca * A(t - τ)`, `A' = -ka * A + (A₀ + kah * H) * Fₐ(C) * Fv(V)` and
`V' = -kv * V + (V₀ + kvh * H) * Fₐ(C)`, with `Fₐ = p.feedback` strictly decreasing
on nonnegative concentrations (in particular `cortisolFeedback F₀ hc`, the choice
`F₀ + 1 / (1 + C / hc)` for positive `F₀, hc`). At the start of a CRH period we take
the two input-dependent derivatives from the right, since the drive restarts there;
this does not permit a jump of `V` below threshold.

Source: ATLAS, *Integrate-and-fire model of HPA pulsatility* (`af_6f8d01b5d61a80a3aa075c81`),
Definition and Expansion, citing [A. N. Churilov and J. G. Milton,
*Modeling pulsativity in the hypothalamic–pituitary–adrenal hormonal axis*
(Model, Eqs. (1)–(9)) (not read; unverified)][churilov2022pulsativity]. -/
structure IsTrajectory (p : Parameters) (Hc H Fv A C V : ℝ → ℝ)
    (time : ℕ → Option ℝ) : Prop where
  circadian_nonneg : ∀ t, 0 ≤ Hc t
  circadian_period : Function.Periodic Hc 1440
  drive : ∀ (n : ℕ) (t : ℝ), t ∈ Ico (n * p.Tr) ((n + 1 : ℝ) * p.Tr) →
    H t = Real.exp (-p.kr * (t - n * p.Tr)) * Hc t
  shape : Fv = (fun v => Real.exp (-p.ks * v)) ∨ Fv = (fun v => v * Real.exp (-p.ks * v))
  state : ∀ t, 0 ≤ t → 0 ≤ A t ∧ 0 ≤ C t ∧ V t ∈ Icc 0 p.Δ
  initial : V 0 < p.Δ
  continuous_acth : ContinuousOn A (Ici 0)
  continuous_cortisol : ContinuousOn C (Ici 0)
  charging : ∀ t, 0 ≤ t → V t < p.Δ → ContinuousWithinAt V (Ici 0) t
  start : time 0 = some 0
  next : ∀ n, match time n, time (n + 1) with
    | some s, some t => IsLeast {u | s < u ∧ V u = p.Δ} t
    | some s, none => ∀ u, s < u → V u ≠ p.Δ
    | none, later => later = none
  reset : ∀ t, 0 < t → V t = p.Δ →
    Tendsto V (𝓝[<] t) (𝓝 p.Δ) ∧ Tendsto V (𝓝[>] t) (𝓝 0)
  cortisol : ∀ t, 0 < t → V t < p.Δ →
    HasDerivAt C (-p.kc * C t + p.kca * A (t - p.τ)) t
  pituitary : ∀ (n : ℕ) (t : ℝ), 0 < t → V t < p.Δ →
    t ∈ Ico (n * p.Tr) ((n + 1 : ℝ) * p.Tr) →
    HasDerivWithinAt A
      (-p.ka * A t + (p.A₀ + p.kah * H t) * p.feedback (C t) * Fv (V t)) (Ici (n * p.Tr)) t ∧
    HasDerivWithinAt V
      (-p.kv * V t + (p.V₀ + p.kvh * H t) * p.feedback (C t)) (Ici (n * p.Tr)) t

/-- Derived here: the hypothalamic input is nonnegative at every forward time,
including the left endpoint of each CRH period. -/
theorem IsTrajectory.input_nonneg {p : Parameters} {Hc H Fv A C V : ℝ → ℝ}
    {time : ℕ → Option ℝ} (h : IsTrajectory p Hc H Fv A C V time) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ H t := by
  have hT := p.drive_pos.1
  rw [h.drive ⌊t / p.Tr⌋₊ t ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht hT.le)),
    (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one _)⟩]
  exact mul_nonneg (Real.exp_pos _).le (h.circadian_nonneg t)

end Biology.Physiology.HPAIntegrateAndFire
