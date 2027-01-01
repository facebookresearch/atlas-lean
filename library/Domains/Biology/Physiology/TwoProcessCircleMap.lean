/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Circle map of the two-process model of sleep regulation

The thresholds, the sleep and wake pressures, the sleep map, the circle map and the periodic-orbit
predicate of the normalized two-process model of sleep regulation, and its down and up maps
`two_process_circle_map`: the first threshold hits strictly after each starting time.

## Implementation notes

The down map sends `t₀` to the infimum of the times `t > t₀` at which the sleep pressure started at
`t₀` on the upper threshold meets the lower threshold; the up map does the same for the wake
pressure started on the lower threshold and the upper threshold. At `t₀` the pressure and the
threshold it must meet differ by `H₀plus - H₀minus` in absolute value, so `t₀` is not a hit, and the
set of hits equals the set of hits in `[t₀, ∞)`, which is closed. It is nonempty by the
intermediate value theorem: by an explicit time the sleep pressure falls below `H₀minus - a`, the
least value of the lower threshold, and the wake pressure rises above `H₀plus + a`, the largest
value of the upper threshold. The infimum of a nonempty closed set bounded below belongs to it, so
it is the least hit.

The six helper definitions accept every real input. With Lean's convention that division by zero
gives zero, `sleepPressure` with `χs = 0` is the constant `threshold H₀plus a t₀`, and
`wakePressure` with `χw = 0` is the constant `threshold H₀minus a t₀`; `threshold`, `sleepMap`,
`circleMap` and `IsPeriodicOrbit` involve no division. The declarations keep the full names under
which they were stated as wanted definitions, so their pages stay linked (hence
`nolint defsWithUnderscore` on `two_process_circle_map`).
-/

@[expose] public section

namespace WantedExt.Biology.TwoProcessCircleMapWanted

/-- The threshold $H_0 + a \sin(2\pi t)$ at time `t`, with baseline `H₀`, circadian amplitude `a`
and circadian period one. -/
noncomputable def threshold (H₀ a t : ℝ) : ℝ :=
  H₀ + a * Real.sin (2 * Real.pi * t)

/-- Sleep pressure at time `t` in a sleep that starts at time `t₀` on the upper threshold
(baseline $H_0^+ =$ `H₀plus`, amplitude `a`, time constant `χs`):
$\mathrm{threshold}(H_0^+, a, t_0) \exp((t_0 - t) / \chi_s)$. For a time constant $\chi_s > 0$ it
tends to the sleep asymptote zero as `t` grows. -/
noncomputable def sleepPressure (χs a H₀plus t t₀ : ℝ) : ℝ :=
  threshold H₀plus a t₀ * Real.exp ((t₀ - t) / χs)

/-- Wake pressure at time `t` in a wake that starts at time `t₀` on the lower threshold
(baseline $H_0^- =$ `H₀minus`, amplitude `a`, time constant `χw`):
$1 - (1 - \mathrm{threshold}(H_0^-, a, t_0)) \exp((t_0 - t) / \chi_w)$. For a time constant
$\chi_w > 0$ it tends to the wake asymptote one as `t` grows. -/
noncomputable def wakePressure (χw a H₀minus t t₀ : ℝ) : ℝ :=
  1 - (1 - threshold H₀minus a t₀) * Real.exp ((t₀ - t) / χw)

/-- The next sleep onset follows the down map and then the up map. -/
def sleepMap (Td Tu : ℝ → ℝ) : ℝ → ℝ :=
  Tu ∘ Td

/-- The sleep map modulo one on the half-open interval representing $\mathbb{R} / \mathbb{Z}$. -/
noncomputable def circleMap (Td Tu : ℝ → ℝ) :
    Set.Ico (0 : ℝ) 1 → Set.Ico (0 : ℝ) 1 :=
  fun t₀ => ⟨Int.fract (sleepMap Td Tu t₀),
    Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- A periodic orbit has `p` sleeps in `q` days, with no earlier natural-number displacement. -/
def IsPeriodicOrbit (Td Tu : ℝ → ℝ) (p q : ℕ) (t₀ : ℝ) : Prop :=
  0 < p ∧ 0 < q ∧
    (sleepMap Td Tu)^[p] t₀ = t₀ + (q : ℝ) ∧
    ∀ j : ℕ, 1 ≤ j → j < p →
      (sleepMap Td Tu)^[j] t₀ - t₀ ∉ Set.range (fun n : ℕ => (n : ℝ))

-- The first hit after `t₀` of two continuous functions that differ at `t₀` and whose difference
-- changes sign weakly by `T ≥ t₀` is the infimum of their hits after `t₀`.
private theorem isLeast_sInf_first_hit {P Q : ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q)
    {t₀ T : ℝ} (hT : t₀ ≤ T) (h₀ : P t₀ ≠ Q t₀) (hsign : (P t₀ - Q t₀) * (P T - Q T) ≤ 0) :
    IsLeast {t : ℝ | t₀ < t ∧ P t = Q t} (sInf {t : ℝ | t₀ < t ∧ P t = Q t}) := by
  have hset : {t : ℝ | t₀ < t ∧ P t = Q t} = {t : ℝ | t₀ ≤ t ∧ P t = Q t} := by
    ext t
    refine ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 ?_, h.2⟩⟩
    rintro rfl
    exact h₀ h.2
  have hclosed : IsClosed {t : ℝ | t₀ ≤ t ∧ P t = Q t} :=
    (isClosed_le continuous_const continuous_id).inter (isClosed_eq hP hQ)
  have hbdd : BddBelow {t : ℝ | t₀ ≤ t ∧ P t = Q t} := ⟨t₀, fun t ht ↦ ht.1⟩
  have hf : ContinuousOn (fun t ↦ P t - Q t) (Set.Icc t₀ T) := (hP.sub hQ).continuousOn
  have hd : P t₀ - Q t₀ ≠ 0 := sub_ne_zero.2 h₀
  have hzero : (0 : ℝ) ∈ (fun t ↦ P t - Q t) '' Set.Icc t₀ T := by
    rcases hd.lt_or_gt with hneg | hpos
    · refine intermediate_value_Icc hT hf ⟨hneg.le, ?_⟩
      by_contra hc
      have := mul_pos_of_neg_of_neg hneg (lt_of_not_ge hc)
      linarith
    · refine intermediate_value_Icc' hT hf ⟨?_, hpos.le⟩
      by_contra hc
      have := mul_pos hpos (lt_of_not_ge hc)
      linarith
  obtain ⟨t, ht, hzt⟩ := hzero
  have hne : {t : ℝ | t₀ ≤ t ∧ P t = Q t}.Nonempty := ⟨t, ht.1, sub_eq_zero.1 hzt⟩
  rw [hset]
  exact ⟨hclosed.csInf_mem hne hbdd, fun t ht ↦ csInf_le hbdd ht⟩

-- With nonnegative amplitude the threshold stays within the amplitude of its baseline.
private theorem threshold_mem_Icc {a : ℝ} (ha : 0 ≤ a) (H₀ t : ℝ) :
    H₀ - a ≤ threshold H₀ a t ∧ threshold H₀ a t ≤ H₀ + a := by
  unfold threshold
  have h1 := Real.neg_one_le_sin (2 * Real.pi * t)
  have h2 := Real.sin_le_one (2 * Real.pi * t)
  constructor <;> nlinarith

-- The decay estimate behind the explicit hitting times.
private theorem mul_exp_neg_div_lt {c d : ℝ} (hd : 0 < d) :
    c * Real.exp (-(c / d)) < d := by
  have h : c / d < Real.exp (c / d) := (lt_add_one _).trans_le (Real.add_one_le_exp _)
  rw [div_lt_iff₀ hd] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
  linarith [mul_comm d (Real.exp (c / d))]

/-- **First hit of the lower threshold by the sleep pressure.** Let the sleep pressure's time
constant be $\chi_s > 0$, and let $0 \le a$ and $a < H_0^- < H_0^+$. For every starting time
$t_0$, the infimum of the times $t > t_0$ at which the sleep pressure started at $t_0$ on the upper
threshold equals the lower threshold $H_0^- + a \sin(2\pi t)$ is the least such time.

Source: derived here. -/
theorem isLeast_sInf_sleepPressure_eq_threshold {χs a H₀minus H₀plus : ℝ} (hχs : 0 < χs)
    (ha : 0 ≤ a) (hminus : a < H₀minus) (hgap : H₀minus < H₀plus) (t₀ : ℝ) :
    IsLeast {t : ℝ | t₀ < t ∧ sleepPressure χs a H₀plus t t₀ = threshold H₀minus a t}
      (sInf {t : ℝ | t₀ < t ∧ sleepPressure χs a H₀plus t t₀ = threshold H₀minus a t}) := by
  have hd : 0 < H₀minus - a := sub_pos.2 hminus
  have hc : 0 < threshold H₀plus a t₀ := by
    linarith [(threshold_mem_Icc ha H₀plus t₀).1]
  have hy : 0 < threshold H₀plus a t₀ / (H₀minus - a) := div_pos hc hd
  have hstart : sleepPressure χs a H₀plus t₀ t₀ = threshold H₀plus a t₀ := by
    simp [sleepPressure]
  have hend : sleepPressure χs a H₀plus (t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a))) t₀ <
      H₀minus - a := by
    have hexp : (t₀ - (t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a)))) / χs =
        -(threshold H₀plus a t₀ / (H₀minus - a)) := by
      rw [div_eq_iff hχs.ne']
      ring
    rw [sleepPressure, hexp]
    exact mul_exp_neg_div_lt hd
  refine isLeast_sInf_first_hit (P := fun t ↦ sleepPressure χs a H₀plus t t₀)
    (Q := threshold H₀minus a) (T := t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a)))
    ?_ ?_ ?_ ?_ ?_
  · unfold sleepPressure threshold
    fun_prop
  · unfold threshold
    fun_prop
  · nlinarith
  · show sleepPressure χs a H₀plus t₀ t₀ ≠ threshold H₀minus a t₀
    rw [hstart]
    unfold threshold
    intro h
    linarith
  · show (sleepPressure χs a H₀plus t₀ t₀ - threshold H₀minus a t₀) *
        (sleepPressure χs a H₀plus (t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a))) t₀ -
          threshold H₀minus a (t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a)))) ≤ 0
    have h1 : threshold H₀plus a t₀ - threshold H₀minus a t₀ = H₀plus - H₀minus := by
      unfold threshold
      ring
    have h2 := (threshold_mem_Icc ha H₀minus
      (t₀ + χs * (threshold H₀plus a t₀ / (H₀minus - a)))).1
    rw [hstart, h1]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

/-- **First hit of the upper threshold by the wake pressure.** Let the wake pressure's time
constant be $\chi_w > 0$, and let $0 \le a$ and $H_0^- < H_0^+ < 1 - a$. For every starting time
$t_0$, the infimum of the times $t > t_0$ at which the wake pressure started at $t_0$ on the lower
threshold equals the upper threshold $H_0^+ + a \sin(2\pi t)$ is the least such time.

Source: derived here. -/
theorem isLeast_sInf_wakePressure_eq_threshold {χw a H₀minus H₀plus : ℝ} (hχw : 0 < χw)
    (ha : 0 ≤ a) (hgap : H₀minus < H₀plus) (hplus : H₀plus < 1 - a) (t₀ : ℝ) :
    IsLeast {t : ℝ | t₀ < t ∧ wakePressure χw a H₀minus t t₀ = threshold H₀plus a t}
      (sInf {t : ℝ | t₀ < t ∧ wakePressure χw a H₀minus t t₀ = threshold H₀plus a t}) := by
  have he : 0 < 1 - (H₀plus + a) := by linarith
  have hg : 0 < 1 - threshold H₀minus a t₀ := by
    linarith [(threshold_mem_Icc ha H₀minus t₀).2]
  have hy : 0 < (1 - threshold H₀minus a t₀) / (1 - (H₀plus + a)) := div_pos hg he
  have hstart : wakePressure χw a H₀minus t₀ t₀ = threshold H₀minus a t₀ := by
    simp [wakePressure]
  have hend : H₀plus + a <
      wakePressure χw a H₀minus (t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a))))
        t₀ := by
    have hexp : (t₀ - (t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a))))) / χw =
        -((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a))) := by
      rw [div_eq_iff hχw.ne']
      ring
    rw [wakePressure, hexp]
    linarith [mul_exp_neg_div_lt (c := 1 - threshold H₀minus a t₀) he]
  refine isLeast_sInf_first_hit (P := fun t ↦ wakePressure χw a H₀minus t t₀)
    (Q := threshold H₀plus a)
    (T := t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a)))) ?_ ?_ ?_ ?_ ?_
  · unfold wakePressure threshold
    fun_prop
  · unfold threshold
    fun_prop
  · nlinarith
  · show wakePressure χw a H₀minus t₀ t₀ ≠ threshold H₀plus a t₀
    rw [hstart]
    unfold threshold
    intro h
    linarith
  · show (wakePressure χw a H₀minus t₀ t₀ - threshold H₀plus a t₀) *
        (wakePressure χw a H₀minus
            (t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a)))) t₀ -
          threshold H₀plus a (t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a))))) ≤ 0
    have h1 : threshold H₀minus a t₀ - threshold H₀plus a t₀ = H₀minus - H₀plus := by
      unfold threshold
      ring
    have h2 := (threshold_mem_Icc ha H₀plus
      (t₀ + χw * ((1 - threshold H₀minus a t₀) / (1 - (H₀plus + a))))).2
    rw [hstart, h1]
    nlinarith

/-- **Down and up maps of the two-process model of sleep regulation.**
The normalized two-process model has down and up maps selecting the first threshold
hits strictly after each starting time. Time has circadian period one, and sleep and wake
pressure have asymptotes zero and one. The thresholds are $H_0^{\pm} + a \sin(2\pi t)$ at time
$t$, for baselines $H_0^- =$ `H₀minus` and $H_0^+ =$ `H₀plus` and amplitude $a$, with positive
time constants, nonnegative amplitude (including zero), and $a < H_0^- < H_0^+ < 1 - a$. No
monotonicity or continuity of the maps is assumed.

Source: M. P. Bailey, G. Derks and A. C. Skeldon, "Circle maps with gaps: Understanding
the dynamics of the two-process model for sleep–wake regulation", European Journal of
Applied Mathematics 29(5) (2018), 845–868, Sections 2.1–2.2, equations (2.1)–(2.5),
https://doi.org/10.1017/s0956792518000190. -/
noncomputable def two_process_circle_map (χs χw a H₀minus H₀plus : ℝ)
    (hχs : 0 < χs) (hχw : 0 < χw) (ha : 0 ≤ a)
    (hminus : a < H₀minus) (hgap : H₀minus < H₀plus) (hplus : H₀plus < 1 - a) :
    {maps : (ℝ → ℝ) × (ℝ → ℝ) //
      (∀ t₀ : ℝ, IsLeast
        {t : ℝ | t₀ < t ∧ sleepPressure χs a H₀plus t t₀ = threshold H₀minus a t}
        (maps.1 t₀)) ∧
      (∀ t₀ : ℝ, IsLeast
        {t : ℝ | t₀ < t ∧ wakePressure χw a H₀minus t t₀ = threshold H₀plus a t}
        (maps.2 t₀))} :=
  ⟨(fun t₀ ↦ sInf {t : ℝ | t₀ < t ∧ sleepPressure χs a H₀plus t t₀ = threshold H₀minus a t},
      fun t₀ ↦ sInf {t : ℝ | t₀ < t ∧ wakePressure χw a H₀minus t t₀ = threshold H₀plus a t}),
    fun t₀ ↦ isLeast_sInf_sleepPressure_eq_threshold hχs ha hminus hgap t₀,
    fun t₀ ↦ isLeast_sInf_wakePressure_eq_threshold hχw ha hgap hplus t₀⟩

-- The definition keeps the full name under which it was stated as a wanted definition.
attribute [nolint defsWithUnderscore] two_process_circle_map

end WantedExt.Biology.TwoProcessCircleMapWanted
