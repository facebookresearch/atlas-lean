/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Order.Basic
import MathlibExt.Analysis.ODE.BarrierDissipation
import MathlibExt.Analysis.ODE.ComparisonBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Finite-time prey extinction and refuge rescue under a generalized Holling response

Antwi-Fordjour, Parshad and Beauregard's predator–prey model: prey `x₁` and predator `x₂`
densities satisfy

  `x₁' = a₁ x₁ - b₁ x₁² - w₀ (r x₁ / (r x₁ + d)) ^ m₁ x₂ ^ m₂`,
  `x₂' = -a₂ x₂ + w₁ (r x₁ / (r x₁ + d)) ^ m₁ x₂ ^ m₂`,

with positive constants `a₁, b₁, a₂, w₀, w₁, d`, a feeding exponent `0 < m₁ ≤ 1` and a
mutual-interference exponent `0 < m₂ ≤ 1` (`Params.Admissible`). The refuge level `r ∈ [0, 1]`
is the fraction of prey exposed to predators: `r = 1` is the model without refuge and `r = 0`
protects all prey.

## Main definitions

* `Params`, `Params.Admissible`: the constants and the standing assumptions.
* `Params.response`: the functional response `(r x / (r x + d)) ^ m₁` at refuge level `r`.
* `Params.preyRate`, `Params.predatorRate`: the two right-hand sides, with refuge level `r`.
* `Params.IsPositiveSolution r T x₁ x₂`: on `[0, T)` both densities are positive and satisfy
  the system.

## Main results

The results assume `Params.Admissible`.

* `Params.nonneg_equilibria`: `(0, 0)` and `(a₁ / b₁, 0)` are equilibria of the model without
  refuge, and every other nonnegative equilibrium is interior with
  `x₂ = w₁ / (w₀ a₂) · (a₁ x₁ - b₁ x₁²)`.
* `Params.finite_time_prey_extinction` (Theorem 4.1): for `m₁ < 1`, if
  `x₁(0) ^ (1 - m₁) (x₁(0) + d) ^ m₁ ≤ w₀ / a₁`, there are a time `T** > 0`, a threshold `X₂` and
  a bound `ℓ` with `ℓ(t) → 0` as `t → T**` such that every positive solution of the model without
  refuge with that `x₁(0)` and `x₂(0) ≥ X₂` lives on an interval `[0, T)` with `T ≤ T**` and has
  `x₁(t) ≤ ℓ(t)`.
* `Params.eventually_extinction_condition`: every small enough `x₁(0) > 0` satisfies that
  condition.
* `Params.extinction_condition_iff`: with `u₀ = 1 / x₁(0)`, the condition reads
  `a₁ u₀ (1 + d u₀) ^ m₁ ≤ w₀ u₀²`.
* `Params.prey_lower_bound_of_m₁_eq_one`: for `m₁ = 1`, along a positive solution of the model
  without refuge with `x₁ ≤ K₁` and `x₂ ≤ K₂`, `x₁(t) ≥ x₁(0) e^{-C t}` for a constant `C`
  depending only on the parameters, `K₁` and `K₂`.
* `Params.refuge_prevents_finite_time_extinction` (Theorem 5.1): for `0 < x₁(0) < a₁ / b₁` and
  a predator bound `K₂ > 0`, there is `r* > 0` such that for `0 ≤ r < r*` every positive
  solution of the refuge model with that `x₁(0)` and `x₂ ≤ K₂` has `x₁(t) ≥ x₁(0)` for all `t`.
* `Params.weighted_sum_le`, `Params.limsup_prey_le`: every positive solution has
  `w₁ x₁ + w₀ x₂` bounded in terms of its initial value and the parameters, and at every refuge
  level `r ≥ 0` a positive solution on `[0, ∞)` eventually has `x₁ ≤ a₁ / b₁ + ε` for every
  `ε > 0` and `limsup_{t → ∞} x₁(t) ≤ a₁ / b₁`.

## Implementation notes

Powers with real exponents are `Real.rpow`; along positive solutions every base is positive. The
vector field is not Lipschitz at `x₁ = 0` when `m₁ < 1`, so the results concern every solution
rather than a unique one, and the existence of solutions is not stated. Theorem 4.1's conclusion
"`x₁(t) → 0` as `t → T**`" is stated as the bound `T ≤ T**` on the lifespan of every positive
solution together with `x₁ ≤ ℓ`, where `ℓ` tends to `0` at `T**`, and Theorem 5.1's conclusion
that the prey does not go extinct in finite time as the lower bound `x₁ ≥ x₁(0)`. Positivity is
part of `IsPositiveSolution`, so the source's Lemma 2.1 is not stated, and neither is the
dissipativity of its Lemma 2.3 beyond the bound on `limsup x₁`.

## References

* [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
  with generalized Holling type functional response and mutual interference* (Section 2, (3),
  Table 1, Lemmas 2.2–2.3; Section 3; Section 4, (25) and Theorem 4.1; Section 5, (27),
  Theorem 5.1 and (33))][antwifordjour2020dynamics].
-/

public section

open Filter Set Topology

namespace Domains.Biology.Ecology.GeneralizedHollingInterference

/-- **Parameters of the predator–prey model with generalized Holling response and mutual
interference.** No sign constraints are built in; `Params.Admissible` collects the standing ones.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 2, (3) and
Table 1)][antwifordjour2020dynamics]. -/
structure Params where
  /-- Prey growth rate `a₁`. -/
  a₁ : ℝ
  /-- Prey self-limitation rate `b₁`. -/
  b₁ : ℝ
  /-- Predator death rate `a₂`. -/
  a₂ : ℝ
  /-- Predation rate `w₀`. -/
  w₀ : ℝ
  /-- Conversion rate `w₁`. -/
  w₁ : ℝ
  /-- Half-saturation constant `d`. -/
  d : ℝ
  /-- Feeding exponent `m₁`. -/
  m₁ : ℝ
  /-- Mutual-interference exponent `m₂`. -/
  m₂ : ℝ

namespace Params

variable (P : Params)

/-- **Standing assumptions.** The constants `a₁, b₁, a₂, w₀, w₁, d` are positive and the exponents
satisfy `0 < m₁ ≤ 1` and `0 < m₂ ≤ 1`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 2, after (1) and
(2), and Table 1)][antwifordjour2020dynamics]. -/
structure Admissible : Prop where
  a₁_pos : 0 < P.a₁
  b₁_pos : 0 < P.b₁
  a₂_pos : 0 < P.a₂
  w₀_pos : 0 < P.w₀
  w₁_pos : 0 < P.w₁
  d_pos : 0 < P.d
  m₁_pos : 0 < P.m₁
  m₁_le_one : P.m₁ ≤ 1
  m₂_pos : 0 < P.m₂
  m₂_le_one : P.m₂ ≤ 1

/-- **Functional response with a refuge.** At refuge level `r` and prey density `x`, the response is
`(r x / (r x + d)) ^ m₁`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* ((2) and
(27))][antwifordjour2020dynamics]. -/
noncomputable def response (r x : ℝ) : ℝ := (r * x / (r * x + P.d)) ^ P.m₁

/-- **Prey rate.** `a₁ x₁ - b₁ x₁² - w₀ (r x₁ / (r x₁ + d)) ^ m₁ x₂ ^ m₂`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* ((3) and
(27))][antwifordjour2020dynamics]. -/
noncomputable def preyRate (r x₁ x₂ : ℝ) : ℝ :=
  P.a₁ * x₁ - P.b₁ * x₁ ^ 2 - P.w₀ * P.response r x₁ * x₂ ^ P.m₂

/-- **Predator rate.** `-a₂ x₂ + w₁ (r x₁ / (r x₁ + d)) ^ m₁ x₂ ^ m₂`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* ((3) and
(27))][antwifordjour2020dynamics]. -/
noncomputable def predatorRate (r x₁ x₂ : ℝ) : ℝ :=
  -(P.a₂ * x₂) + P.w₁ * P.response r x₁ * x₂ ^ P.m₂

/-- **Positive solution on `[0, T)`.** At every `t ∈ [0, T)` both densities are positive and have
the derivatives given by the model with refuge level `r`. The derivatives are two-sided, also at
`t = 0`.

Source: introduced here, for the solutions of systems (3) and (27) of [K. Antwi-Fordjour, R. D.
Parshad and M. A. Beauregard, *Dynamics of a predator-prey model with generalized Holling type
functional response and mutual interference* (Section 2, (3) and Lemmas 2.1–2.2; Section 5,
(27))][antwifordjour2020dynamics], which are considered there from positive initial data. -/
def IsPositiveSolution (r T : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, 0 < x₁ t ∧ 0 < x₂ t ∧ HasDerivAt x₁ (P.preyRate r (x₁ t) (x₂ t)) t ∧
    HasDerivAt x₂ (P.predatorRate r (x₁ t) (x₂ t)) t

-- Unfolds `response`.
theorem response_def (r x : ℝ) : P.response r x = (r * x / (r * x + P.d)) ^ P.m₁ := by
  rw [response]

-- Unfolds `preyRate`.
theorem preyRate_def (r x₁ x₂ : ℝ) :
    P.preyRate r x₁ x₂ = P.a₁ * x₁ - P.b₁ * x₁ ^ 2 - P.w₀ * P.response r x₁ * x₂ ^ P.m₂ := by
  rw [preyRate]

-- Unfolds `predatorRate`.
theorem predatorRate_def (r x₁ x₂ : ℝ) :
    P.predatorRate r x₁ x₂ = -(P.a₂ * x₂) + P.w₁ * P.response r x₁ * x₂ ^ P.m₂ := by
  rw [predatorRate]

-- Unfolds `IsPositiveSolution`.
theorem isPositiveSolution_iff (r T : ℝ) (x₁ x₂ : ℝ → ℝ) :
    P.IsPositiveSolution r T x₁ x₂ ↔ ∀ t ∈ Ico 0 T, 0 < x₁ t ∧ 0 < x₂ t ∧
      HasDerivAt x₁ (P.preyRate r (x₁ t) (x₂ t)) t ∧
      HasDerivAt x₂ (P.predatorRate r (x₁ t) (x₂ t)) t :=
  Iff.rfl

/-- **Equilibria.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and exponents `0 < m₁ ≤ 1`,
`0 < m₂ ≤ 1`, `E₀ = (0, 0)` and `E₁ = (a₁ / b₁, 0)` are zeros of the model without refuge, and every
other zero `(x₁, x₂)` with `x₁, x₂ ≥ 0` is interior, with `x₂ = w₁ / (w₀ a₂) · (a₁ x₁ - b₁ x₁²)`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference*
(Section 3)][antwifordjour2020dynamics]. -/
theorem nonneg_equilibria (hP : P.Admissible) :
    (P.preyRate 1 0 0 = 0 ∧ P.predatorRate 1 0 0 = 0) ∧
    (P.preyRate 1 (P.a₁ / P.b₁) 0 = 0 ∧ P.predatorRate 1 (P.a₁ / P.b₁) 0 = 0) ∧
    ∀ ⦃x₁ x₂ : ℝ⦄, 0 ≤ x₁ → 0 ≤ x₂ → P.preyRate 1 x₁ x₂ = 0 → P.predatorRate 1 x₁ x₂ = 0 →
      (x₁ = 0 ∧ x₂ = 0) ∨ (x₁ = P.a₁ / P.b₁ ∧ x₂ = 0) ∨
        (0 < x₁ ∧ 0 < x₂ ∧ x₂ = P.w₁ / (P.w₀ * P.a₂) * (P.a₁ * x₁ - P.b₁ * x₁ ^ 2)) := by
  obtain ⟨ha₁, hb₁, ha₂, hw₀, hw₁, hd, hm₁0, -, hm₂0, -⟩ := hP
  have hz₂ : (0 : ℝ) ^ P.m₂ = 0 := Real.zero_rpow hm₂0.ne'
  have hz₁ : (0 : ℝ) ^ P.m₁ = 0 := Real.zero_rpow hm₁0.ne'
  refine ⟨⟨by simp [preyRate, hz₂], by simp [predatorRate, hz₂]⟩,
    ⟨?_, by simp [predatorRate, hz₂]⟩, ?_⟩
  · simp only [preyRate, hz₂, mul_zero, sub_zero]
    field_simp
    ring
  intro x₁ x₂ h₁ h₂ hprey hpred
  simp only [preyRate, predatorRate, response, one_mul] at hprey hpred
  rcases h₁.eq_or_lt with h₁0 | h₁0
  · subst h₁0
    simp only [zero_add, zero_div, hz₁, mul_zero, zero_mul, add_zero, neg_eq_zero] at hpred
    exact Or.inl ⟨rfl, (mul_eq_zero.1 hpred).resolve_left ha₂.ne'⟩
  rcases h₂.eq_or_lt with h₂0 | h₂0
  · subst h₂0
    simp only [hz₂, mul_zero, sub_zero] at hprey
    refine Or.inr (Or.inl ⟨?_, rfl⟩)
    have : P.a₁ - P.b₁ * x₁ = 0 := by
      have h : x₁ * (P.a₁ - P.b₁ * x₁) = 0 := by rw [← hprey]; ring
      exact (mul_eq_zero.1 h).resolve_left h₁0.ne'
    field_simp
    linarith
  refine Or.inr (Or.inr ⟨h₁0, h₂0, ?_⟩)
  set F := (x₁ / (x₁ + P.d)) ^ P.m₁ * x₂ ^ P.m₂
  have hF₁ : P.w₁ * F = P.a₂ * x₂ := by simp only [F]; linarith
  have hF₀ : P.w₀ * F = P.a₁ * x₁ - P.b₁ * x₁ ^ 2 := by simp only [F]; linarith
  rw [← hF₀, div_mul_eq_mul_div, eq_div_iff (mul_pos hw₀ ha₂).ne']
  linear_combination -P.w₀ * hF₁

/-- The functional response is nonnegative at nonnegative refuge level and prey density. -/
private theorem response_nonneg (hP : P.Admissible) {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    0 ≤ P.response r x :=
  Real.rpow_nonneg (div_nonneg (mul_nonneg hr hx) (add_nonneg (mul_nonneg hr hx) hP.d_pos.le)) _

/-- **Boundedness.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and exponents `0 < m₁ ≤ 1`,
`0 < m₂ ≤ 1`, at every refuge level `r`, every positive solution on `[0, T)` has
`w₁ x₁(t) + w₀ x₂(t) ≤ max (w₁ x₁(0) + w₀ x₂(0)) (w₁ (a₁ + a₂)² / (4 a₂ b₁) + 1)` for every
`t ∈ [0, T)`; the bound does not depend on `T`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 2.1.1,
Lemma 2.2)][antwifordjour2020dynamics], for the model without refuge; its proof there assumes
`w₀ ≥ w₁`, which is not assumed here. -/
theorem weighted_sum_le (hP : P.Admissible) {r T : ℝ} {x₁ x₂ : ℝ → ℝ}
    (hsol : P.IsPositiveSolution r T x₁ x₂) :
    ∀ t ∈ Ico 0 T, P.w₁ * x₁ t + P.w₀ * x₂ t ≤
      max (P.w₁ * x₁ 0 + P.w₀ * x₂ 0) (P.w₁ * (P.a₁ + P.a₂) ^ 2 / (4 * P.a₂ * P.b₁) + 1) := by
  obtain ⟨-, hb₁, ha₂, -, hw₁, -, -, -, -, -⟩ := hP
  set M := P.w₁ * (P.a₁ + P.a₂) ^ 2 / (4 * P.a₂ * P.b₁) with hM
  set L := max (P.w₁ * x₁ 0 + P.w₀ * x₂ 0) (M + 1)
  intro t ht
  have := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
    (f := fun s => P.w₁ * x₁ s + P.w₀ * x₂ s)
    (f' := fun s => P.w₁ * P.preyRate r (x₁ s) (x₂ s) + P.w₀ * P.predatorRate r (x₁ s) (x₂ s))
    (B := fun _ => L) (B' := fun _ => 0)
    (fun s hs => ((hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.1.const_mul _).add
      ((hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.2.const_mul _))
    (fun s _ => hasDerivAt_const s L) (le_max_left _ _) (fun s hs hfs => ?_)
  · exact this t ⟨ht.1, le_rfl⟩
  · obtain ⟨h1, -, -, -⟩ := hsol s ⟨hs.1, hs.2.trans ht.2⟩
    have hfs' : P.w₁ * x₁ s + P.w₀ * x₂ s = L := hfs
    change P.w₁ * P.preyRate r (x₁ s) (x₂ s) + P.w₀ * P.predatorRate r (x₁ s) (x₂ s) < 0
    have hsum : P.w₁ * P.preyRate r (x₁ s) (x₂ s) + P.w₀ * P.predatorRate r (x₁ s) (x₂ s) =
        -(P.a₂ * (P.w₁ * x₁ s + P.w₀ * x₂ s)) +
          P.w₁ * ((P.a₁ + P.a₂) * x₁ s - P.b₁ * x₁ s ^ 2) := by
      rw [preyRate_def, predatorRate_def]; ring
    have hquad : P.w₁ * ((P.a₁ + P.a₂) * x₁ s - P.b₁ * x₁ s ^ 2) ≤ P.a₂ * M := by
      have hsq : (P.a₁ + P.a₂) * x₁ s - P.b₁ * x₁ s ^ 2 ≤ (P.a₁ + P.a₂) ^ 2 / (4 * P.b₁) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (2 * P.b₁ * x₁ s - (P.a₁ + P.a₂))]
      calc P.w₁ * ((P.a₁ + P.a₂) * x₁ s - P.b₁ * x₁ s ^ 2)
          ≤ P.w₁ * ((P.a₁ + P.a₂) ^ 2 / (4 * P.b₁)) := mul_le_mul_of_nonneg_left hsq hw₁.le
        _ = P.a₂ * M := by rw [hM]; field_simp
    have hL : M + 1 ≤ L := le_max_right _ _
    rw [hsum, hfs']
    nlinarith

/-- **The prey's limit superior.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and exponents
`0 < m₁ ≤ 1`, `0 < m₂ ≤ 1`, at every refuge level `r ≥ 0`, a positive solution on `[0, ∞)` has, for
every `ε > 0`, `x₁(t) ≤ a₁ / b₁ + ε` for all large `t`, and `limsup_{t → ∞} x₁(t) ≤ a₁ / b₁`.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 2.1.2, proof of
Lemma 2.3, (5) and (6))][antwifordjour2020dynamics], for the model without refuge. -/
theorem limsup_prey_le (hP : P.Admissible) {r : ℝ} (hr : 0 ≤ r) {x₁ x₂ : ℝ → ℝ}
    (hsol : ∀ T, P.IsPositiveSolution r T x₁ x₂) :
    (∀ ε > 0, ∀ᶠ t in atTop, x₁ t ≤ P.a₁ / P.b₁ + ε) ∧ limsup x₁ atTop ≤ P.a₁ / P.b₁ := by
  have hb₁ := hP.b₁_pos
  have hpt : ∀ t, 0 ≤ t → 0 < x₁ t ∧ 0 < x₂ t ∧
      HasDerivAt x₁ (P.preyRate r (x₁ t) (x₂ t)) t :=
    fun t ht => let h := hsol (t + 1) t ⟨ht, by linarith⟩; ⟨h.1, h.2.1, h.2.2.1⟩
  have hev : ∀ ε > 0, ∀ᶠ t in atTop, x₁ t ≤ P.a₁ / P.b₁ + ε := by
    intro ε hε
    have hL : 0 < P.a₁ / P.b₁ + ε := by have := hP.a₁_pos; positivity
    refine MathlibExt.Analysis.ODE.BarrierDissipation.eventually_le_of_deriv_le
      (f' := fun t => P.preyRate r (x₁ t) (x₂ t)) (t₀ := 0) (c := P.b₁ * ε * (P.a₁ / P.b₁ + ε))
      (by positivity) (fun t ht => (hpt t ht.le).2.2) (fun t ht hLt => ?_)
    obtain ⟨h1, h2, -⟩ := hpt t ht.le
    have hpred : 0 ≤ P.w₀ * P.response r (x₁ t) * x₂ t ^ P.m₂ :=
      mul_nonneg (mul_nonneg hP.w₀_pos.le (P.response_nonneg hP hr h1.le))
        (Real.rpow_nonneg h2.le _)
    have hgap : P.a₁ - P.b₁ * x₁ t ≤ -(P.b₁ * ε) := by
      have : P.a₁ = P.b₁ * (P.a₁ / P.b₁) := by field_simp
      nlinarith
    have hprod : x₁ t * (P.a₁ - P.b₁ * x₁ t) ≤ (P.a₁ / P.b₁ + ε) * -(P.b₁ * ε) := by
      nlinarith [mul_pos hb₁ hε]
    rw [preyRate_def]
    nlinarith
  have hcob : IsCoboundedUnder (· ≤ ·) atTop x₁ :=
    isCoboundedUnder_le_of_eventually_le atTop
      ((eventually_ge_atTop 0).mono fun t ht => (hpt t ht).1.le)
  exact ⟨hev, le_of_forall_pos_le_add fun ε hε => limsup_le_of_le hcob (hev ε hε)⟩

/-- The functional response is positive at positive refuge level and prey density. -/
private theorem response_pos (hP : P.Admissible) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    0 < P.response r x :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hr hx) (add_pos (mul_pos hr hx) hP.d_pos)) _

/-- The key estimate behind Theorem 4.1: below an initial density `x₁₀` that satisfies the
extinction condition, and with `x₂ ≥ 1`, the prey rate is at most `-κ (ξ / x₁₀) ^ m₁` for any
`κ ≥ 0` bounded by `a₁ x₁₀ / 2` and `b₁ x₁₀² c₀²`, where `c₀ ^ (1 - m₁) = 1 / 2`. -/
private theorem preyRate_le_of_small (hP : P.Admissible) (hm₁ : P.m₁ < 1) {x₁₀ c₀ κ : ℝ}
    (hx₁₀ : 0 < x₁₀) (hsmall : x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ ≤ P.w₀ / P.a₁)
    (hc₀ : 0 ≤ c₀) (hc₀q : c₀ ^ (1 - P.m₁) = 1 / 2) (hκ : 0 ≤ κ) (hκ₁ : κ ≤ P.a₁ * x₁₀ / 2)
    (hκ₂ : κ ≤ P.b₁ * x₁₀ ^ 2 * c₀ ^ 2) {ξ y : ℝ} (hξ : 0 < ξ) (hξ' : ξ ≤ x₁₀) (hy : 1 ≤ y) :
    P.preyRate 1 ξ y ≤ -κ * (ξ / x₁₀) ^ P.m₁ := by
  obtain ⟨ha₁, hb₁, -, hw₀, -, hd, hm₁0, -, hm₂0, -⟩ := hP
  have hq : 0 < 1 - P.m₁ := sub_pos.2 hm₁
  have hxd : 0 < x₁₀ + P.d := add_pos hx₁₀ hd
  have hξd : 0 < ξ + P.d := add_pos hξ hd
  set s := ξ / x₁₀ with hs_def
  have hs0 : 0 < s := div_pos hξ hx₁₀
  have hs1 : s ≤ 1 := (div_le_one hx₁₀).2 hξ'
  have hξs : ξ = x₁₀ * s := by rw [hs_def, mul_div_cancel₀ _ hx₁₀.ne']
  set A := (x₁₀ / (x₁₀ + P.d)) ^ P.m₁ with hA_def
  have hsplit : x₁₀ = x₁₀ ^ (1 - P.m₁) * x₁₀ ^ P.m₁ := by
    rw [← Real.rpow_add hx₁₀, sub_add_cancel, Real.rpow_one]
  have hsm : x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ * P.a₁ ≤ P.w₀ := (le_div_iff₀ ha₁).1 hsmall
  have hA : P.a₁ * x₁₀ ≤ P.w₀ * A := by
    rw [hA_def, Real.div_rpow hx₁₀.le hxd.le, mul_div_assoc',
      le_div_iff₀ (Real.rpow_pos_of_pos hxd _)]
    calc P.a₁ * x₁₀ * (x₁₀ + P.d) ^ P.m₁
        = P.a₁ * (x₁₀ ^ (1 - P.m₁) * x₁₀ ^ P.m₁) * (x₁₀ + P.d) ^ P.m₁ := by rw [← hsplit]
      _ = x₁₀ ^ P.m₁ * (x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ * P.a₁) := by ring
      _ ≤ x₁₀ ^ P.m₁ * P.w₀ := mul_le_mul_of_nonneg_left hsm (Real.rpow_nonneg hx₁₀.le _)
      _ = P.w₀ * x₁₀ ^ P.m₁ := mul_comm _ _
  have hRge : s ^ P.m₁ * A ≤ (ξ / (ξ + P.d)) ^ P.m₁ := by
    rw [hA_def, ← Real.mul_rpow hs0.le (div_nonneg hx₁₀.le hxd.le)]
    apply Real.rpow_le_rpow (mul_nonneg hs0.le (div_nonneg hx₁₀.le hxd.le)) _ hm₁0.le
    have : s * (x₁₀ / (x₁₀ + P.d)) = ξ / (x₁₀ + P.d) := by
      rw [hs_def, div_mul_div_comm, mul_comm ξ x₁₀, mul_div_mul_left _ _ hx₁₀.ne']
    rw [this]
    exact div_le_div_of_nonneg_left hξ.le hξd (by linarith)
  have hRnn : 0 ≤ (ξ / (ξ + P.d)) ^ P.m₁ := Real.rpow_nonneg (div_nonneg hξ.le hξd.le) _
  have hμ0 : 0 ≤ s ^ P.m₁ := Real.rpow_nonneg hs0.le _
  have hμ1 : s ^ P.m₁ ≤ 1 := Real.rpow_le_one hs0.le hs1 hm₁0.le
  have hpred : s ^ P.m₁ * (P.a₁ * x₁₀) ≤ P.w₀ * P.response 1 ξ * y ^ P.m₂ := by
    have hR : P.response 1 ξ = (ξ / (ξ + P.d)) ^ P.m₁ := by simp only [response, one_mul]
    rw [hR]
    calc s ^ P.m₁ * (P.a₁ * x₁₀) ≤ s ^ P.m₁ * (P.w₀ * A) := mul_le_mul_of_nonneg_left hA hμ0
      _ = P.w₀ * (s ^ P.m₁ * A) := by ring
      _ ≤ P.w₀ * (ξ / (ξ + P.d)) ^ P.m₁ := mul_le_mul_of_nonneg_left hRge hw₀.le
      _ ≤ P.w₀ * (ξ / (ξ + P.d)) ^ P.m₁ * y ^ P.m₂ :=
        le_mul_of_one_le_right (mul_nonneg hw₀.le hRnn) (Real.one_le_rpow hy hm₂0.le)
  have hss : s = s ^ (1 - P.m₁) * s ^ P.m₁ := by
    rw [← Real.rpow_add hs0, sub_add_cancel, Real.rpow_one]
  have hσ1 : s ^ (1 - P.m₁) ≤ 1 := Real.rpow_le_one hs0.le hs1 hq.le
  have hrate : P.preyRate 1 ξ y = P.a₁ * ξ - P.b₁ * ξ ^ 2 - P.w₀ * P.response 1 ξ * y ^ P.m₂ :=
    P.preyRate_def 1 ξ y
  have hlin : P.a₁ * ξ = P.a₁ * x₁₀ * (s ^ (1 - P.m₁) * s ^ P.m₁) := by
    rw [← hss, hξs, mul_assoc]
  have hax : 0 ≤ P.a₁ * x₁₀ := (mul_pos ha₁ hx₁₀).le
  rw [hrate]
  rcases le_or_gt (s ^ (1 - P.m₁)) (1 / 2) with hσ | hσ
  · have h1 : P.a₁ * ξ ≤ P.a₁ * x₁₀ * s ^ P.m₁ / 2 := by
      rw [hlin]
      have : s ^ (1 - P.m₁) * s ^ P.m₁ ≤ s ^ P.m₁ / 2 := by nlinarith
      nlinarith
    have h2 : 0 ≤ P.b₁ * ξ ^ 2 := by positivity
    have h3 : κ * s ^ P.m₁ ≤ P.a₁ * x₁₀ / 2 * s ^ P.m₁ := mul_le_mul_of_nonneg_right hκ₁ hμ0
    nlinarith
  · have h1 : P.a₁ * ξ ≤ P.a₁ * x₁₀ * s ^ P.m₁ := by
      rw [hlin]
      have : s ^ (1 - P.m₁) * s ^ P.m₁ ≤ s ^ P.m₁ := mul_le_of_le_one_left hμ0 hσ1
      exact mul_le_mul_of_nonneg_left this hax
    have hcs : c₀ < s := by
      rw [← hc₀q] at hσ
      exact (Real.rpow_lt_rpow_iff hc₀ hs0.le hq).1 hσ
    have h2 : P.b₁ * x₁₀ ^ 2 * c₀ ^ 2 ≤ P.b₁ * ξ ^ 2 := by
      rw [hξs, mul_pow, ← mul_assoc]
      have : c₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hc₀ hcs.le 2
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : κ * s ^ P.m₁ ≤ κ := mul_le_of_le_one_right hκ hμ1
    nlinarith

/-- **Finite-time prey extinction.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and exponents
`0 < m₁ < 1`, `0 < m₂ ≤ 1`, let `x₁₀ > 0` satisfy `x₁₀ ^ (1 - m₁) (x₁₀ + d) ^ m₁ ≤ w₀ / a₁`. Then
there are a time `T** > 0`, a threshold `X₂` and a function `ℓ` with `ℓ(t) → 0` as `t → T**` from
below such that every positive solution of the model without refuge on `[0, T)` with `x₁(0) = x₁₀`
and `x₂(0) ≥ X₂` has `T ≤ T**` and `x₁(t) ≤ ℓ(t)` for every `t ∈ [0, T)`. The time `T**` depends
only on `x₁₀` and the parameters.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 4, Theorem 4.1
and the final display of its proof)][antwifordjour2020dynamics], which states that `x₁` can go
extinct in finite time for suitable initial data; the condition on `x₁₀` is the one in that final
display, with `a₁` where the source prints `a₀`. -/
theorem finite_time_prey_extinction (hP : P.Admissible) (hm₁ : P.m₁ < 1) {x₁₀ : ℝ}
    (hx₁₀ : 0 < x₁₀) (hsmall : x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ ≤ P.w₀ / P.a₁) :
    ∃ Tstar > 0, ∃ X₂ : ℝ, ∃ ℓ : ℝ → ℝ, Tendsto ℓ (𝓝[<] Tstar) (𝓝 0) ∧
      ∀ ⦃T : ℝ⦄ ⦃x₁ x₂ : ℝ → ℝ⦄, P.IsPositiveSolution 1 T x₁ x₂ → x₁ 0 = x₁₀ →
        X₂ ≤ x₂ 0 → T ≤ Tstar ∧ ∀ t ∈ Ico 0 T, x₁ t ≤ ℓ t := by
  have hq : 0 < 1 - P.m₁ := sub_pos.2 hm₁
  set q := 1 - P.m₁ with hq_def
  set c₀ : ℝ := (1 / 2 : ℝ) ^ q⁻¹ with hc₀_def
  have hc₀0 : 0 < c₀ := Real.rpow_pos_of_pos (by norm_num) _
  have hc₀q : c₀ ^ q = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hq.ne'
  set κ := min (P.a₁ * x₁₀ / 2) (P.b₁ * x₁₀ ^ 2 * c₀ ^ 2) with hκ_def
  have hκ : 0 < κ := lt_min (by have := hP.a₁_pos; positivity) (by have := hP.b₁_pos; positivity)
  set Tstar := 2 * x₁₀ / (q * κ) with hT_def
  have hT : 0 < Tstar := by positivity
  have hℓlim : Tendsto (fun t => x₁₀ * (1 - t / Tstar) ^ q⁻¹) (𝓝[<] Tstar) (𝓝 0) := by
    have hcont : ContinuousAt (fun t => x₁₀ * (1 - t / Tstar) ^ q⁻¹) Tstar :=
      continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.div_const _)).rpow_const
        (Or.inr (inv_nonneg.2 hq.le)))
    have h0 : x₁₀ * (1 - Tstar / Tstar) ^ q⁻¹ = 0 := by
      rw [div_self hT.ne', sub_self, Real.zero_rpow (inv_ne_zero hq.ne'), mul_zero]
    have := hcont.tendsto
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine ⟨Tstar, hT, Real.exp (P.a₂ * Tstar), fun t => x₁₀ * (1 - t / Tstar) ^ q⁻¹, hℓlim, ?_⟩
  intro T x₁ x₂ hsol h₁0 h₂0
  have hx₂ : ∀ t ∈ Ico 0 T, x₂ 0 * Real.exp (-P.a₂ * t) ≤ x₂ t := by
    intro t ht
    have := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
      (f := fun s => x₂ 0 * Real.exp (-P.a₂ * s))
      (f' := fun s => x₂ 0 * (Real.exp (-P.a₂ * s) * (-P.a₂ * 1)))
      (B := x₂) (B' := fun s => P.predatorRate 1 (x₁ s) (x₂ s))
      (fun s _ => ((hasDerivAt_id' s).const_mul (-P.a₂)).exp.const_mul (x₂ 0))
      (fun s hs => (hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.2) (by simp) (fun s hs hfs => ?_)
    · exact this t ⟨ht.1, le_rfl⟩
    · obtain ⟨h1, h2, -, -⟩ := hsol s ⟨hs.1, hs.2.trans ht.2⟩
      have hfs' : x₂ 0 * Real.exp (-P.a₂ * s) = x₂ s := hfs
      have hpos : 0 < P.w₁ * P.response 1 (x₁ s) * x₂ s ^ P.m₂ :=
        mul_pos (mul_pos hP.w₁_pos (P.response_pos hP one_pos h1)) (Real.rpow_pos_of_pos h2 _)
      have hl : x₂ 0 * (Real.exp (-P.a₂ * s) * (-P.a₂ * 1)) = -(P.a₂ * x₂ s) := by
        rw [← hfs']; ring
      change x₂ 0 * (Real.exp (-P.a₂ * s) * (-P.a₂ * 1)) < P.predatorRate 1 (x₁ s) (x₂ s)
      rw [hl, predatorRate_def]
      linarith
  have hone : ∀ t ∈ Ico 0 T, t ≤ Tstar → 1 ≤ x₂ t := by
    intro t ht htT
    have h1 : Real.exp (P.a₂ * Tstar) * Real.exp (-P.a₂ * t) ≤ x₂ 0 * Real.exp (-P.a₂ * t) :=
      mul_le_mul_of_nonneg_right h₂0 (Real.exp_pos _).le
    have h2 : 1 ≤ Real.exp (P.a₂ * Tstar) * Real.exp (-P.a₂ * t) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [hP.a₂_pos])
    linarith [hx₂ t ht]
  have hbar : ∀ t ∈ Ico 0 T, t < Tstar → x₁ t ≤ x₁₀ * (1 - t / Tstar) ^ q⁻¹ := by
    intro t ht htT
    have hbase : ∀ s ≤ t, 0 < 1 - s / Tstar := fun s hs => by
      rw [sub_pos, div_lt_one hT]; linarith
    have := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
      (f := x₁) (f' := fun s => P.preyRate 1 (x₁ s) (x₂ s))
      (B := fun s => x₁₀ * (1 - s / Tstar) ^ q⁻¹)
      (B' := fun s => x₁₀ * (-(1 / Tstar) * q⁻¹ * (1 - s / Tstar) ^ (q⁻¹ - 1)))
      (fun s hs => (hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.1)
      (fun s hs => ((((hasDerivAt_id' s).div_const Tstar).const_sub 1).rpow_const
        (Or.inl (hbase s hs.2).ne')).const_mul x₁₀)
      (by simp [h₁0]) (fun s hs hfs => ?_)
    · exact this t ⟨ht.1, le_rfl⟩
    · obtain ⟨hpos1, -, -, -⟩ := hsol s ⟨hs.1, hs.2.trans ht.2⟩
      have hβ := hbase s hs.2.le
      have hβ1 : 1 - s / Tstar ≤ 1 := by
        have : 0 ≤ s / Tstar := div_nonneg hs.1 hT.le
        linarith
      have hfs' : x₁ s = x₁₀ * (1 - s / Tstar) ^ q⁻¹ := hfs
      have hξle : x₁ s ≤ x₁₀ := by
        rw [hfs']
        exact mul_le_of_le_one_right hx₁₀.le (Real.rpow_le_one hβ.le hβ1 (inv_nonneg.2 hq.le))
      have hy : 1 ≤ x₂ s := hone s ⟨hs.1, hs.2.trans ht.2⟩ (by linarith [hs.2])
      have key := P.preyRate_le_of_small hP hm₁ hx₁₀ hsmall hc₀0.le hc₀q hκ.le (min_le_left _ _)
        (min_le_right _ _) hpos1 hξle hy
      have hratio : (x₁ s / x₁₀) ^ P.m₁ = (1 - s / Tstar) ^ (q⁻¹ - 1) := by
        rw [hfs', mul_div_cancel_left₀ _ hx₁₀.ne', ← Real.rpow_mul hβ.le]
        congr 1
        rw [show P.m₁ = 1 - q by rw [hq_def]; ring, mul_sub, mul_one, inv_mul_cancel₀ hq.ne']
      have hcoef : x₁₀ * (-(1 / Tstar) * q⁻¹ * (1 - s / Tstar) ^ (q⁻¹ - 1)) =
          -(κ / 2) * (1 - s / Tstar) ^ (q⁻¹ - 1) := by
        rw [hT_def, one_div_div]
        field_simp
      have hP' : 0 < (1 - s / Tstar) ^ (q⁻¹ - 1) := Real.rpow_pos_of_pos hβ _
      change P.preyRate 1 (x₁ s) (x₂ s) < x₁₀ * (-(1 / Tstar) * q⁻¹ * (1 - s / Tstar) ^ (q⁻¹ - 1))
      rw [hcoef]
      rw [hratio] at key
      nlinarith
  have hTle : T ≤ Tstar := by
    by_contra hlt'
    have hlt := not_le.1 hlt'
    obtain ⟨h1, -, hd1, -⟩ := hsol Tstar ⟨hT.le, hlt⟩
    have hlim : Tendsto x₁ (𝓝[<] Tstar) (𝓝 (x₁ Tstar)) :=
      hd1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[<] Tstar, x₁ t ≤ x₁₀ * (1 - t / Tstar) ^ q⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact hbar t ⟨ht.1.le, ht.2.trans hlt⟩ ht.2
    have := le_of_tendsto_of_tendsto hlim hℓlim hev
    linarith
  exact ⟨hTle, fun t ht => hbar t ht (lt_of_lt_of_le ht.2 hTle)⟩

/-- **Small initial prey satisfy the extinction condition.** For positive constants
`a₁, b₁, a₂, w₀, w₁, d` and exponents `0 < m₁ < 1`, `0 < m₂ ≤ 1`, every small enough `x₁₀ > 0`
satisfies `x₁₀ ^ (1 - m₁) (x₁₀ + d) ^ m₁ ≤ w₀ / a₁`.

Source: the ATLAS roadmap page *Finite-time prey extinction and refuge rescue under a generalized
Holling response*, which states Theorem 4.1 of [K. Antwi-Fordjour, R. D. Parshad and
M. A. Beauregard, *Dynamics of a predator-prey model with generalized Holling type functional
response and mutual interference* (Section 4)][antwifordjour2020dynamics] for small enough `x₁(0)`;
the proof is derived here. -/
theorem eventually_extinction_condition (hP : P.Admissible) (hm₁ : P.m₁ < 1) :
    ∀ᶠ x₁₀ in 𝓝[>] 0, x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ ≤ P.w₀ / P.a₁ := by
  have hq : 0 < 1 - P.m₁ := sub_pos.2 hm₁
  have hcont : ContinuousAt (fun x : ℝ => x ^ (1 - P.m₁) * (x + P.d) ^ P.m₁) 0 :=
    (continuousAt_id.rpow_const (Or.inr hq.le)).mul
      ((continuousAt_id.add continuousAt_const).rpow_const (Or.inr hP.m₁_pos.le))
  have h0 : (0 : ℝ) ^ (1 - P.m₁) * (0 + P.d) ^ P.m₁ < P.w₀ / P.a₁ := by
    rw [Real.zero_rpow hq.ne', zero_mul]
    exact div_pos hP.w₀_pos hP.a₁_pos
  exact Filter.Eventually.mono (Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (hcont.eventually (gt_mem_nhds h0))) fun _ h => h.le

/-- **The extinction condition as a comparison inequality.** For positive constants
`a₁, b₁, a₂, w₀, w₁, d` and exponents `0 < m₁ ≤ 1`, `0 < m₂ ≤ 1`, `x₁₀ > 0` and `u₀ = 1 / x₁₀`,
`x₁₀ ^ (1 - m₁) (x₁₀ + d) ^ m₁ ≤ w₀ / a₁` holds exactly when `a₁ u₀ (1 + d u₀) ^ m₁ ≤ w₀ u₀²`.

Source: the ATLAS roadmap page *Finite-time prey extinction and refuge rescue under a generalized
Holling response*, which identifies the condition of Theorem 4.1 with the inequality (25) of
[K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model with
generalized Holling type functional response and mutual interference*
(Section 4)][antwifordjour2020dynamics]; the proof is derived here. -/
theorem extinction_condition_iff (hP : P.Admissible) {x₁₀ : ℝ} (hx₁₀ : 0 < x₁₀) :
    x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ ≤ P.w₀ / P.a₁ ↔
      P.a₁ * (1 / x₁₀) * (1 + P.d * (1 / x₁₀)) ^ P.m₁ ≤ P.w₀ * (1 / x₁₀) ^ 2 := by
  have hxd : 0 < x₁₀ + P.d := add_pos hx₁₀ hP.d_pos
  have hbase : 1 + P.d * (1 / x₁₀) = (x₁₀ + P.d) / x₁₀ := by field_simp
  have hsplit : x₁₀ = x₁₀ ^ (1 - P.m₁) * x₁₀ ^ P.m₁ := by
    rw [← Real.rpow_add hx₁₀, sub_add_cancel, Real.rpow_one]
  have hxm : 0 < x₁₀ ^ P.m₁ := Real.rpow_pos_of_pos hx₁₀ _
  rw [hbase, Real.div_rpow hxd.le hx₁₀.le, le_div_iff₀ hP.a₁_pos]
  constructor
  · intro h
    have : P.a₁ * (1 / x₁₀) * ((x₁₀ + P.d) ^ P.m₁ / x₁₀ ^ P.m₁) =
        x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ * P.a₁ * (1 / x₁₀) ^ 2 := by
      conv_rhs => rw [show (1 / x₁₀) ^ 2 = 1 / (x₁₀ ^ (1 - P.m₁) * x₁₀ ^ P.m₁) * (1 / x₁₀) by
        rw [← hsplit]; ring]
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · intro h
    have : x₁₀ ^ (1 - P.m₁) * (x₁₀ + P.d) ^ P.m₁ * P.a₁ =
        P.a₁ * (1 / x₁₀) * ((x₁₀ + P.d) ^ P.m₁ / x₁₀ ^ P.m₁) * x₁₀ ^ 2 := by
      conv_lhs => rw [show x₁₀ ^ (1 - P.m₁) = x₁₀ / x₁₀ ^ P.m₁ by
        rw [eq_div_iff hxm.ne', ← hsplit]]
      field_simp
    rw [this]
    calc P.a₁ * (1 / x₁₀) * ((x₁₀ + P.d) ^ P.m₁ / x₁₀ ^ P.m₁) * x₁₀ ^ 2
        ≤ P.w₀ * (1 / x₁₀) ^ 2 * x₁₀ ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
      _ = P.w₀ := by field_simp

/-- **No finite-time extinction at `m₁ = 1`.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and
exponents `m₁ = 1`, `0 < m₂ ≤ 1` and bounds `K₁, K₂`, there is a constant `C`, depending only on the
parameters, `K₁` and `K₂`, such that every positive solution of the model without refuge on `[0, T)`
with `x₁ ≤ K₁` and `x₂ ≤ K₂` there has `x₁(t) ≥ x₁(0) e^{-C t}` for every `t ∈ [0, T)`.

Source: the ATLAS roadmap page *Finite-time prey extinction and refuge rescue under a generalized
Holling response*, which observes that at `m₁ = 1` the per-capita prey rate is bounded below along
bounded solutions; the proof is derived here. -/
theorem prey_lower_bound_of_m₁_eq_one (hP : P.Admissible) (hm₁ : P.m₁ = 1) (K₁ K₂ : ℝ) :
    ∃ C : ℝ, ∀ ⦃T : ℝ⦄ ⦃x₁ x₂ : ℝ → ℝ⦄, P.IsPositiveSolution 1 T x₁ x₂ →
      (∀ t ∈ Ico 0 T, x₁ t ≤ K₁ ∧ x₂ t ≤ K₂) →
        ∀ t ∈ Ico 0 T, x₁ 0 * Real.exp (-C * t) ≤ x₁ t := by
  obtain ⟨ha₁, hb₁, -, hw₀, -, hd, -, -, hm₂0, -⟩ := hP
  refine ⟨P.b₁ * K₁ + P.w₀ * K₂ ^ P.m₂ / P.d + 1, ?_⟩
  intro T x₁ x₂ hsol hK t ht
  set C := P.b₁ * K₁ + P.w₀ * K₂ ^ P.m₂ / P.d + 1 with hC
  have := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
    (f := fun s => x₁ 0 * Real.exp (-C * s)) (f' := fun s => x₁ 0 * (Real.exp (-C * s) * (-C * 1)))
    (B := x₁) (B' := fun s => P.preyRate 1 (x₁ s) (x₂ s))
    (fun s _ => ((hasDerivAt_id' s).const_mul (-C)).exp.const_mul (x₁ 0))
    (fun s hs => (hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.1) (by simp) (fun s hs hfs => ?_)
  · exact this t ⟨ht.1, le_rfl⟩
  · obtain ⟨h1, h2, -, -⟩ := hsol s ⟨hs.1, hs.2.trans ht.2⟩
    obtain ⟨hK₁', hK₂'⟩ := hK s ⟨hs.1, hs.2.trans ht.2⟩
    have hfs' : x₁ 0 * Real.exp (-C * s) = x₁ s := hfs
    have hlhs : x₁ 0 * (Real.exp (-C * s) * (-C * 1)) = -C * x₁ s := by rw [← hfs']; ring
    change x₁ 0 * (Real.exp (-C * s) * (-C * 1)) < P.preyRate 1 (x₁ s) (x₂ s)
    rw [hlhs, preyRate_def, response_def, hm₁, Real.rpow_one, one_mul]
    have hfrac : x₁ s / (x₁ s + P.d) ≤ x₁ s / P.d :=
      div_le_div_of_nonneg_left h1.le hd (by linarith)
    have hy : x₂ s ^ P.m₂ ≤ K₂ ^ P.m₂ := Real.rpow_le_rpow h2.le hK₂' hm₂0.le
    have hy0 : 0 ≤ x₂ s ^ P.m₂ := Real.rpow_nonneg h2.le _
    have hpred : P.w₀ * (x₁ s / (x₁ s + P.d)) * x₂ s ^ P.m₂ ≤ P.w₀ * K₂ ^ P.m₂ / P.d * x₁ s := by
      calc P.w₀ * (x₁ s / (x₁ s + P.d)) * x₂ s ^ P.m₂ ≤ P.w₀ * (x₁ s / P.d) * K₂ ^ P.m₂ :=
            mul_le_mul (mul_le_mul_of_nonneg_left hfrac hw₀.le) hy hy0
              (mul_nonneg hw₀.le (div_nonneg h1.le hd.le))
        _ = P.w₀ * K₂ ^ P.m₂ / P.d * x₁ s := by ring
    have hsq : P.b₁ * x₁ s ^ 2 ≤ P.b₁ * K₁ * x₁ s := by
      have : x₁ s ^ 2 ≤ K₁ * x₁ s := by rw [sq]; exact mul_le_mul_of_nonneg_right hK₁' h1.le
      calc P.b₁ * x₁ s ^ 2 ≤ P.b₁ * (K₁ * x₁ s) := mul_le_mul_of_nonneg_left this hb₁.le
        _ = P.b₁ * K₁ * x₁ s := by ring
    have hC' : -C * x₁ s = -(P.b₁ * K₁ * x₁ s) - P.w₀ * K₂ ^ P.m₂ / P.d * x₁ s - x₁ s := by
      rw [hC]; ring
    have ha : 0 < P.a₁ * x₁ s := mul_pos ha₁ h1
    linarith

/-- **A refuge prevents finite-time extinction.** For positive constants `a₁, b₁, a₂, w₀, w₁, d` and
exponents `0 < m₁ ≤ 1`, `0 < m₂ ≤ 1`, let `0 < x₁₀ < a₁ / b₁` and `K₂ > 0`. There is a refuge
threshold `r* > 0`, depending only on `x₁₀`, the parameters and `K₂`, such that for every refuge
level `0 ≤ r < r*`, every positive solution of the refuge model on `[0, T)` with `x₁(0) = x₁₀` and
`x₂ ≤ K₂` there has `x₁(t) ≥ x₁₀` for every `t ∈ [0, T)`. The source also assumes that, without
refuge, the prey starting from `x₁₀` goes extinct in finite time; the statement does not use it.

Source: [K. Antwi-Fordjour, R. D. Parshad and M. A. Beauregard, *Dynamics of a predator-prey model
with generalized Holling type functional response and mutual interference* (Section 5, (27),
Theorem 5.1 and (33))][antwifordjour2020dynamics]. -/
theorem refuge_prevents_finite_time_extinction (hP : P.Admissible) {x₁₀ K₂ : ℝ}
    (hx₁₀ : 0 < x₁₀) (hx₁₀' : x₁₀ < P.a₁ / P.b₁) (hK₂ : 0 < K₂) :
    ∃ rstar > 0, ∀ r ∈ Ico 0 rstar, ∀ ⦃T : ℝ⦄ ⦃x₁ x₂ : ℝ → ℝ⦄,
      P.IsPositiveSolution r T x₁ x₂ → x₁ 0 = x₁₀ → (∀ t ∈ Ico 0 T, x₂ t ≤ K₂) →
        ∀ t ∈ Ico 0 T, x₁₀ ≤ x₁ t := by
  obtain ⟨ha₁, hb₁, -, hw₀, -, hd, hm₁0, -, hm₂0, -⟩ := hP
  have hgap : 0 < x₁₀ * (P.a₁ - P.b₁ * x₁₀) :=
    mul_pos hx₁₀ (by rw [lt_div_iff₀ hb₁] at hx₁₀'; linarith)
  have hK : 0 < P.w₀ * K₂ ^ P.m₂ := mul_pos hw₀ (Real.rpow_pos_of_pos hK₂ _)
  set Q := x₁₀ * (P.a₁ - P.b₁ * x₁₀) / (P.w₀ * K₂ ^ P.m₂) with hQ_def
  have hQ : 0 < Q := div_pos hgap hK
  refine ⟨P.d / x₁₀ * Q ^ P.m₁⁻¹, mul_pos (div_pos hd hx₁₀) (Real.rpow_pos_of_pos hQ _), ?_⟩
  rintro r ⟨hr0, hr⟩ T x₁ x₂ hsol h₁0 hK₂' t ht
  have := MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
    (f := fun _ => x₁₀) (f' := fun _ => 0) (B := x₁) (B' := fun s => P.preyRate r (x₁ s) (x₂ s))
    (fun s _ => hasDerivAt_const s x₁₀)
    (fun s hs => (hsol s ⟨hs.1, hs.2.trans_lt ht.2⟩).2.2.1) (by rw [h₁0]) (fun s hs hfs => ?_)
  · exact this t ⟨ht.1, le_rfl⟩
  · obtain ⟨-, h2, -, -⟩ := hsol s ⟨hs.1, hs.2.trans ht.2⟩
    have hfs' : x₁₀ = x₁ s := hfs
    change (0 : ℝ) < P.preyRate r (x₁ s) (x₂ s)
    rw [preyRate_def, response_def, ← hfs']
    have hrx : 0 ≤ r * x₁₀ := mul_nonneg hr0 hx₁₀.le
    have h1 : (r * x₁₀ / (r * x₁₀ + P.d)) ^ P.m₁ ≤ (r * x₁₀ / P.d) ^ P.m₁ :=
      Real.rpow_le_rpow (div_nonneg hrx (by linarith)) (div_le_div_of_nonneg_left hrx hd
        (by linarith)) hm₁0.le
    have h2' : x₂ s ^ P.m₂ ≤ K₂ ^ P.m₂ :=
      Real.rpow_le_rpow h2.le (hK₂' s ⟨hs.1, hs.2.trans ht.2⟩) hm₂0.le
    have h3 : (r * x₁₀ / P.d) ^ P.m₁ < Q := by
      have hlt : r * x₁₀ / P.d < Q ^ P.m₁⁻¹ := by
        rw [div_lt_iff₀ hd]
        calc r * x₁₀ < P.d / x₁₀ * Q ^ P.m₁⁻¹ * x₁₀ := mul_lt_mul_of_pos_right hr hx₁₀
          _ = Q ^ P.m₁⁻¹ * P.d := by
            rw [mul_comm (P.d / x₁₀), mul_assoc, div_mul_cancel₀ _ hx₁₀.ne']
      calc (r * x₁₀ / P.d) ^ P.m₁ < (Q ^ P.m₁⁻¹) ^ P.m₁ :=
            Real.rpow_lt_rpow (div_nonneg hrx hd.le) hlt hm₁0
        _ = Q := Real.rpow_inv_rpow hQ.le hm₁0.ne'
    have hn1 : 0 ≤ (r * x₁₀ / (r * x₁₀ + P.d)) ^ P.m₁ :=
      Real.rpow_nonneg (div_nonneg hrx (by linarith)) _
    have hn2 : 0 ≤ x₂ s ^ P.m₂ := Real.rpow_nonneg h2.le _
    have h4 : P.w₀ * (r * x₁₀ / (r * x₁₀ + P.d)) ^ P.m₁ * x₂ s ^ P.m₂ <
        x₁₀ * (P.a₁ - P.b₁ * x₁₀) := by
      calc P.w₀ * (r * x₁₀ / (r * x₁₀ + P.d)) ^ P.m₁ * x₂ s ^ P.m₂
          ≤ P.w₀ * (r * x₁₀ / P.d) ^ P.m₁ * x₂ s ^ P.m₂ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hw₀.le) hn2
        _ ≤ P.w₀ * (r * x₁₀ / P.d) ^ P.m₁ * K₂ ^ P.m₂ :=
            mul_le_mul_of_nonneg_left h2' (mul_nonneg hw₀.le (Real.rpow_nonneg
              (div_nonneg hrx hd.le) _))
        _ < P.w₀ * Q * K₂ ^ P.m₂ :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h3 hw₀) (Real.rpow_pos_of_pos hK₂ _)
        _ = Q * (P.w₀ * K₂ ^ P.m₂) := by ring
        _ = x₁₀ * (P.a₁ - P.b₁ * x₁₀) := div_mul_cancel₀ _ hK.ne'
    nlinarith

end Params

end Domains.Biology.Ecology.GeneralizedHollingInterference
