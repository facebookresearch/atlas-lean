/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# The off-switch game with a human who errs

A robot, for example an AI agent, knows the law of the value $U$ of an action, an integrable real
random variable, and can act, switch itself off, or defer to a human. The human sees the sign of
$U$ and allows the action exactly when $U \ge 0$, except that an error, a flip of its judgement
independent of $U$ with probability $e \in [0, 1]$, reverses it; deferring pays $U$ if the human
allows the action and $0$ otherwise. When does the robot keep its off switch and prefer to defer?

* `allows`, `deferPayoff`: the decision of a human who sees the sign of $U$, reversed by its
  error, and the payoff of deferring to it.
* `deferPayoff_eq_of_lt`: the payoff of deferring is the same whether the human, before its error,
  allows the action at $U = 0$ or not.
* `integral_deferPayoff`: for an integrable value $U$ and a human who sees the sign of $U$, with an
  error of probability $e$ independent of $U$, deferring is worth $(1 - e) E[U^+] - e E[U^-]$.
* `integral_le_integral_deferPayoff`: for an integrable value $U$ and a human who sees the sign of
  $U$ and never errs, deferring is at least as good as acting and as switching off, strictly better
  than acting exactly when $U < 0$ has positive probability and strictly better than switching off
  exactly when $U > 0$ has positive probability.
* `integral_deferPayoff_ge_iff`: for an integrable value $U$ with $E|U| > 0$ and a human who sees
  the sign of $U$, with an error of probability $e$ independent of $U$, deferring is at least as
  good as acting and as switching off exactly when $e \le \min(E[U^+], E[U^-]) / E|U|$.

**Reading.** For a robot that knows the law of the integrable value $U$ of its action and a human
who sees its sign and never errs, deferring is worth $E[U^+]$, at least the value of acting and
the value of switching off, for every such law. When $E|U| > 0$, a human who errs with probability
$e$, independently of $U$, is worth asking exactly when $e \le \min(E[U^+], E[U^-]) / E|U|$: with
$U$ uniform on $[-1, 2]$, deferring is worth $2/3$ against $1/2$ for acting when the human never
errs, deferring is at least as good as acting and as switching off exactly when $e \le 1/5$, and
with $e = 3/10$ deferring is worth $5/12$, less than acting.

## References

* D. Hadfield-Menell, A. Dragan, P. Abbeel and S. Russell, *The off-switch game*, IJCAI (2017).
* N. Soares, B. Fallenstein, E. Yudkowsky and S. Armstrong, *Corrigibility*, AAAI Workshop on AI
  and Ethics (2015).
-/

@[expose] public section

namespace MathlibExt.GameTheory.OffSwitchGame

open MeasureTheory ProbabilityTheory

variable {Ω : Type*}

/-- **Whether the human allows the robot's action.** For the value $U$ and the error $X$ of the
human, the human allows the action at $\omega$ when $U(\omega) \ge 0$ and $X(\omega)$ is false, or
when $U(\omega) < 0$ and $X(\omega)$ is true.

Source: in substance, the human of D. Hadfield-Menell, A. Dragan, P. Abbeel and S. Russell, *The
off-switch game*, IJCAI (2017), with an error added. Written here with an error variable. -/
noncomputable def allows (U : Ω → ℝ) (X : Ω → Bool) (ω : Ω) : Bool :=
  decide (0 ≤ U ω) != X ω

/-- **The payoff of deferring to the human.** For the value $U$ of the robot's action and the error
$X$ of the human, deferring pays $U(\omega)$ when the human allows the action and $0$ when the human
switches the robot off.

Source: in substance, the payoff of waiting for the human in D. Hadfield-Menell, A. Dragan, P.
Abbeel and S. Russell, *The off-switch game*, IJCAI (2017). -/
noncomputable def deferPayoff (U : Ω → ℝ) (X : Ω → Bool) (ω : Ω) : ℝ :=
  if allows U X ω then U ω else 0

/-! ### Helper lemmas -/

-- The payoff of deferring through the positive and negative parts of the value.
private lemma deferPayoff_eq_parts (U : Ω → ℝ) (X : Ω → Bool) (ω : Ω) :
    deferPayoff U X ω = (if X ω then 0 else 1) * max (U ω) 0 -
      (if X ω then 1 else 0) * max (-U ω) 0 := by
  unfold deferPayoff allows
  rcases le_or_gt 0 (U ω) with h | h
  · have h1 : max (-U ω) 0 = 0 := max_eq_right (by linarith)
    cases X ω <;> simp [h]
  · have h1 : max (U ω) 0 = 0 := max_eq_right h.le
    have h2 : max (-U ω) 0 = -U ω := max_eq_left (by linarith)
    cases X ω <;> simp [not_le.2 h, h1, h2]

/-! ### Documented results -/

/-- **The payoff of deferring is the same whether the human judges the value $0$ good or bad.** For
every value $U$ of the robot's action and every error $X$ of the human, allowing the action exactly
when $U > 0$, reversed by the error, gives the same payoff as allowing it exactly when $U \ge 0$,
reversed by the error.

Source: derived here. -/
theorem deferPayoff_eq_of_lt (U : Ω → ℝ) (X : Ω → Bool) (ω : Ω) :
    (if (decide (0 < U ω) != X ω) then U ω else 0) = deferPayoff U X ω := by
  unfold deferPayoff allows
  rcases lt_trichotomy (U ω) 0 with h | h | h
  · simp [not_le.2 h, not_lt.2 h.le]
  · simp [h]
  · simp [h, h.le]

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → ℝ} {X : Ω → Bool}
  {e : ℝ}

-- The integral of a function of the error.
private lemma integral_ite (hX : Measurable X) (a b : ℝ) :
    ∫ ω, (if X ω then a else b) ∂μ =
      a * μ.real {ω | X ω = true} + b * (1 - μ.real {ω | X ω = true}) := by
  have hs : MeasurableSet {ω | X ω = true} := hX (measurableSet_singleton true)
  have h : (fun ω => if X ω then a else b) =
      fun ω => b + (a - b) * ({ω | X ω = true}.indicator 1 ω) := by
    funext ω
    by_cases hω : X ω <;> simp [Set.indicator, hω]
  have hi : Integrable (fun ω => (a - b) * ({ω | X ω = true}.indicator 1 ω)) μ :=
    ((integrable_const (1 : ℝ)).indicator hs).const_mul _
  rw [h, integral_add (integrable_const _) hi, integral_const, integral_const_mul,
    integral_indicator_one hs]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

omit [IsProbabilityMeasure μ] in
-- The integrals of the value and of its absolute value through its two parts.
private lemma integral_parts (hU : Integrable U μ) :
    ∫ ω, U ω ∂μ = ∫ ω, max (U ω) 0 ∂μ - ∫ ω, max (-U ω) 0 ∂μ ∧
      ∫ ω, |U ω| ∂μ = ∫ ω, max (U ω) 0 ∂μ + ∫ ω, max (-U ω) 0 ∂μ := by
  rw [← integral_sub hU.pos_part hU.neg_part, ← integral_add hU.pos_part hU.neg_part]
  exact ⟨integral_congr_ae (Filter.Eventually.of_forall fun ω => (posPart_sub_negPart (U ω)).symm),
    integral_congr_ae (Filter.Eventually.of_forall fun ω => (posPart_add_negPart (U ω)).symm)⟩

/-- **For an integrable value $U$ and a human who sees the sign of $U$ and errs with probability
$e$, independently of $U$, the value of deferring is $(1 - e) E[U^+] - e E[U^-]$.** A robot knows
the law of the value $U$ of its action, an integrable real random variable on a probability space,
and can act, worth $E[U]$, switch itself off, worth $0$, or defer to a human. The human sees the
sign of $U$ and allows the action exactly when $U \ge 0$, except that an error $X$, a random
variable with values in $\{\mathrm{true}, \mathrm{false}\}$, independent of $U$ and true with
probability $e$, reverses its judgement; deferring pays $U$ if the human allows the action and $0$
otherwise. Then the expected payoff of deferring is $(1 - e) E[\max(U, 0)] - e E[\max(-U, 0)]$.

Source: in substance, the value of deferring to a rational human is in D. Hadfield-Menell, A.
Dragan, P. Abbeel and S. Russell, *The off-switch game*, IJCAI (2017). Derived here: the formula
with an error of probability $e$ independent of the value. -/
theorem integral_deferPayoff (hU : Integrable U μ) (hX : Measurable X) (hind : IndepFun U X μ)
    (he : μ.real {ω | X ω = true} = e) :
    ∫ ω, deferPayoff U X ω ∂μ =
      (1 - e) * ∫ ω, max (U ω) 0 ∂μ - e * ∫ ω, max (-U ω) 0 ∂μ := by
  have m0 : Measurable (fun b : Bool => if b then (0 : ℝ) else 1) := Measurable.of_discrete
  have m1 : Measurable (fun b : Bool => if b then (1 : ℝ) else 0) := Measurable.of_discrete
  have i0 : IndepFun (fun ω => if X ω then (0 : ℝ) else 1) (fun ω => max (U ω) 0) μ :=
    hind.symm.comp m0 (measurable_id.max measurable_const)
  have i1 : IndepFun (fun ω => if X ω then (1 : ℝ) else 0) (fun ω => max (-U ω) 0) μ :=
    hind.symm.comp m1 (measurable_id.neg.max measurable_const)
  have j0 : Integrable (fun ω => if X ω then (0 : ℝ) else 1) μ :=
    Integrable.of_bound (m0.comp hX).aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun ω => by by_cases h : X ω <;> simp [h])
  have j1 : Integrable (fun ω => if X ω then (1 : ℝ) else 0) μ :=
    Integrable.of_bound (m1.comp hX).aestronglyMeasurable 1 (Filter.Eventually.of_forall
      fun ω => by by_cases h : X ω <;> simp [h])
  simp_rw [deferPayoff_eq_parts]
  rw [integral_sub (by exact i0.integrable_mul j0 hU.pos_part)
      (by exact i1.integrable_mul j1 hU.neg_part),
    i0.integral_fun_mul_eq_mul_integral j0.1 hU.pos_part.1,
    i1.integral_fun_mul_eq_mul_integral j1.1 hU.neg_part.1]
  change (∫ ω, (if X ω then (0 : ℝ) else 1) ∂μ) * _ - (∫ ω, (if X ω then (1 : ℝ) else 0) ∂μ) * _ = _
  rw [integral_ite hX, integral_ite hX, he]
  ring

/-- **For an integrable value $U$ and a human who sees the sign of $U$ and never errs, deferring is
at least as good as acting and as switching off, strictly better than acting exactly when $U < 0$
has positive probability, and strictly better than switching off exactly when $U > 0$ has positive
probability.** A robot knows the law of the value $U$ of its action, an integrable real random
variable on a probability space, and can act, worth $E[U]$, switch itself off, worth $0$, or defer
to a human. The human sees the sign of $U$ and allows the action exactly when $U \ge 0$, except that
an error $X$, a random variable with values in $\{\mathrm{true}, \mathrm{false}\}$, independent of
$U$ and true with probability $e$, reverses its judgement; deferring pays $U$ if the human allows
the action and $0$ otherwise. Let $e = 0$. Then the expected payoff of deferring is at least $E[U]$
and at least $0$; it exceeds $E[U]$ if and only if $U < 0$ with positive probability, and it exceeds
$0$ if and only if $U > 0$ with positive probability.

Source: in substance, D. Hadfield-Menell, A. Dragan, P. Abbeel and S. Russell, *The off-switch
game*, IJCAI (2017), for a human who never errs. Derived here: the exact conditions for strict
preference. -/
theorem integral_le_integral_deferPayoff (hU : Integrable U μ) (hX : Measurable X)
    (hind : IndepFun U X μ) (he : μ.real {ω | X ω = true} = 0) :
    (∫ ω, U ω ∂μ ≤ ∫ ω, deferPayoff U X ω ∂μ ∧ 0 ≤ ∫ ω, deferPayoff U X ω ∂μ) ∧
      (∫ ω, U ω ∂μ < ∫ ω, deferPayoff U X ω ∂μ ↔ 0 < μ {ω | U ω < 0}) ∧
      (0 < ∫ ω, deferPayoff U X ω ∂μ ↔ 0 < μ {ω | 0 < U ω}) := by
  rw [integral_deferPayoff hU hX hind he, (integral_parts hU).1]
  have hP : 0 ≤ ∫ ω, max (U ω) 0 ∂μ := integral_nonneg fun ω => le_max_right _ _
  have hN : 0 ≤ ∫ ω, max (-U ω) 0 ∂μ := integral_nonneg fun ω => le_max_right _ _
  have sN : Function.support (fun ω => max (-U ω) 0) = {ω | U ω < 0} := by
    ext ω
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra h'
      exact h (max_eq_right (by linarith [not_lt.1 h']))
    · intro h h'
      rw [max_eq_left (by linarith)] at h'
      linarith
  have sP : Function.support (fun ω => max (U ω) 0) = {ω | 0 < U ω} := by
    ext ω
    simp only [Function.mem_support, ne_eq, Set.mem_ofPred_eq]
    constructor
    · intro h
      by_contra h'
      exact h (max_eq_right (not_lt.1 h'))
    · intro h h'
      rw [max_eq_left h.le] at h'
      linarith
  have pN := integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => le_max_right (-U ω) 0) hU.neg_part
  have pP := integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall fun ω => le_max_right (U ω) 0) hU.pos_part
  rw [sN] at pN
  rw [sP] at pP
  refine ⟨⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [← pN]
    constructor <;> intro h <;> linarith
  · rw [← pP]
    constructor <;> intro h <;> linarith

/-- **For an integrable value $U$ and a human who sees the sign of $U$ and errs with probability
$e$, independently of $U$, deferring is at least as good as acting exactly when $e E|U| \le E[U^-]$,
as switching off exactly when $e E|U| \le E[U^+]$, and, for $E|U| > 0$, as both exactly when
$e \le \min(E[U^+], E[U^-]) / E|U|$.** A robot knows the law of the value $U$ of its action, an
integrable real random variable on a probability space, and can act, worth $E[U]$, switch itself
off, worth $0$, or defer to a human. The human sees the sign of $U$ and allows the action exactly
when $U \ge 0$, except that an error $X$, a random variable with values in
$\{\mathrm{true}, \mathrm{false}\}$, independent of $U$ and true with probability $e$, reverses its
judgement; deferring pays $U$ if the human allows the action and $0$ otherwise. Then deferring is at
least as good as acting exactly when $e E|U| \le E[U^-]$, and at least as good as switching off
exactly when $e E|U| \le E[U^+]$; for $E|U| > 0$ it is at least as good as both exactly when
$e \le \min(E[U^+], E[U^-]) / E|U|$.

Source: in substance, the off-switch game with a human who errs is in D. Hadfield-Menell, A. Dragan,
P. Abbeel and S. Russell, *The off-switch game*, IJCAI (2017); related: N. Soares, B. Fallenstein,
E. Yudkowsky and S. Armstrong, *Corrigibility*, AAAI Workshop on AI and Ethics (2015). Derived here:
the exact threshold for an error independent of the value. -/
theorem integral_deferPayoff_ge_iff (hU : Integrable U μ) (hX : Measurable X)
    (hind : IndepFun U X μ) (he : μ.real {ω | X ω = true} = e) :
    (∫ ω, U ω ∂μ ≤ ∫ ω, deferPayoff U X ω ∂μ ↔
        e * ∫ ω, |U ω| ∂μ ≤ ∫ ω, max (-U ω) 0 ∂μ) ∧
      (0 ≤ ∫ ω, deferPayoff U X ω ∂μ ↔ e * ∫ ω, |U ω| ∂μ ≤ ∫ ω, max (U ω) 0 ∂μ) ∧
      (0 < ∫ ω, |U ω| ∂μ → (max (∫ ω, U ω ∂μ) 0 ≤ ∫ ω, deferPayoff U X ω ∂μ ↔
        e ≤ min (∫ ω, max (U ω) 0 ∂μ) (∫ ω, max (-U ω) 0 ∂μ) / ∫ ω, |U ω| ∂μ)) := by
  obtain ⟨h1, h2⟩ := integral_parts hU
  rw [integral_deferPayoff hU hX hind he, h1, h2]
  set P := ∫ ω, max (U ω) 0 ∂μ
  set N := ∫ ω, max (-U ω) 0 ∂μ
  have hact : P - N ≤ (1 - e) * P - e * N ↔ e * (P + N) ≤ N := by
    constructor <;> intro h <;> linarith
  have hoff : 0 ≤ (1 - e) * P - e * N ↔ e * (P + N) ≤ P := by
    constructor <;> intro h <;> linarith
  refine ⟨hact, hoff, fun hA => ?_⟩
  rw [max_le_iff, hact, hoff, le_div_iff₀ hA, le_min_iff, mul_comm]
  tauto

end MathlibExt.GameTheory.OffSwitchGame

end
