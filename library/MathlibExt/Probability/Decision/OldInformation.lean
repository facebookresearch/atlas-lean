/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Decision.ValueOfInformation
public import MathlibExt.Probability.MarkovChain.TwoStateTransition
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# How old may information be

A state changes at random, and one learns today what it was $d$ steps ago: a cached page, an old
measurement. How much is this old information worth for a decision? Does its value only fade, or
does it end? Here the state is a stationary chain on $\{0, 1\}$ that moves from $0$ to $1$ with
probability $\alpha$ and from $1$ to $0$ with probability $\beta$, where $\alpha + \beta > 0$, and
action $1$ pays $u$ in state $1$ and $-w$ in state $0$ while action $0$ pays $0$, where $u + w > 0$.
We write $\pi = \alpha/(\alpha + \beta)$ for the stationary probability of state $1$,
$\kappa = 1 - \alpha - \beta$, and $\theta = w/(u + w)$ for the probability of state $1$ above which
action $1$ is better.

* `transitionMatrix`: the transition matrix of the chain.
* `oldInfoValue`: the value of knowing the state $d$ steps ago, the best mean payoff with this
  knowledge minus the best mean payoff of one fixed action, in the stationary chain.
* `transitionMatrix_pow`: after a $1$ the probability of state $1$ $d$ steps later is
  $\pi + \kappa^d(1 - \pi)$, after a $0$ it is $\pi - \kappa^d \pi$, and $(1 - \pi, \pi)$ is the
  stationary law.
* `oldInfoValue_eq`: the value of the state $d$ steps ago is $(u + w)(A + B - C)$ with
  $A = \pi\,(\pi + \kappa^d(1 - \pi) - \theta)^+$, $B = (1 - \pi)(\pi - \kappa^d\pi - \theta)^+$ and
  $C = (\pi - \theta)^+$; it is nonnegative, and for $\alpha, \beta \le 1$ it never increases with
  $d$, whatever the sign of $\kappa$.
* `oldInfoValue_pos_iff`: for $\alpha, \beta > 0$ the value is $0$ whenever
  $|\kappa|^d \le |\pi - \theta|$, so it ends after a finite age when $|\kappa| < 1$ and
  $\pi \ne \theta$; for $\kappa \ge 0$ it is positive exactly when
  $\kappa^d(1 - \pi) > \theta - \pi$ (if $\pi < \theta$) or $\kappa^d \pi > \pi - \theta$ (if
  $\pi > \theta$); and for $\pi = \theta$ it is $(u + w)|\kappa|^d \pi(1 - \pi)$.

**Reading.** Let $0 < \alpha, \beta \le 1$ and $|\kappa| < 1$, as for $0 < \alpha, \beta < 1$.
Information about the past of the state does not only lose value with age: for a decision between
two actions that is not a tie without information, $\pi \ne \theta$, it is worth $0$ after a finite
age, which means that the same action is best whatever the answer. This happens at the latest when
$|\kappa|^d \le |\pi - \theta|$, for $\kappa \ne 0$ from the age $\log|\pi - \theta|/\log|\kappa|$
on (not formalized), so the bound comes sooner when $|\kappa|$ is smaller and when the decision
without information is clearer. Only for a tie, $\pi = \theta$, and $\kappa \ne 0$ does old
information keep a positive value for ever, and this value tends to $0$. Example: for
$\alpha = 1/10$, $\beta = 1/5$ and $\theta = 1/2$ the probabilities of state $1$ after a $1$ at the
ages $0, 1, 2, 3, 4$ are $1, 4/5, 33/50, 281/500, 2467/5000$; the information is useful up to age
$3$ and worthless from age $4$ on (a test). Not claimed: more states, repeated decisions, the cost
of new information.

## References

* H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4, §5 (not read;
  unverified).
-/

@[expose] public section

namespace MathlibExt.Probability.Decision.OldInformation

open MathlibExt.Probability.Decision.ValueOfInformation Finset

/-- **Transition matrix of a chain on two states.** For reals $\alpha$ and $\beta$, the matrix $M$
with rows $(1 - \alpha, \alpha)$ and $(\beta, 1 - \beta)$, indexed by the states $0$ and $1$; for
$\alpha, \beta \in [0, 1]$ its entry $M_{e\omega}$ is the probability of a move from $e$ to
$\omega$. It is `MathlibExt.Probability.twoStateTransition`.

Source: introduced here as notation. -/
abbrev transitionMatrix (α β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := twoStateTransition α β

/-- **Value of knowing the state $d$ steps ago.** For reals $\alpha, \beta, u, w$ and an integer
$d \ge 0$, let $M$ be the transition matrix with rows $(1 - \alpha, \alpha)$ and
$(\beta, 1 - \beta)$ and $\pi = \alpha/(\alpha + \beta)$. Give the pair of the state $\omega$ now
and the state $e$ observed $d$ steps ago the weight $\pi_e (M^d)_{e\omega}$, with $\pi_1 = \pi$ and
$\pi_0 = 1 - \pi$, and let action $1$ pay $u$ in state $1$ and $-w$ in state $0$, action $0$ pay
$0$. The value is the sum over $e$ of the best weighted payoff given $e$, minus the best weighted
payoff of one fixed action. For $\alpha, \beta \in [0, 1]$ with $\alpha + \beta > 0$ the weights are
the probabilities of the states now and $d$ steps ago in the stationary chain, and the value is the
gain in best mean payoff.

Source: introduced here. -/
noncomputable def oldInfoValue (α β u w : ℝ) (d : ℕ) : ℝ :=
  evii Finset.univ Finset.univ_nonempty
    (fun ω e : Fin 2 ↦ (if e = 1 then α / (α + β) else 1 - α / (α + β)) *
      (transitionMatrix α β ^ d) e ω)
    (fun a ω : Fin 2 ↦ if a = 1 then (if ω = 1 then u else -w) else 0)

/-! ### The chain -/

/-- **For a chain on two states with $\alpha + \beta \ne 0$, the probability of state $1$ given the
state $d$ steps ago is $\pi + \kappa^d(1 - \pi)$ after a $1$ and $\pi - \kappa^d\pi$ after a $0$,
and $(1 - \pi, \pi)$ is a stationary law.** Let $\alpha, \beta$ be reals with $\alpha + \beta \ne 0$
and $M$ the matrix with rows $(1 - \alpha, \alpha)$ and $(\beta, 1 - \beta)$. We write
$\pi = \alpha/(\alpha + \beta)$, $\kappa = 1 - \alpha - \beta$. The matrix power gives the
transition probabilities and the invariant vector is a law when $\alpha, \beta \in [0, 1]$. Then for
every integer $d \ge 0$:

1. $(M^d)_{11} = \pi + \kappa^d (1 - \pi)$ and $(M^d)_{01} = \pi - \kappa^d \pi$;
2. every row of $M^d$ sums to $1$;
3. $(1 - \pi, \pi)\, M = (1 - \pi, \pi)$.

Source: derived here. -/
theorem transitionMatrix_pow {α β : ℝ} (h : α + β ≠ 0) (d : ℕ) :
    let π := α / (α + β)
    let κ := 1 - α - β
    (transitionMatrix α β ^ d) 1 1 = π + κ ^ d * (1 - π) ∧
    (transitionMatrix α β ^ d) 0 1 = π - κ ^ d * π ∧
    (∀ e, (transitionMatrix α β ^ d) e 0 + (transitionMatrix α β ^ d) e 1 = 1) ∧
    Matrix.vecMul ![1 - π, π] (transitionMatrix α β) = ![1 - π, π] := by
  intro π κ
  have hπ : α + κ * π = π := by simp only [π, κ]; field_simp; ring
  have t00 : transitionMatrix α β 0 0 = 1 - α := by simp [twoStateTransition]
  have t01 : transitionMatrix α β 0 1 = α := by simp [twoStateTransition]
  have t10 : transitionMatrix α β 1 0 = β := by simp [twoStateTransition]
  have t11 : transitionMatrix α β 1 1 = 1 - β := by simp [twoStateTransition]
  have key : ∀ d : ℕ, (transitionMatrix α β ^ d) 1 1 = π + κ ^ d * (1 - π) ∧
      (transitionMatrix α β ^ d) 0 1 = π - κ ^ d * π ∧
      (∀ e, (transitionMatrix α β ^ d) e 0 + (transitionMatrix α β ^ d) e 1 = 1) := by
    intro d
    induction d with
    | zero => simp [Matrix.one_apply]
    | succ d ih =>
      obtain ⟨h1, h0, hrow⟩ := ih
      have hstep : ∀ e, (transitionMatrix α β ^ (d + 1)) e 1 =
          α + κ * (transitionMatrix α β ^ d) e 1 := by
        intro e
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, t01, t11]
        have := hrow e
        simp only [κ]
        linear_combination α * this
      refine ⟨?_, ?_, fun e ↦ ?_⟩
      · rw [hstep, h1, pow_succ]; linear_combination hπ
      · rw [hstep, h0, pow_succ]; linear_combination hπ
      · rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, t00,
          t01, t10, t11]
        linear_combination hrow e
  obtain ⟨h1, h0, hrow⟩ := key d
  refine ⟨h1, h0, hrow, ?_⟩
  ext k
  fin_cases k
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, t00, t10]
    simp only [π]; field_simp; ring
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, t01, t11]
    simp only [π]; field_simp; ring

/-! ### The value of old information -/

-- The largest of two values over the actions `0` and `1`.
private theorem sup'_fin_two (h : (univ : Finset (Fin 2)).Nonempty) (f : Fin 2 → ℝ) :
    univ.sup' h f = max (f 0) (f 1) := by
  refine le_antisymm (sup'_le _ _ fun a _ ↦ ?_) (max_le (le_sup' f (mem_univ 0))
    (le_sup' f (mem_univ 1)))
  fin_cases a
  · exact le_max_left _ _
  · exact le_max_right _ _

-- `max 0 (c x) = c max x 0` for `c ≥ 0`.
private theorem max_zero_mul {c x : ℝ} (hc : 0 ≤ c) : max 0 (c * x) = c * max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc h), max_eq_right h, mul_zero]
  · rw [max_eq_right (mul_nonneg hc h), max_eq_left h]

-- The value of old information through the probabilities `p₁` and `p₀` of state `1` after the
-- observations `1` and `0`.
private theorem oldInfoValue_eq_aux {α β u w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (huw : 0 < u + w) (d : ℕ) :
    oldInfoValue α β u w d = (u + w) * (α / (α + β) *
      max ((transitionMatrix α β ^ d) 1 1 - w / (u + w)) 0 +
      (1 - α / (α + β)) * max ((transitionMatrix α β ^ d) 0 1 - w / (u + w)) 0 -
      max (α / (α + β) - w / (u + w)) 0) := by
  obtain ⟨h1, h0, hrow, -⟩ := transitionMatrix_pow hαβ.ne' d
  set π := α / (α + β) with hπ
  set θ := w / (u + w) with hθ
  set p₁ := (transitionMatrix α β ^ d) 1 1 with hp₁
  set p₀ := (transitionMatrix α β ^ d) 0 1 with hp₀
  have hq₁ : (transitionMatrix α β ^ d) 1 0 = 1 - p₁ := by linarith [hrow 1]
  have hq₀ : (transitionMatrix α β ^ d) 0 0 = 1 - p₀ := by linarith [hrow 0]
  have hπ0 : 0 ≤ π := div_nonneg hα hαβ.le
  have hπ1 : 0 ≤ 1 - π := by
    rw [hπ, sub_nonneg, div_le_one hαβ]; linarith
  have hmean : (1 - π) * p₀ + π * p₁ = π := by rw [h0, h1]; ring
  have hlin : ∀ p : ℝ, p * u - (1 - p) * w = (u + w) * (p - θ) := by
    intro p; rw [hθ]; field_simp; ring
  unfold oldInfoValue evii informedValue commitValue
  simp only [sup'_fin_two, Fin.sum_univ_two, Fin.isValue,
    show ((0 : Fin 2) = 1) = False from by decide, ite_true, ite_false, mul_zero, add_zero, hq₁,
    hq₀]
  rw [← hπ, ← hp₀, ← hp₁]
  have e0 : (1 - π) * (1 - p₀) * -w + π * (1 - p₁) * -w + ((1 - π) * p₀ * u + π * p₁ * u) =
      (u + w) * (π - θ) := by
    linear_combination (1 - π) * hlin p₀ + π * hlin p₁ + (u + w) * hmean
  have e1 : (1 - π) * (1 - p₀) * -w + (1 - π) * p₀ * u = ((1 - π) * (u + w)) * (p₀ - θ) := by
    linear_combination (1 - π) * hlin p₀
  have e2 : π * (1 - p₁) * -w + π * p₁ * u = (π * (u + w)) * (p₁ - θ) := by
    linear_combination π * hlin p₁
  rw [e0, e1, e2, max_zero_mul (mul_nonneg hπ1 huw.le), max_zero_mul (mul_nonneg hπ0 huw.le),
    max_zero_mul huw.le]
  ring

/-! ### The hinge form -/

-- The value divided by `u + w`, as a function of `t = κ^d`.
private noncomputable def hinge (π θ t : ℝ) : ℝ :=
  π * max (π + t * (1 - π) - θ) 0 + (1 - π) * max (π - t * π - θ) 0 - max (π - θ) 0

-- For `t ≥ 0` and `π ≤ θ` only the observation `1` can change the decision.
private theorem hinge_of_le {π θ t : ℝ} (h0 : 0 ≤ π) (ht : 0 ≤ t) (h : π ≤ θ) :
    hinge π θ t = π * max (t * (1 - π) - (θ - π)) 0 := by
  unfold hinge
  rw [max_eq_right (by nlinarith : π - t * π - θ ≤ 0), max_eq_right (by linarith : π - θ ≤ 0)]
  ring_nf

-- For `t ≥ 0` and `θ < π` only the observation `0` can change the decision.
private theorem hinge_of_lt {π θ t : ℝ} (h1 : π ≤ 1) (ht : 0 ≤ t) (h : θ < π) :
    hinge π θ t = (1 - π) * max (t * π - (π - θ)) 0 := by
  unfold hinge
  rw [max_eq_left (by nlinarith : 0 ≤ π + t * (1 - π) - θ), max_eq_left (by linarith : 0 ≤ π - θ)]
  rcases le_total 0 (π - t * π - θ) with h2 | h2
  · rw [max_eq_left h2, max_eq_right (by linarith : t * π - (π - θ) ≤ 0)]; ring
  · rw [max_eq_right h2, max_eq_left (by linarith : 0 ≤ t * π - (π - θ))]; ring

-- When `|t| ≤ |π - θ|` no observation changes the decision.
private theorem hinge_eq_zero {π θ t : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) (ht : |t| ≤ |π - θ|) :
    hinge π θ t = 0 := by
  unfold hinge
  rcases lt_trichotomy π θ with h | h | h
  · rw [abs_of_neg (by linarith : π - θ < 0)] at ht
    have hta := abs_le.1 (show |t| ≤ θ - π by linarith)
    rw [max_eq_right (by nlinarith : π + t * (1 - π) - θ ≤ 0),
      max_eq_right (by nlinarith : π - t * π - θ ≤ 0), max_eq_right (by linarith : π - θ ≤ 0)]
    ring
  · subst h
    rw [sub_self, abs_zero] at ht
    have : t = 0 := abs_nonpos_iff.1 ht
    subst this
    simp
  · rw [abs_of_pos (by linarith : 0 < π - θ)] at ht
    have hta := abs_le.1 ht
    rw [max_eq_left (by nlinarith : 0 ≤ π + t * (1 - π) - θ),
      max_eq_left (by nlinarith : 0 ≤ π - t * π - θ), max_eq_left (by linarith : 0 ≤ π - θ)]
    ring

-- When the decision without information is a tie, the value is `π (1 - π) |t|`.
private theorem hinge_of_eq {π t : ℝ} (h0 : 0 ≤ π) (h1 : π ≤ 1) :
    hinge π π t = π * (1 - π) * |t| := by
  unfold hinge
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h, max_eq_left (by nlinarith), max_eq_right (by nlinarith), sub_self,
      max_self]
    ring
  · rw [abs_of_nonpos h, max_eq_right (by nlinarith), max_eq_left (by nlinarith), sub_self,
      max_self]
    ring

-- The value is `u + w` times the hinge form at `t = κ^d`.
private theorem oldInfoValue_eq_hinge {α β u w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (huw : 0 < u + w) (d : ℕ) :
    oldInfoValue α β u w d = (u + w) * hinge (α / (α + β)) (w / (u + w)) ((1 - α - β) ^ d) := by
  obtain ⟨h1, h0, -, -⟩ := transitionMatrix_pow hαβ.ne' d
  rw [oldInfoValue_eq_aux hα hβ hαβ huw d, hinge, h1, h0]

/-- **In a stationary chain on two states, the value of knowing the state $d$ steps ago for a
decision with threshold $\theta$ is $(u + w)(A + B - C)$ with
$A = \pi(\pi + \kappa^d(1 - \pi) - \theta)^+$, $B = (1 - \pi)(\pi - \kappa^d\pi - \theta)^+$ and
$C = (\pi - \theta)^+$; it is nonnegative, and for $\alpha, \beta \le 1$ it never increases with
$d$.**
Let $\alpha, \beta \ge 0$ with $\alpha + \beta > 0$; when $\alpha, \beta \le 1$ they are the
probabilities of the moves $0 \to 1$ and $1 \to 0$ of a chain on $\{0, 1\}$ with transition matrix
$M$, and the chain is stationary when its state has the law $(1 - \pi, \pi)$. Action $1$ pays $u$ in
state $1$ and $-w$ in state $0$, action $0$ pays $0$, and $u + w > 0$. The value of the state $d$
steps ago is the best mean payoff when the action may depend on that state, minus the best mean
payoff of one fixed action, the states now and $d$ steps ago having the joint weights
$\pi_e (M^d)_{e\omega}$ with $\pi_1 = \pi$ and $\pi_0 = 1 - \pi$. We write
$\pi = \alpha/(\alpha + \beta)$, $\kappa = 1 - \alpha - \beta$ and $\theta = w/(u + w)$. Then for
every integer $d \ge 0$:

1. the value equals $(u + w)(A + B - C)$ with $A = \pi\,(\pi + \kappa^d(1 - \pi) - \theta)^+$,
   $B = (1 - \pi)(\pi - \kappa^d\pi - \theta)^+$ and $C = (\pi - \theta)^+$, where
   $x^+ = \max(x, 0)$;
2. the value is nonnegative;
3. if $\alpha \le 1$ and $\beta \le 1$, then for all integers $d \le d'$ the value for $d'$ is at
   most the value for $d$, whatever the sign of $\kappa$.

Source: derived here, except that item 2 is a case of the fact that information does not lower the
best mean payoff: H. Raiffa and R. Schlaifer, *Applied Statistical Decision Theory* (1961), ch. 4,
§5 (not read; unverified). -/
theorem oldInfoValue_eq {α β u w : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : 0 < α + β)
    (huw : 0 < u + w) (d : ℕ) :
    let π := α / (α + β)
    let κ := 1 - α - β
    let θ := w / (u + w)
    oldInfoValue α β u w d = (u + w) * (π * max (π + κ ^ d * (1 - π) - θ) 0 +
      (1 - π) * max (π - κ ^ d * π - θ) 0 - max (π - θ) 0) ∧
    0 ≤ oldInfoValue α β u w d ∧
    (α ≤ 1 → β ≤ 1 → Antitone (oldInfoValue α β u w)) := by
  intro π κ θ
  have hπ0 : 0 ≤ π := div_nonneg hα hαβ.le
  have hπ1 : π ≤ 1 := by simp only [π]; rw [div_le_one hαβ]; linarith
  refine ⟨?_, evii_nonneg, fun hα1 hβ1 ↦ antitone_nat_of_succ_le fun d ↦ ?_⟩
  · rw [oldInfoValue_eq_hinge hα hβ hαβ huw d, hinge]
  · rw [oldInfoValue_eq_aux hα hβ hαβ huw (d + 1), oldInfoValue_eq_aux hα hβ hαβ huw d]
    refine mul_le_mul_of_nonneg_left ?_ huw.le
    -- the state `d + 1` steps ago is the state `d` steps ago passed through one more step
    set p₀ := (transitionMatrix α β ^ d) 0 1 with hp₀
    set p₁ := (transitionMatrix α β ^ d) 1 1 with hp₁
    have t00 : transitionMatrix α β 0 0 = 1 - α := by simp [twoStateTransition]
    have t01 : transitionMatrix α β 0 1 = α := by simp [twoStateTransition]
    have t10 : transitionMatrix α β 1 0 = β := by simp [twoStateTransition]
    have t11 : transitionMatrix α β 1 1 = 1 - β := by simp [twoStateTransition]
    have s₀ : (transitionMatrix α β ^ (d + 1)) 0 1 = α * p₁ + (1 - α) * p₀ := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, t00, t01]
      ring
    have s₁ : (transitionMatrix α β ^ (d + 1)) 1 1 = β * p₀ + (1 - β) * p₁ := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, t10, t11]
    rw [s₀, s₁]
    -- convexity of `x ↦ max (x - θ) 0`
    have conv : ∀ l a b : ℝ, 0 ≤ l → l ≤ 1 →
        max (l * a + (1 - l) * b - θ) 0 ≤ l * max (a - θ) 0 + (1 - l) * max (b - θ) 0 := by
      intro l a b hl0 hl1
      have ha := mul_le_mul_of_nonneg_left (le_max_left (a - θ) 0) hl0
      have hb := mul_le_mul_of_nonneg_left (le_max_left (b - θ) 0) (sub_nonneg.2 hl1)
      refine max_le (by linarith) ?_
      have := mul_nonneg hl0 (le_max_right (a - θ) 0)
      have := mul_nonneg (sub_nonneg.2 hl1) (le_max_right (b - θ) 0)
      linarith
    have A := mul_le_mul_of_nonneg_left (conv β p₀ p₁ hβ hβ1) hπ0
    have B := mul_le_mul_of_nonneg_left (conv α p₁ p₀ hα hα1) (sub_nonneg.2 hπ1)
    -- stationarity: `π β = (1 - π) α`
    have hstat : π * β = (1 - π) * α := by simp only [π]; field_simp; ring
    have key : π * (β * max (p₀ - θ) 0 + (1 - β) * max (p₁ - θ) 0) +
        (1 - π) * (α * max (p₁ - θ) 0 + (1 - α) * max (p₀ - θ) 0) =
        π * max (p₁ - θ) 0 + (1 - π) * max (p₀ - θ) 0 := by
      linear_combination (max (p₀ - θ) 0 - max (p₁ - θ) 0) * hstat
    linarith

/-- **In a stationary chain on two states with $\alpha, \beta > 0$, the value of knowing the state
$d$ steps ago is $0$ whenever $|\kappa|^d \le |\pi - \theta|$, so it ends after a finite age when
$|\kappa| < 1$ and $\pi \ne \theta$; for $\kappa \ge 0$ it is positive exactly when
$\kappa^d(1 - \pi) > \theta - \pi$ (if $\pi < \theta$) or $\kappa^d\pi > \pi - \theta$ (if
$\pi > \theta$); for $\pi = \theta$ it is $(u + w)|\kappa|^d \pi(1 - \pi)$.** Let
$\alpha, \beta \ge 0$ with $\alpha + \beta > 0$; when $\alpha, \beta \le 1$ they are the
probabilities of the moves $0 \to 1$ and $1 \to 0$ of a chain on $\{0, 1\}$ with transition matrix
$M$, and the chain is stationary when its state has the law $(1 - \pi, \pi)$. Action $1$ pays $u$ in
state $1$ and $-w$ in state $0$, action $0$ pays $0$, and $u + w > 0$. The value of the state $d$
steps ago is the best mean payoff when the action may depend on that state, minus the best mean
payoff of one fixed action, the states now and $d$ steps ago having the joint weights
$\pi_e (M^d)_{e\omega}$ with $\pi_1 = \pi$ and $\pi_0 = 1 - \pi$. We write
$\pi = \alpha/(\alpha + \beta)$, $\kappa = 1 - \alpha - \beta$ and $\theta = w/(u + w)$. Assume
$\alpha > 0$ and $\beta > 0$. Then for every integer $d \ge 0$:

1. if $|\kappa|^d \le |\pi - \theta|$, the value is $0$;
2. if $|\kappa| < 1$ and $\pi \ne \theta$, there is an age $d_0$ such that the value is $0$ for
   every $d \ge d_0$;
3. if $\kappa \ge 0$ and $\pi < \theta$, the value is positive if and only if
   $\kappa^d (1 - \pi) > \theta - \pi$;
4. if $\kappa \ge 0$ and $\pi > \theta$, the value is positive if and only if
   $\kappa^d \pi > \pi - \theta$;
5. if $\pi = \theta$, the value is $(u + w)\,|\kappa|^d\, \pi (1 - \pi)$.

Source: derived here. -/
theorem oldInfoValue_pos_iff {α β u w : ℝ} (hα : 0 < α) (hβ : 0 < β) (huw : 0 < u + w)
    (d : ℕ) :
    let π := α / (α + β)
    let κ := 1 - α - β
    let θ := w / (u + w)
    (|κ| ^ d ≤ |π - θ| → oldInfoValue α β u w d = 0) ∧
    (|κ| < 1 → π ≠ θ → ∃ d₀, ∀ d ≥ d₀, oldInfoValue α β u w d = 0) ∧
    (0 ≤ κ → π < θ → (0 < oldInfoValue α β u w d ↔ θ - π < κ ^ d * (1 - π))) ∧
    (0 ≤ κ → θ < π → (0 < oldInfoValue α β u w d ↔ π - θ < κ ^ d * π)) ∧
    (π = θ → oldInfoValue α β u w d = (u + w) * |κ| ^ d * π * (1 - π)) := by
  intro π κ θ
  have hαβ : 0 < α + β := by linarith
  have hπ0 : 0 < π := div_pos hα hαβ
  have hπ1 : π < 1 := by simp only [π]; rw [div_lt_one hαβ]; linarith
  have hval : ∀ d, oldInfoValue α β u w d = (u + w) * hinge π θ (κ ^ d) :=
    oldInfoValue_eq_hinge hα.le hβ.le hαβ huw
  have hzero : ∀ d, |κ| ^ d ≤ |π - θ| → oldInfoValue α β u w d = 0 := by
    intro d hd
    rw [hval, hinge_eq_zero hπ0.le hπ1.le (by rwa [abs_pow]), mul_zero]
  refine ⟨hzero d, fun hκ hne ↦ ?_, fun hκ h ↦ ?_, fun hκ h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨d₀, hd₀⟩ := exists_pow_lt_of_lt_one (abs_pos.2 (sub_ne_zero.2 hne)) hκ
    exact ⟨d₀, fun d hd ↦ hzero d ((pow_le_pow_of_le_one (abs_nonneg κ) hκ.le hd).trans
      hd₀.le)⟩
  · rw [hval, hinge_of_le hπ0.le (pow_nonneg hκ d) h.le]
    constructor
    · intro hpos
      by_contra hle
      push Not at hle
      rw [max_eq_right (by linarith), mul_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      rw [max_eq_left (by linarith)]
      exact mul_pos huw (mul_pos hπ0 (by linarith))
  · rw [hval, hinge_of_lt hπ1.le (pow_nonneg hκ d) h]
    constructor
    · intro hpos
      by_contra hle
      push Not at hle
      rw [max_eq_right (by linarith), mul_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · intro hlt
      rw [max_eq_left (by linarith)]
      exact mul_pos huw (mul_pos (by linarith) (by linarith))
  · rw [hval, h, hinge_of_eq (h ▸ hπ0.le) (h ▸ hπ1.le), abs_pow]
    ring

end MathlibExt.Probability.Decision.OldInformation
