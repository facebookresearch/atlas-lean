/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Analysis.SpecialFunctions.LogSumExp
public import MathlibExt.Analysis.SpecialFunctions.ArtanhBounds
public import CSLibExt.Bioinformatics.Motifs.GoodWord
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import MathlibExt.Probability.FiniteStatisticalDistance
import MathlibExt.Probability.FiniteTransport
import MathlibExt.Probability.MarkovChain.TotalVariationMixingTime

/-!
# When a two-player game has exactly one logit equilibrium

Two players choose with the softmax of their mean payoffs at positive temperatures: noisy or
regularized players, or two models trained against each other with an entropy bonus. When is there
exactly one such equilibrium, do alternating or simultaneous updates find it, and when do they not?
The first player has a finite nonempty set $X$ of actions and the payoffs $A(x, y)$, the second a
finite nonempty set $Y$ and the payoffs $B(x, y)$; both know $A$, $B$ and the temperatures
$\beta_1, \beta_2 > 0$, and a mixed action is a vector of weights on the actions. The logit response
of the first player to a mixed action $q$ of the second is $\mathrm{softmax}(Aq/\beta_1)$, with
$(Aq)(x) = \sum_y A(x, y) q(y)$, and that of the second player to $p$ is
$\mathrm{softmax}(B^\top p/\beta_2)$, with $(B^\top p)(y) = \sum_x B(x, y) p(x)$. The total
variation distance is $\mathrm{TV}(q, q') = \frac12 \sum_y |q(y) - q'(y)|$, and the interaction
$I(A)$ of a payoff matrix is the largest value of $|A(x, y) - A(x', y) - A(x, y') + A(x', y')|$; it
is $0$ when $A(x, y)$ is a function of $x$ plus a function of $y$.

* `interaction`: the interaction $I(A)$.
* `logitResponse`: the logit response $\mathrm{softmax}(Aq/\beta)$.
* `IsLogitEquilibrium`: $p = \mathrm{softmax}(Aq/\beta_1)$ and
  $q = \mathrm{softmax}(B^\top p/\beta_2)$.
* `softmax_step`: for a finite nonempty set and vectors $u, v$,
  $\mathrm{TV}(\mathrm{softmax}(u), \mathrm{softmax}(v)) \le \tanh(s/4) \le s/4$, where $s$ is the
  largest value minus the smallest value of $u - v$; and for $\beta > 0$ and $q, q'$ with the same
  total, the logit responses are at total variation distance at most
  $\tanh(I(A)\,\mathrm{TV}(q, q')/(4\beta)) \le I(A)\,\mathrm{TV}(q, q')/(4\beta)$.
* `one_equilibrium`: for $\beta_1, \beta_2 > 0$ with $I(A)\,I(B) < 16\beta_1\beta_2$, there is
  exactly one logit equilibrium $(p^*, q^*)$; with $\kappa = I(A)I(B)/(16\beta_1\beta_2)$, after $k$
  alternating rounds from any $q_0$ of total mass $1$ the second player's mixed action is within
  $\kappa^k\,\mathrm{TV}(q_0, q^*)$ of $q^*$ and the first player's within
  $I(A)/(4\beta_1)\cdot\kappa^k\,\mathrm{TV}(q_0, q^*)$ of $p^*$, and after $2k$ simultaneous
  updates from $(p_0, q_0)$ of total mass $1$ each the two players are within
  $\kappa^k\,\mathrm{TV}(p_0, p^*)$ and $\kappa^k\,\mathrm{TV}(q_0, q^*)$.
* `coordination_game`: for $c > 0$ and $\beta > 0$, in the game of two actions that pays both
  players $c$ when their actions agree, $I(A) = I(B) = 2c$; at the temperature $\beta$ for both
  players, $(\tfrac12, \tfrac12)$ is the only logit equilibrium when $c \le 2\beta$, and there are
  at least three when $c > 2\beta$.
* `zero_sum_game`: for $\beta_1, \beta_2 > 0$ and payoffs with $I(A + B) = 0$, which means that
  $A + B$ is a function of $x$ plus a function of $y$ (for instance $B = -A$), there is exactly one
  logit equilibrium.
* `matching_pennies`: in the game of two actions where the first player receives $c$ and the second
  $-c$ when the actions agree, for $\beta > 0$ and $a = \tanh(ca/(2\beta))$, simultaneous updates
  from $((1 + a)/2, (1 - a)/2)$ for the first player and $(\tfrac12, \tfrac12)$ for the second
  return to this start every $4$ steps, the two total variation distances to $(\tfrac12, \tfrac12)$
  add up to $|a|/2$ at every step, and $(\tfrac12, \tfrac12)$ for both players is the only logit
  equilibrium.

**Reading.** For finite nonempty action sets and payoffs with values in $[0, 1]$, $I(A) \le 2$ and
$I(B) \le 2$, so for the temperature $\beta > \tfrac12$ for both players there is exactly one logit
equilibrium, and alternating rounds approach it with the ratio $\kappa \le 1/(4\beta^2) < 1$. In the
game of two actions that pays both players $1$ when their actions agree, at the temperature $\beta =
0.4$ for both players, $I(A)\,I(B) = 4 > 16\beta^2 = 2.56$, and besides $(\tfrac12, \tfrac12)$ there
are logit equilibria with $p = q = ((1 \pm a)/2, (1 \mp a)/2)$ for some $0 < a < 1$. The constant
$16$ cannot be replaced by a larger one: for $c > 2\beta > 0$ that game with the payoff $c$ has
$I(A)\,I(B) = 4c^2$, which is as close to $16\beta^2$ as one wishes, and at least three logit
equilibria; at $c = 2\beta$, where $I(A)\,I(B) = 16\beta^2$, it still has exactly one. In matching
pennies with $c > 2\beta > 0$, for which a real $a \ne 0$ with $a = \tanh(ca/(2\beta))$ exists,
simultaneous updates from $((1 + a)/2, (1 - a)/2)$ for the first player and $(\tfrac12, \tfrac12)$
for the second never approach $(\tfrac12, \tfrac12)$, the only logit equilibrium, although the game
is zero-sum.

**Not claimed:** games with more than two players, mixed actions estimated from samples,
temperatures that change with time, and the updates in zero-sum games other than matching pennies.

## References

* R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for normal form games*, Games and
  Economic Behavior 10 (1995), 6–38 (not read; unverified).
* [R. Munos et al., *Nash Learning from Human Feedback* (Section 3)][munos2024nash] (not read;
  unverified).
-/

@[expose] public section

open Finset Real
open MathlibExt.Probability.MarkovMixing (tvDist)
open MathlibExt.Probability.FiniteTransport (tvDist_nonneg)
open Cslib.Bioinformatics.Motifs.PWM.GoodWord (spread)

namespace Cslib.GameTheory.LogitEquilibriumUniqueness

variable {X Y : Type*}

/-- **Interaction of a payoff matrix.** For finite sets $X$ and $Y$ and a payoff matrix $A : X
\times Y \to \mathbb{R}$, the interaction is $$I(A) = \max_{x, x' \in X,\ y, y' \in Y} |A(x, y) -
A(x', y) - A(x, y') + A(x', y')|,$$ the largest change of a payoff difference between two actions of
the first player when the second player changes action, and $I(A) = 0$ when one of the sets is
empty. It is $0$ when $A(x, y) = f(x) + g(y)$ for some functions $f$ and $g$. When $X$ or $Y$ is
infinite, $I(A)$ is the supremum of these numbers, read as $0$ when they are not bounded above.
Source: introduced here. -/
noncomputable def interaction (A : X → Y → ℝ) : ℝ :=
  ⨆ i : (X × X) × (Y × Y), |A i.1.1 i.2.1 - A i.1.2 i.2.1 - A i.1.1 i.2.2 + A i.1.2 i.2.2|

/-- **Logit response.** For finite sets $X$ and $Y$, a payoff matrix $A : X \times Y \to
\mathbb{R}$, a temperature $\beta$ and a vector $q$ of weights on $Y$, the logit response is the
vector on $X$ $$\mathrm{softmax}(Aq/\beta)(x) = \frac{e^{(Aq)(x)/\beta}}{\sum_{x'}
e^{(Aq)(x')/\beta}}, \qquad (Aq)(x) = \sum_y A(x, y) q(y).$$ At $\beta = 0$ all logits are read as
zero. For nonempty $X$ the response is then uniform, and for $\beta > 0$ and a mixed action $q$ it
gives probabilities proportional to the exponentials of mean payoff divided by $\beta$; for empty
$X$ it is the empty vector. Source: the logit response of the logit quantal response equilibria of
R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for normal form games*, Games and
Economic Behavior 10 (1995), 6–38 (not read; unverified). -/
noncomputable def logitResponse [Fintype X] [Fintype Y] (A : X → Y → ℝ) (β : ℝ) (q : Y → ℝ) :
    X → ℝ :=
  softmax fun x => (∑ y, A x y * q y) / β

/-- **Logit equilibrium.** For finite sets $X$ and $Y$ of actions, payoff matrices $A$ and $B$ on $X
\times Y$ of the first and of the second player, temperatures $\beta_1$ and $\beta_2$, a vector $p$
on $X$ and a vector $q$ on $Y$, the pair $(p, q)$ is a logit equilibrium when each is the logit
response to the other, a quotient by a temperature $0$ being read as $0$: $$p =
\mathrm{softmax}(Aq/\beta_1), \qquad q = \mathrm{softmax}(B^\top p/\beta_2),$$ with $(Aq)(x) =
\sum_y A(x, y) q(y)$ and $(B^\top p)(y) = \sum_x B(x, y) p(x)$. Source: the logit quantal response
equilibrium of R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for normal form
games*, Games and Economic Behavior 10 (1995), 6–38 (not read; unverified). -/
def IsLogitEquilibrium [Fintype X] [Fintype Y] (A B : X → Y → ℝ) (β₁ β₂ : ℝ) (p : X → ℝ)
    (q : Y → ℝ) : Prop :=
  p = logitResponse A β₁ q ∧ q = logitResponse (fun y x => B x y) β₂ p

-- Distance zero means equality.
private lemma eq_of_tvDist_eq_zero {S : Type*} [Fintype S] {μ ν : S → ℝ} (h : tvDist μ ν = 0) :
    μ = ν := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two] at h
  have h0 : ∑ x, |μ x - ν x| = 0 := by linarith
  funext x
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).1 h0 x (mem_univ x)
  linarith [abs_eq_zero.1 this]

-- Every difference of two values is at most the spread.
private lemma le_spread [Fintype X] [Nonempty X] (w : X → ℝ) (x x' : X) :
    w x - w x' ≤ spread w := by
  have h1 := le_sup' w (mem_univ x)
  have h2 := inf'_le w (mem_univ x')
  rw [spread, Fintype.oscillation]
  linarith

-- The spread is nonnegative.
private lemma spread_nonneg [Fintype X] [Nonempty X] (w : X → ℝ) : 0 ≤ spread w := by
  obtain ⟨x⟩ := ‹Nonempty X›
  linarith [le_spread w x x]

-- The interaction is nonnegative.
private lemma interaction_nonneg (A : X → Y → ℝ) : 0 ≤ interaction A :=
  Real.iSup_nonneg fun _ => abs_nonneg _

-- Every difference of differences is at most the interaction.
private lemma abs_le_interaction [Finite X] [Finite Y] (A : X → Y → ℝ) (x x' : X) (y y' : Y) :
    |A x y - A x' y - A x y' + A x' y'| ≤ interaction A :=
  le_ciSup (Finite.bddAbove_range fun i : (X × X) × (Y × Y) =>
    |A i.1.1 i.2.1 - A i.1.2 i.2.1 - A i.1.1 i.2.2 + A i.1.2 i.2.2|) ((x, x'), (y, y'))

-- The interaction does not depend on which player is the first.
private lemma interaction_swap [Finite X] [Finite Y] (B : X → Y → ℝ) :
    interaction (fun y x => B x y) = interaction B := by
  apply le_antisymm
  · refine Real.iSup_le (fun i => ?_) (interaction_nonneg B)
    have h := abs_le_interaction B i.2.1 i.2.2 i.1.1 i.1.2
    calc |B i.2.1 i.1.1 - B i.2.1 i.1.2 - B i.2.2 i.1.1 + B i.2.2 i.1.2|
        = |B i.2.1 i.1.1 - B i.2.2 i.1.1 - B i.2.1 i.1.2 + B i.2.2 i.1.2| := by ring_nf
      _ ≤ interaction B := h
  · refine Real.iSup_le (fun i => ?_) (interaction_nonneg _)
    have h := abs_le_interaction (fun y x => B x y) i.2.1 i.2.2 i.1.1 i.1.2
    calc |B i.1.1 i.2.1 - B i.1.2 i.2.1 - B i.1.1 i.2.2 + B i.1.2 i.2.2|
        = |B i.1.1 i.2.1 - B i.1.1 i.2.2 - B i.1.2 i.2.1 + B i.1.2 i.2.2| := by ring_nf
      _ ≤ interaction (fun y x => B x y) := h

-- One softmax step: the total variation is at most `tanh` of a quarter of the spread.
private lemma tvDist_softmax_le [Fintype X] [Nonempty X] (u v : X → ℝ) :
    tvDist (softmax u) (softmax v) ≤ tanh (spread (u - v) / 4) := by
  have ho := spread_nonneg (u - v)
  set o := spread (u - v) with hodef
  set s := exp (o / 2) with hs
  have hs1 : 1 ≤ s := one_le_exp (by linarith)
  have htanh : tanh (o / 4) = (s - 1) / (s + 1) := by
    rw [tanh_eq_one_sub_two_div, show 2 * (o / 4) = o / 2 by ring, ← hs]
    field_simp
    ring
  set p := softmax v with hp
  set q := softmax u with hq
  set r : X → ℝ := fun x => exp (u x - v x) with hr
  have hp0 : ∀ x, 0 < p x := fun x => softmax_pos v x
  have hr0 : ∀ x, 0 < r x := fun x => exp_pos _
  have hpr : ∀ x, p x * r x = exp (u x) / ∑ y, exp (v y) := fun x => by
    simp only [hp, hr, softmax]
    rw [div_mul_eq_mul_div, ← exp_add, add_sub_cancel]
  set Z := ∑ y, p y * r y with hZ
  have hZ' : Z = (∑ y, exp (u y)) / ∑ y, exp (v y) := by
    rw [hZ, sum_congr rfl fun y _ => hpr y, ← sum_div]
  have hZ0 : 0 < Z := sum_pos (fun y _ => mul_pos (hp0 y) (hr0 y)) univ_nonempty
  have hqx : ∀ x, q x = p x * r x / Z := fun x => by
    rw [hpr, hZ', hq, softmax]
    have h1 := sum_exp_pos u
    have h2 := sum_exp_pos v
    field_simp
  have hsum : ∑ x, q x = ∑ x, p x := by rw [hq, hp, sum_softmax, sum_softmax]
  rw [MathlibExt.Probability.TotalVariationMixing.tvDist_eq_sum_filter_le_sub hsum]
  set S := univ.filter fun x => p x ≤ q x with hS
  set a := ∑ x ∈ S, p x with ha
  set Ar := ∑ x ∈ S, p x * r x with hAr
  set Br := ∑ x ∈ univ.filter (fun x => ¬ p x ≤ q x), p x * r x with hBr
  have hZsplit : Z = Ar + Br := by
    rw [hZ, hAr, hBr]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have hpsplit : a + ∑ x ∈ univ.filter (fun x => ¬ p x ≤ q x), p x = 1 := by
    rw [ha, sum_filter_add_sum_filter_not, hp, sum_softmax]
  have hqS : ∑ x ∈ S, q x = Ar / Z := by
    rw [hAr, sum_div]; exact sum_congr rfl fun x _ => hqx x
  have hTV : ∑ x ∈ S, (q x - p x) = Ar / Z - a := by
    rw [sum_sub_distrib, hqS]
  rw [hTV, htanh]
  obtain ⟨x₀, -, hx₀⟩ := exists_min_image univ (fun x => u x - v x) univ_nonempty
  set m := r x₀ with hm
  have hm0 : 0 < m := hr0 x₀
  have hlow : ∀ x, m ≤ r x := fun x => exp_le_exp.2 (hx₀ x (mem_univ x))
  have hhigh : ∀ x, r x ≤ s ^ 2 * m := fun x => by
    have h1 : u x - v x ≤ (u x₀ - v x₀) + o := by
      have := le_spread (u - v) x x₀
      change u x - v x - (u x₀ - v x₀) ≤ o at this
      linarith
    have h2 : s ^ 2 = exp o := by rw [hs, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h2, hm, hr, ← exp_add]
    exact exp_le_exp.2 (by linarith)
  have ha0 : 0 ≤ a := sum_nonneg fun x _ => (hp0 x).le
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ x ∈ univ.filter (fun x => ¬ p x ≤ q x), p x := sum_nonneg fun x _ => (hp0 x).le
    linarith
  have hAr0 : 0 ≤ Ar := sum_nonneg fun x _ => (mul_pos (hp0 x) (hr0 x)).le
  have hBr0 : 0 ≤ Br := sum_nonneg fun x _ => (mul_pos (hp0 x) (hr0 x)).le
  have hArle : Ar ≤ s ^ 2 * m * a := by
    rw [hAr, ha, mul_sum]
    exact sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_left (hhigh x) (hp0 x).le
      linarith
  have hBrge : m * (1 - a) ≤ Br := by
    rw [hBr, ← hpsplit, add_sub_cancel_left, mul_sum]
    exact sum_le_sum fun x _ => by
      have := mul_le_mul_of_nonneg_left (hlow x) (hp0 x).le
      linarith
  -- the key inequality
  set c₁ := 2 - a * (s + 1) with hc₁
  set c₂ := a * (s + 1) + s - 1 with hc₂
  have hc₂0 : 0 ≤ c₂ := by rw [hc₂]; nlinarith
  have hkey : Ar * c₁ ≤ Br * c₂ := by
    by_cases hc : c₁ ≤ 0
    · nlinarith [mul_nonneg hBr0 hc₂0]
    · push Not at hc
      have h1 : Ar * c₁ ≤ s ^ 2 * m * a * c₁ := mul_le_mul_of_nonneg_right hArle hc.le
      have hid : m * (1 - a) * c₂ - s ^ 2 * m * a * c₁ = m * ((s - 1) * (1 - a * (s + 1)) ^ 2) := by
        rw [hc₁, hc₂]; ring
      have h2 : 0 ≤ m * ((s - 1) * (1 - a * (s + 1)) ^ 2) :=
        mul_nonneg hm0.le (mul_nonneg (by linarith) (sq_nonneg _))
      have h3 : m * (1 - a) * c₂ ≤ Br * c₂ := mul_le_mul_of_nonneg_right hBrge hc₂0
      linarith
  have hfin : (Ar - a * Z) * (s + 1) ≤ (s - 1) * Z := by
    rw [hZsplit]
    have : (Ar - a * (Ar + Br)) * (s + 1) - (s - 1) * (Ar + Br) = Ar * c₁ - Br * c₂ := by
      rw [hc₁, hc₂]; ring
    linarith
  have hs0 : 0 < s + 1 := by linarith
  rw [show Ar / Z - a = (Ar - a * Z) / Z by field_simp, div_le_div_iff₀ hZ0 hs0]
  linarith

-- A weighted sum moves by at most the spread of the summed function times the distance.
private lemma abs_sum_mul_le [Fintype Y] {q q' g : Y → ℝ} {K : ℝ} (hq : ∑ y, q y = ∑ y, q' y)
    (hg : ∀ y y', g y - g y' ≤ K) :
    |∑ y, q y * g y - ∑ y, q' y * g y| ≤ K * tvDist q q' := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · simp [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
  obtain ⟨y₁, -, hmax⟩ := exists_max_image univ g univ_nonempty
  obtain ⟨y₀, -, hmin⟩ := exists_min_image univ g univ_nonempty
  set c := (g y₁ + g y₀) / 2 with hc
  have hK := hg y₁ y₀
  have hB : ∀ y, |g y - c| ≤ K / 2 := fun y => abs_le.2
    ⟨by linarith [hmin y (mem_univ y)], by linarith [hmax y (mem_univ y)]⟩
  have h := MathlibExt.Probability.FiniteStatisticalDistance.abs_score_difference_le q q'
    (fun y => g y - c) hB
  have hrw : ∑ y, q y * (g y - c) - ∑ y, q' y * (g y - c) =
      ∑ y, q y * g y - ∑ y, q' y * g y := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq]
    ring
  rw [hrw] at h
  linarith

-- The payoff differences of two logit arguments have a small spread.
private lemma spread_logit_le [Fintype X] [Nonempty X] [Fintype Y] (A : X → Y → ℝ) {β : ℝ}
    (hβ : 0 < β) {q q' : Y → ℝ} (hq : ∑ y, q y = ∑ y, q' y) :
    spread ((fun x => (∑ y, A x y * q y) / β) - fun x => (∑ y, A x y * q' y) / β) ≤
      interaction A * tvDist q q' / β := by
  set w : X → ℝ := (fun x => (∑ y, A x y * q y) / β) - fun x => (∑ y, A x y * q' y) / β with hw
  obtain ⟨x₁, -, h₁⟩ := exists_mem_eq_sup' univ_nonempty w
  obtain ⟨x₀, -, h₀⟩ := exists_mem_eq_inf' univ_nonempty w
  rw [spread, Fintype.oscillation, h₁, h₀]
  set g : Y → ℝ := fun y => A x₁ y - A x₀ y with hg
  have hrw : w x₁ - w x₀ = (∑ y, q y * g y - ∑ y, q' y * g y) / β := by
    simp only [hw, hg, mul_sub, sum_sub_distrib]
    change (∑ y, A x₁ y * q y) / β - (∑ y, A x₁ y * q' y) / β -
      ((∑ y, A x₀ y * q y) / β - (∑ y, A x₀ y * q' y) / β) = _
    field_simp
    simp only [mul_comm]
    ring
  rw [hrw, div_le_div_iff_of_pos_right hβ]
  refine (le_abs_self _).trans (abs_sum_mul_le hq fun y y' => ?_)
  have := abs_le_interaction A x₁ x₀ y y'
  simp only [hg]
  linarith [le_abs_self (A x₁ y - A x₀ y - A x₁ y' + A x₀ y')]

/-- **For finite sets, one softmax step moves by at most $\tanh$ of a quarter of the spread of the
change, and for a temperature $\beta > 0$ the logit responses to $q$ and $q'$ with the same total
are at total variation distance at most
$\tanh(I(A)\,\mathrm{TV}(q, q')/(4\beta)) \le I(A)\,\mathrm{TV}(q, q')/(4\beta)$.** Let $X$ and $Y$
be finite sets, $\mathrm{softmax}(u)(x) = e^{u(x)}/\sum_{x'} e^{u(x')}$ for $u : X \to \mathbb{R}$,
and $\mathrm{TV}(\mu, \nu) = \frac12 \sum |\mu - \nu|$ for two vectors on the same set. For a
nonempty $X$, let the spread $s(w)$ of $w : X \to \mathbb{R}$ be its largest value minus its
smallest value. Let $A : X \times Y \to \mathbb{R}$, let
$I(A) = \max |A(x, y) - A(x', y) - A(x, y') + A(x', y')|$ over $x, x' \in X$ and $y, y' \in Y$, with
$I(A) = 0$ for an empty set, let $\beta > 0$, and let $F(q) = \mathrm{softmax}(Aq/\beta)$ with
$(Aq)(x) = \sum_y A(x, y) q(y)$. Then:

1. if $X$ is nonempty, for all $u, v : X \to \mathbb{R}$,
   $\mathrm{TV}(\mathrm{softmax}(u), \mathrm{softmax}(v)) \le \tanh(s(u - v)/4)$ and
   $\tanh(s(u - v)/4) \le s(u - v)/4$;
2. for all $q, q' : Y \to \mathbb{R}$ with $\sum_y q(y) = \sum_y q'(y)$,
   $\mathrm{TV}(F(q), F(q')) \le \tanh(I(A)\,\mathrm{TV}(q, q')/(4\beta))$ and
   $\tanh(I(A)\,\mathrm{TV}(q, q')/(4\beta)) \le I(A)\,\mathrm{TV}(q, q')/(4\beta)$.

When $u - v$ is constant the bounds of item 1 read $0$, and when $I(A) = 0$ those of item 2 read
$0$.

Source: derived here. -/
theorem softmax_step [Fintype X] [Fintype Y] (A : X → Y → ℝ) {β : ℝ} (hβ : 0 < β) :
    (∀ [Nonempty X] (u v : X → ℝ), tvDist (softmax u) (softmax v) ≤ tanh (spread (u - v) / 4) ∧
      tanh (spread (u - v) / 4) ≤ spread (u - v) / 4) ∧
    ∀ q q' : Y → ℝ, ∑ y, q y = ∑ y, q' y →
      tvDist (logitResponse A β q) (logitResponse A β q') ≤
        tanh (interaction A * tvDist q q' / (4 * β)) ∧
      tanh (interaction A * tvDist q q' / (4 * β)) ≤ interaction A * tvDist q q' / (4 * β) := by
  have htanh_le : ∀ t : ℝ, 0 ≤ t → tanh t ≤ t := fun t ht =>
    (le_abs_self _).trans ((abs_tanh_le_abs t).trans (abs_of_nonneg ht).le)
  refine ⟨fun u v => ⟨tvDist_softmax_le u v,
    htanh_le _ (by linarith [spread_nonneg (u - v)])⟩, fun q q' hq => ⟨?_, ?_⟩⟩
  · rcases isEmpty_or_nonempty X with hX | hX
    · rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two]
      simp only [univ_eq_empty, sum_empty, zero_div]
      exact tanh_nonneg (div_nonneg (mul_nonneg (interaction_nonneg A) (tvDist_nonneg q q'))
        (by positivity))
    refine (tvDist_softmax_le _ _).trans (strictMono_tanh.monotone ?_)
    have := spread_logit_le A hβ hq
    rw [show interaction A * tvDist q q' / (4 * β) = interaction A * tvDist q q' / β / 4 by
      ring]
    linarith
  · exact htanh_le _ (div_nonneg (mul_nonneg (interaction_nonneg A) (tvDist_nonneg q q'))
      (by positivity))

-- One logit response moves by at most the interaction times the distance over `4β`.
private lemma tvDist_logitResponse_le [Fintype X] [Fintype Y] (A : X → Y → ℝ) {β : ℝ}
    (hβ : 0 < β) {q q' : Y → ℝ} (hq : ∑ y, q y = ∑ y, q' y) :
    tvDist (logitResponse A β q) (logitResponse A β q') ≤
      interaction A / (4 * β) * tvDist q q' := by
  obtain ⟨-, h⟩ := softmax_step A hβ
  obtain ⟨h1, h2⟩ := h q q' hq
  calc _ ≤ _ := h1.trans h2
    _ = _ := by ring

-- A round of two logit responses moves by at most the product of the two factors.
private lemma tvDist_round_le [Fintype X] [Fintype Y] [Nonempty X] (A : X → Y → ℝ) (B : Y → X → ℝ)
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {q q' : Y → ℝ} (hq : ∑ y, q y = ∑ y, q' y) :
    tvDist (logitResponse B β₂ (logitResponse A β₁ q)) (logitResponse B β₂ (logitResponse A β₁ q'))
      ≤ interaction A * interaction B / (16 * β₁ * β₂) * tvDist q q' := by
  have hsum : ∑ x, logitResponse A β₁ q x = ∑ x, logitResponse A β₁ q' x := by
    simp only [logitResponse, sum_softmax]
  have h1 := tvDist_logitResponse_le B hβ₂ hsum
  have h2 := tvDist_logitResponse_le A hβ₁ hq
  have hB : 0 ≤ interaction B / (4 * β₂) := div_nonneg (interaction_nonneg B) (by positivity)
  calc _ ≤ interaction B / (4 * β₂) * tvDist (logitResponse A β₁ q) (logitResponse A β₁ q') :=
        h1
    _ ≤ interaction B / (4 * β₂) * (interaction A / (4 * β₁) * tvDist q q') :=
        mul_le_mul_of_nonneg_left h2 hB
    _ = interaction A * interaction B / (16 * β₁ * β₂) * tvDist q q' := by
        field_simp
        ring

-- A logit response is continuous in the other player's mixed action.
private lemma continuous_logitResponse [Fintype X] [Fintype Y] [Nonempty X]
    (A : X → Y → ℝ) (β : ℝ) : Continuous (logitResponse A β) := by
  refine continuous_pi fun x => ?_
  have hz : Continuous fun q : Y → ℝ => fun x => (∑ y, A x y * q y) / β :=
    continuous_pi fun x => (continuous_finsetSum _ fun y _ =>
      continuous_const.mul (continuous_apply y)).div_const β
  simp only [logitResponse, softmax]
  exact ((continuous_exp.comp ((continuous_apply x).comp hz))).div
    (continuous_finsetSum _ fun j _ => continuous_exp.comp ((continuous_apply j).comp hz))
    fun q => (sum_exp_pos _).ne'

-- A continuous map into vectors of total mass one that contracts the total variation distance
-- has a fixed point: its iterates form a Cauchy sequence.
private lemma exists_fixed_of_contraction [Fintype Y] {G : (Y → ℝ) → Y → ℝ} (hG : Continuous G)
    {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ < 1) (hsum : ∀ r, ∑ y, G r y = 1)
    (hc : ∀ r r' : Y → ℝ, ∑ y, r y = ∑ y, r' y → tvDist (G r) (G r') ≤ κ * tvDist r r') :
    ∃ q, G q = q := by
  set u : ℕ → Y → ℝ := fun k => G^[k] (G 0) with hu
  have hsu : ∀ k, ∑ y, u k y = 1 := fun k => by
    rw [hu]; simp only; rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact hsum _
  have hus : ∀ k, u (k + 1) = G (u k) := fun k => Function.iterate_succ_apply' G k (G 0)
  have hstep : ∀ k, tvDist (u (k + 1)) (u k) ≤ κ ^ k * tvDist (u 1) (u 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc tvDist (u (k + 1 + 1)) (u (k + 1)) = tvDist (G (u (k + 1))) (G (u k)) := by
            rw [hus (k + 1), hus k]
        _ ≤ κ * tvDist (u (k + 1)) (u k) := hc _ _ (by rw [hsu, hsu])
        _ ≤ κ * (κ ^ k * tvDist (u 1) (u 0)) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (k + 1) * tvDist (u 1) (u 0) := by ring
  have hdist : ∀ k, dist (u k) (u (k + 1)) ≤ 2 * tvDist (u 1) (u 0) * κ ^ k := by
    intro k
    have hnn : 0 ≤ 2 * tvDist (u 1) (u 0) * κ ^ k :=
      mul_nonneg (mul_nonneg zero_le_two (tvDist_nonneg _ _)) (pow_nonneg hκ0 k)
    refine (dist_pi_le_iff hnn).2 fun y => ?_
    rw [Real.dist_eq]
    have h1 := single_le_sum (fun z _ => abs_nonneg (u k z - u (k + 1) z)) (mem_univ y)
    have h2 := MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two (u k) (u (k + 1))
    have h3 := hstep k
    rw [MathlibExt.Probability.MarkovMixing.tvDist_comm] at h3
    nlinarith
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ _ hκ1 hdist)
  have h1 : Filter.Tendsto (fun k => G (u k)) Filter.atTop (nhds (G q)) :=
    (hG.tendsto q).comp hq
  have h2 : Filter.Tendsto (fun k => G (u k)) Filter.atTop (nhds q) :=
    (hq.comp (Filter.tendsto_add_atTop_nat 1)).congr hus
  exact ⟨q, tendsto_nhds_unique h1 h2⟩

-- Every game has a logit equilibrium, by Brouwer's fixed-point theorem on the simplex.
private lemma exists_isLogitEquilibrium [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (A B : X → Y → ℝ) (β₁ β₂ : ℝ) : ∃ p q, IsLogitEquilibrium A B β₁ β₂ p q := by
  set K : Set (Y → ℝ) := {q | (∀ y, 0 ≤ q y) ∧ ∑ y, q y = 1} with hK
  have hKc : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have hK' : K = (⋂ y, {q : Y → ℝ | 0 ≤ q y}) ∩ {q | ∑ y, q y = 1} := by
        ext q; simp [hK]
      rw [hK']
      exact (isClosed_iInter fun y => isClosed_le continuous_const (continuous_apply y)).inter
        (isClosed_eq (continuous_finsetSum _ fun y _ => continuous_apply y) continuous_const)
    · refine (Metric.isBounded_Icc (0 : Y → ℝ) 1).subset fun q hq =>
        ⟨fun y => hq.1 y, fun y => ?_⟩
      have := single_le_sum (fun y _ => hq.1 y) (mem_univ y)
      simp only [Pi.one_apply]
      linarith [hq.2]
  have hKcv : Convex ℝ K := by
    intro q hq q' hq' a b ha hb hab
    refine ⟨fun y => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hq.1 y)) (mul_nonneg hb (hq'.1 y))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hq.2,
        hq'.2, mul_one, hab]
  have hKne : K.Nonempty :=
    ⟨logitResponse (fun y x => B x y) β₂ (fun _ => 0), fun y => (softmax_pos _ y).le,
      sum_softmax _⟩
  set G : (Y → ℝ) → Y → ℝ := fun q => logitResponse (fun y x => B x y) β₂ (logitResponse A β₁ q)
    with hG
  have hGc : Continuous G :=
    (continuous_logitResponse _ β₂).comp (continuous_logitResponse A β₁)
  obtain ⟨q, -, hq⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint hKc hKcv
    hKne hGc.continuousOn fun q _ => ⟨fun y => (softmax_pos _ y).le, sum_softmax _⟩
  exact ⟨logitResponse A β₁ q, q, rfl, hq.symm⟩

/-- **For finite nonempty action sets, payoff matrices $A$ and $B$ with interactions $I(A)$ and
$I(B)$, and temperatures $\beta_1, \beta_2 > 0$ with $I(A)\,I(B) < 16\beta_1\beta_2$, a two-player
game has exactly one logit equilibrium $(p^*, q^*)$, and after $k$ alternating rounds, or $2k$
simultaneous logit updates, from any start of total mass $1$, the total variation distance to it is
at most a constant times $\kappa^k$, with $\kappa = I(A)I(B)/(16\beta_1\beta_2)$.** Let $X$ and $Y$
be finite nonempty sets of actions of the first and of the second player, $A$ and $B$ their payoff
matrices on $X \times Y$, and $I(M) = \max |M(x, y) - M(x', y) - M(x, y') + M(x', y')|$ over $x, x'
\in X$ and $y, y' \in Y$ for a matrix $M$. Let $\beta_1, \beta_2 > 0$ with $I(A)\,I(B) <
16\beta_1\beta_2$, let $\mathrm{softmax}(u)(x) = e^{u(x)}/\sum_{x'} e^{u(x')}$, $F(q) =
\mathrm{softmax}(Aq/\beta_1)$ with $(Aq)(x) = \sum_y A(x, y) q(y)$, $F'(p) = \mathrm{softmax}(B^\top
p/\beta_2)$ with $(B^\top p)(y) = \sum_x B(x, y) p(x)$, $G = F' \circ F$, $H(p, q) = (F(q), F'(p))$,
$\mathrm{TV}(\mu, \nu) = \frac12 \sum |\mu - \nu|$ and $\kappa = I(A)I(B)/(16\beta_1\beta_2)$. Then
there are $p^*$ and $q^*$ such that:

1. $(p^*, q^*)$ is a logit equilibrium, $p^* = F(q^*)$ and $q^* = F'(p^*)$, and every logit
   equilibrium $(p, q)$ has $p = p^*$ and $q = q^*$;
2. for every $q_0 : Y \to \mathbb{R}$ with $\sum_y q_0(y) = 1$ and every $k \ge 0$,
   $\mathrm{TV}(G^k(q_0), q^*) \le \kappa^k\,\mathrm{TV}(q_0, q^*)$ and
   $\mathrm{TV}(F(G^k(q_0)), p^*) \le I(A)/(4\beta_1) \cdot \kappa^k\,\mathrm{TV}(q_0, q^*)$;
3. for all $p_0 : X \to \mathbb{R}$ and $q_0 : Y \to \mathbb{R}$ with
   $\sum_x p_0(x) = \sum_y q_0(y) = 1$ and every $k \ge 0$, the pair
   $(p_{2k}, q_{2k}) = H^{2k}(p_0, q_0)$ has
   $\mathrm{TV}(p_{2k}, p^*) \le \kappa^k\,\mathrm{TV}(p_0, p^*)$ and
   $\mathrm{TV}(q_{2k}, q^*) \le \kappa^k\,\mathrm{TV}(q_0, q^*)$.

When $I(A) = 0$ or $I(B) = 0$, $\kappa = 0$ and one round reaches the equilibrium.

Source: the existence of a logit equilibrium is known: Logit equilibria are the logit quantal
response equilibria of R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for normal
form games*, Games and Economic Behavior 10 (1995), 6–38 (not read; unverified), who prove that they
exist. Derived here: the uniqueness under $I(A)\,I(B) < 16\beta_1\beta_2$ and the rates of items 2
and 3, with their proofs. -/
theorem one_equilibrium [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {A B : X → Y → ℝ}
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (h : interaction A * interaction B < 16 * β₁ * β₂) :
    ∃ p q, IsLogitEquilibrium A B β₁ β₂ p q ∧
      (∀ p' q', IsLogitEquilibrium A B β₁ β₂ p' q' → p' = p ∧ q' = q) ∧
      (∀ q₀ : Y → ℝ, ∑ y, q₀ y = 1 → ∀ k : ℕ,
        tvDist ((fun r => logitResponse (fun y x => B x y) β₂ (logitResponse A β₁ r))^[k] q₀) q ≤
          (interaction A * interaction B / (16 * β₁ * β₂)) ^ k * tvDist q₀ q ∧
        tvDist (logitResponse A β₁
            ((fun r => logitResponse (fun y x => B x y) β₂ (logitResponse A β₁ r))^[k] q₀)) p ≤
          interaction A / (4 * β₁) *
            (interaction A * interaction B / (16 * β₁ * β₂)) ^ k * tvDist q₀ q) ∧
      ∀ p₀ : X → ℝ, ∑ x, p₀ x = 1 → ∀ q₀ : Y → ℝ, ∑ y, q₀ y = 1 → ∀ k : ℕ,
        tvDist ((fun s : (X → ℝ) × (Y → ℝ) =>
            (logitResponse A β₁ s.2, logitResponse (fun y x => B x y) β₂ s.1))^[2 * k]
              (p₀, q₀)).1 p ≤
          (interaction A * interaction B / (16 * β₁ * β₂)) ^ k * tvDist p₀ p ∧
        tvDist ((fun s : (X → ℝ) × (Y → ℝ) =>
            (logitResponse A β₁ s.2, logitResponse (fun y x => B x y) β₂ s.1))^[2 * k]
              (p₀, q₀)).2 q ≤
          (interaction A * interaction B / (16 * β₁ * β₂)) ^ k * tvDist q₀ q := by
  set κ := interaction A * interaction B / (16 * β₁ * β₂) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (interaction_nonneg A) (interaction_nonneg B))
    (by positivity)
  have hκ1 : κ < 1 := (div_lt_one (by positivity)).2 h
  set F : (Y → ℝ) → X → ℝ := logitResponse A β₁ with hF
  set F' : (X → ℝ) → Y → ℝ := logitResponse (fun y x => B x y) β₂ with hF'
  set G : (Y → ℝ) → Y → ℝ := fun r => F' (F r) with hG
  have hIB : interaction (fun y x => B x y) = interaction B := interaction_swap B
  -- contraction of the round from the second player's side
  have hGc : ∀ r r' : Y → ℝ, ∑ y, r y = ∑ y, r' y → tvDist (G r) (G r') ≤ κ * tvDist r r' := by
    intro r r' hr
    have := tvDist_round_le A (fun y x => B x y) hβ₁ hβ₂ hr
    rwa [hIB] at this
  -- contraction of the round from the first player's side
  have hHc : ∀ r r' : X → ℝ, ∑ x, r x = ∑ x, r' x →
      tvDist (F (F' r)) (F (F' r')) ≤ κ * tvDist r r' := by
    intro r r' hr
    have := tvDist_round_le (fun y x => B x y) A hβ₂ hβ₁ hr
    rw [hIB] at this
    calc _ ≤ _ := this
      _ = κ * tvDist r r' := by rw [hκ]; ring
  obtain ⟨q, hqG⟩ : ∃ q, G q = q :=
    exists_fixed_of_contraction ((continuous_logitResponse _ β₂).comp
      (continuous_logitResponse A β₁)) hκ0 hκ1 (fun r => sum_softmax _) hGc
  set p := F q with hp
  have hpq : IsLogitEquilibrium A B β₁ β₂ p q := ⟨rfl, hqG.symm⟩
  have hpH : F (F' p) = p := by
    change F (G q) = F q
    rw [hqG]
  have hsumq : ∑ y, q y = 1 := by rw [hpq.2]; exact sum_softmax _
  have hsump : ∑ x, p x = 1 := by rw [hpq.1]; exact sum_softmax _
  -- iterates keep the total mass
  have hsumG : ∀ q₀ : Y → ℝ, ∑ y, q₀ y = 1 → ∀ k : ℕ, ∑ y, (G^[k] q₀) y = 1 := by
    intro q₀ hq₀ k
    cases k with
    | zero => simpa using hq₀
    | succ k => rw [Function.iterate_succ_apply']; exact sum_softmax _
  have hsumH : ∀ p₀ : X → ℝ, ∑ x, p₀ x = 1 → ∀ k : ℕ, ∑ x, ((fun r => F (F' r))^[k] p₀) x = 1 := by
    intro p₀ hp₀ k
    cases k with
    | zero => simpa using hp₀
    | succ k => rw [Function.iterate_succ_apply']; exact sum_softmax _
  have hiterG : ∀ q₀ : Y → ℝ, ∑ y, q₀ y = 1 → ∀ k : ℕ,
      tvDist (G^[k] q₀) q ≤ κ ^ k * tvDist q₀ q := by
    intro q₀ hq₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc tvDist (G (G^[k] q₀)) q = tvDist (G (G^[k] q₀)) (G q) := by rw [hqG]
        _ ≤ κ * tvDist (G^[k] q₀) q := hGc _ _ (by rw [hsumG q₀ hq₀ k, hsumq])
        _ ≤ κ * (κ ^ k * tvDist q₀ q) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (k + 1) * tvDist q₀ q := by ring
  have hiterH : ∀ p₀ : X → ℝ, ∑ x, p₀ x = 1 → ∀ k : ℕ,
      tvDist ((fun r => F (F' r))^[k] p₀) p ≤ κ ^ k * tvDist p₀ p := by
    intro p₀ hp₀ k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      calc tvDist (F (F' ((fun r => F (F' r))^[k] p₀))) p =
            tvDist (F (F' ((fun r => F (F' r))^[k] p₀))) (F (F' p)) := by rw [hpH]
        _ ≤ κ * tvDist ((fun r => F (F' r))^[k] p₀) p :=
            hHc _ _ (by rw [hsumH p₀ hp₀ k, hsump])
        _ ≤ κ * (κ ^ k * tvDist p₀ p) := mul_le_mul_of_nonneg_left ih hκ0
        _ = κ ^ (k + 1) * tvDist p₀ p := by ring
  refine ⟨p, q, hpq, fun p' q' hpq' => ?_, fun q₀ hq₀ k => ⟨hiterG q₀ hq₀ k, ?_⟩, ?_⟩
  · have hqG' : G q' = q' := by
      change F' (F q') = q'
      rw [show F q' = p' from hpq'.1.symm]
      exact hpq'.2.symm
    have hsumq' : ∑ y, q' y = 1 := by rw [hpq'.2]; exact sum_softmax _
    have hle := hGc q' q (by rw [hsumq', hsumq])
    rw [hqG', hqG] at hle
    have h0 : tvDist q' q = 0 := by
      have := tvDist_nonneg q' q
      nlinarith
    have hqq := eq_of_tvDist_eq_zero h0
    refine ⟨?_, hqq⟩
    rw [hpq'.1, hpq.1, hqq]
  · have h1 := tvDist_logitResponse_le A hβ₁ (q := G^[k] q₀) (q' := q)
      (by rw [hsumG q₀ hq₀ k, hsumq])
    rw [← hpq.1] at h1
    calc _ ≤ _ := h1
      _ ≤ interaction A / (4 * β₁) * (κ ^ k * tvDist q₀ q) :=
          mul_le_mul_of_nonneg_left (hiterG q₀ hq₀ k)
            (div_nonneg (interaction_nonneg A) (by positivity))
      _ = _ := by ring
  · intro p₀ hp₀ q₀ hq₀ k
    have hpair : ∀ k : ℕ, (fun s : (X → ℝ) × (Y → ℝ) => (F s.2, F' s.1))^[2 * k] (p₀, q₀) =
        ((fun r => F (F' r))^[k] p₀, G^[k] q₀) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 + 2 * k by ring, Function.iterate_add_apply, ih,
          Function.iterate_succ_apply' (f := fun r => F (F' r)),
          Function.iterate_succ_apply' (f := G)]
        rfl
    rw [hpair k]
    exact ⟨hiterH p₀ hp₀ k, hiterG q₀ hq₀ k⟩


-- The hyperbolic tangent is strictly smaller than the identity, in absolute value, away from 0.
private lemma abs_tanh_lt_abs {x : ℝ} (hx : x ≠ 0) : |tanh x| < |x| := by
  have key : ∀ t : ℝ, 0 < t → tanh t < t := by
    intro t ht
    have hmono : StrictMonoOn (fun s => s - tanh s) (Set.Ici 0) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      · exact (continuous_id.sub (contDiff_tanh (n := 0)).continuous).continuousOn
      · intro s hs
        rw [interior_Ici] at hs
        have hd : HasDerivAt (fun s => s - tanh s) (1 - (1 - tanh s ^ 2)) s :=
          (hasDerivAt_id' s).sub (hasDerivAt_tanh s)
        rw [hd.deriv]
        have h0 : 0 < tanh s := by
          have := strictMono_tanh (Set.mem_Ioi.1 hs)
          rwa [tanh_zero] at this
        nlinarith
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht.le) ht
    simp only [tanh_zero] at this
    linarith
  have hpos : ∀ t : ℝ, 0 < t → 0 < tanh t := fun t ht => by
    have := strictMono_tanh ht
    rwa [tanh_zero] at this
  rcases lt_or_gt_of_ne hx with h | h
  · have h1 := key (-x) (by linarith)
    have h2 := hpos (-x) (by linarith)
    rw [tanh_neg] at h1 h2
    rw [abs_of_neg h, abs_of_neg (by linarith)]
    linarith
  · rw [abs_of_pos h, abs_of_pos (hpos x h)]
    exact key x h

-- The softmax of two values through the hyperbolic tangent of half their difference.
private lemma softmax_two (z : Fin 2 → ℝ) :
    softmax z = ![(1 + tanh ((z 0 - z 1) / 2)) / 2, (1 - tanh ((z 0 - z 1) / 2)) / 2] := by
  have h := tanh_eq_one_sub_two_div ((z 0 - z 1) / 2)
  rw [show 2 * ((z 0 - z 1) / 2) = z 0 - z 1 by ring, exp_sub] at h
  have h0 := exp_pos (z 0)
  have h1 := exp_pos (z 1)
  funext i
  fin_cases i
  · simp only [softmax, Fin.sum_univ_two, h]
    simp
    field_simp
    ring
  · simp only [softmax, Fin.sum_univ_two, h]
    simp
    field_simp

-- The logit response in the game of two actions that pays `c` for the same action.
private lemma logitResponse_diag (c β : ℝ) (q : Fin 2 → ℝ) :
    logitResponse (fun x y : Fin 2 => if x = y then c else 0) β q =
      ![(1 + tanh (c * (q 0 - q 1) / (2 * β))) / 2,
        (1 - tanh (c * (q 0 - q 1) / (2 * β))) / 2] := by
  have hz : (fun x => (∑ y, (fun x y : Fin 2 => if x = y then c else 0) x y * q y) / β) =
      fun x => c * q x / β := by
    funext x; fin_cases x <;> simp
  rw [logitResponse, hz, softmax_two]
  rw [show (c * q 0 / β - c * q 1 / β) / 2 = c * (q 0 - q 1) / (2 * β) by ring]

-- The logit response of the player who pays `-c` for the same action.
private lemma logitResponse_neg_diag (c β : ℝ) (p : Fin 2 → ℝ) :
    logitResponse (fun y x : Fin 2 => -(if x = y then c else 0)) β p =
      ![(1 - tanh (c * (p 0 - p 1) / (2 * β))) / 2,
        (1 + tanh (c * (p 0 - p 1) / (2 * β))) / 2] := by
  have hz : (fun y => (∑ x, (fun y x : Fin 2 => -(if x = y then c else 0)) y x * p x) / β) =
      fun y => -(c * p y) / β := by
    funext y; fin_cases y <;> simp
  rw [logitResponse, hz, softmax_two]
  rw [show (-(c * p 0) / β - -(c * p 1) / β) / 2 = -(c * (p 0 - p 1) / (2 * β)) by ring, tanh_neg]
  funext i
  fin_cases i <;> simp
  ring

-- The uniform vector of two actions.
private lemma half_eq : (fun _ : Fin 2 => (1 : ℝ) / 2) = ![(1 + 0) / 2, (1 - 0) / 2] := by
  funext i; fin_cases i <;> simp


-- A vector of two entries with total mass one, through the difference of its entries.
private lemma eq_two_of_sum {q : Fin 2 → ℝ} (hq : q 0 + q 1 = 1) :
    q = ![(1 + (q 0 - q 1)) / 2, (1 - (q 0 - q 1)) / 2] := by
  funext i; fin_cases i <;> simp <;> linarith

-- The logit response to a vector of two entries, in the game that pays `c` for the same action.
private lemma logitResponse_diag_two (c β t : ℝ) :
    logitResponse (fun x y : Fin 2 => if x = y then c else 0) β ![(1 + t) / 2, (1 - t) / 2] =
      ![(1 + tanh (c * t / (2 * β))) / 2, (1 - tanh (c * t / (2 * β))) / 2] := by
  rw [logitResponse_diag]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (1 + t) / 2 - (1 - t) / 2 = t by ring]

-- The logit response to a vector of two entries of the player who pays `-c` for the same action.
private lemma logitResponse_neg_diag_two (c β t : ℝ) :
    logitResponse (fun y x : Fin 2 => -(if x = y then c else 0)) β ![(1 + t) / 2, (1 - t) / 2] =
      ![(1 + -tanh (c * t / (2 * β))) / 2, (1 - -tanh (c * t / (2 * β))) / 2] := by
  rw [logitResponse_neg_diag]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show (1 + t) / 2 - (1 - t) / 2 = t by ring]
  funext i
  fin_cases i
  · simp; ring
  · simp

/-- **For $c > 0$ and $\beta > 0$, in the game of two actions that pays both players $c$ when their
actions agree and $0$ otherwise, $I(A) = I(B) = 2c$; at the temperature $\beta$ for both players,
$(\tfrac12, \tfrac12)$ for both players is the only logit equilibrium when $c \le 2\beta$, and there
are at least three logit equilibria when $c > 2\beta$.** Let both players have the actions $0$ and
$1$, let $A(x, y) = B(x, y) = c$ if $x = y$ and $0$ otherwise, with $c > 0$, let $\beta > 0$ be the
temperature of both players, and let $I(A) = \max |A(x, y) - A(x', y) - A(x, y') + A(x', y')|$. A
pair $(p, q)$ of vectors on $\{0, 1\}$ is a logit equilibrium when $p = \mathrm{softmax}(Aq/\beta)$
and $q = \mathrm{softmax}(B^\top p/\beta)$, with
$\mathrm{softmax}(u)(x) = e^{u(x)}/\sum_{x'} e^{u(x')}$, $(Aq)(x) = \sum_y A(x, y) q(y)$ and
$(B^\top p)(y) = \sum_x B(x, y) p(x)$. Then:

1. $I(A) = 2c$;
2. if $c \le 2\beta$, the only real $a$ with $a = \tanh(ca/(2\beta))$ is $a = 0$, and $(p, q)$ is a
   logit equilibrium exactly when $p = q = (\tfrac12, \tfrac12)$;
3. if $c > 2\beta$, there is $a$ with $0 < a < 1$ and $a = \tanh(ca/(2\beta))$, and the three pairs
   with $p = q = ((1 + a)/2, (1 - a)/2)$, with $p = q = ((1 - a)/2, (1 + a)/2)$ and with
   $p = q = (\tfrac12, \tfrac12)$ are logit equilibria.

Source: derived here. -/
theorem coordination_game {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    interaction (fun x y : Fin 2 => if x = y then c else 0) = 2 * c ∧
    (c ≤ 2 * β → (∀ a : ℝ, a = tanh (c * a / (2 * β)) → a = 0) ∧ ∀ p q : Fin 2 → ℝ,
      IsLogitEquilibrium (fun x y => if x = y then c else 0) (fun x y => if x = y then c else 0)
        β β p q ↔ p = (fun _ => 1 / 2) ∧ q = fun _ => 1 / 2) ∧
    (2 * β < c → ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a = tanh (c * a / (2 * β)) ∧
      IsLogitEquilibrium (fun x y : Fin 2 => if x = y then c else 0)
        (fun x y => if x = y then c else 0) β β ![(1 + a) / 2, (1 - a) / 2]
        ![(1 + a) / 2, (1 - a) / 2] ∧
      IsLogitEquilibrium (fun x y : Fin 2 => if x = y then c else 0)
        (fun x y => if x = y then c else 0) β β ![(1 - a) / 2, (1 + a) / 2]
        ![(1 - a) / 2, (1 + a) / 2] ∧
      IsLogitEquilibrium (fun x y : Fin 2 => if x = y then c else 0)
        (fun x y => if x = y then c else 0) β β (fun _ => 1 / 2) (fun _ => 1 / 2)) := by
  set A : Fin 2 → Fin 2 → ℝ := fun x y => if x = y then c else 0 with hA
  have hT : (fun y x => A x y) = A := by
    funext y x
    by_cases h : x = y
    · simp [hA, h]
    · simp [hA, h, Ne.symm h]
  have hhalf : (fun _ : Fin 2 => (1 : ℝ) / 2) = ![(1 + 0) / 2, (1 - 0) / 2] := by
    funext i; fin_cases i <;> simp
  have hresp_half : logitResponse A β (fun _ => 1 / 2) = fun _ => 1 / 2 := by
    rw [hhalf, hA, logitResponse_diag_two]
    simp
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine Real.iSup_le (fun i => ?_) (by linarith)
      have hb : ∀ x y, 0 ≤ A x y ∧ A x y ≤ c := fun x y => by
        simp only [hA]
        split_ifs
        · exact ⟨hc.le, le_rfl⟩
        · exact ⟨le_rfl, hc.le⟩
      refine abs_le.2 ⟨?_, ?_⟩ <;>
        linarith [hb i.1.1 i.2.1, hb i.1.2 i.2.1, hb i.1.1 i.2.2, hb i.1.2 i.2.2]
    · have h := abs_le_interaction A 0 1 0 1
      have h2 : |A 0 0 - A 1 0 - A 0 1 + A 1 1| = 2 * c := by
        simp only [hA]; norm_num; rw [abs_of_pos (by linarith)]; ring
      linarith
  · intro hc2
    refine ⟨fun a ha => ?_, fun p q => ?_⟩
    · have hk0 : 0 < c / (2 * β) := by positivity
      have hk1 : c / (2 * β) ≤ 1 := (div_le_one (by positivity)).2 hc2
      by_contra hne
      have h2 : |a| < |a| := by
        conv_lhs => rw [ha]
        refine (abs_tanh_lt_abs (by positivity)).trans_le ?_
        rw [show c * a / (2 * β) = c / (2 * β) * a by ring, abs_mul, abs_of_pos hk0]
        exact mul_le_of_le_one_left (abs_nonneg _) hk1
      exact lt_irrefl _ h2
    rw [IsLogitEquilibrium, hT]
    constructor
    · rintro ⟨hp, hq⟩
      have hk0 : 0 < c / (2 * β) := by positivity
      have hk1 : c / (2 * β) ≤ 1 := (div_le_one (by positivity)).2 hc2
      have ha : p 0 - p 1 = tanh (c * (q 0 - q 1) / (2 * β)) := by
        rw [hp, hA, logitResponse_diag]; simp; ring
      have hb : q 0 - q 1 = tanh (c * (p 0 - p 1) / (2 * β)) := by
        rw [hq, hA, logitResponse_diag]; simp; ring
      have key : ∀ t : ℝ, |tanh (c * t / (2 * β))| ≤ |t| := fun t => by
        refine (abs_tanh_le_abs _).trans ?_
        rw [show c * t / (2 * β) = c / (2 * β) * t by ring, abs_mul, abs_of_pos hk0]
        exact mul_le_of_le_one_left (abs_nonneg t) hk1
      have hp0 : p 0 - p 1 = 0 := by
        by_contra hne
        have hq0 : q 0 - q 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero, zero_div, tanh_zero] at ha
          exact hne ha
        have h1 : |p 0 - p 1| ≤ |q 0 - q 1| := by rw [ha]; exact key _
        have h2 : |q 0 - q 1| < |p 0 - p 1| := by
          rw [hb]
          refine (abs_tanh_lt_abs (by positivity)).trans_le ?_
          rw [show c * (p 0 - p 1) / (2 * β) = c / (2 * β) * (p 0 - p 1) by ring, abs_mul,
            abs_of_pos hk0]
          exact mul_le_of_le_one_left (abs_nonneg _) hk1
        linarith
      have hq0 : q 0 - q 1 = 0 := by rw [hb, hp0]; simp
      constructor
      · rw [hp, hA, logitResponse_diag, hq0]; funext i; fin_cases i <;> simp
      · rw [hq, hA, logitResponse_diag, hp0]; funext i; fin_cases i <;> simp
    · rintro ⟨rfl, rfl⟩
      exact ⟨hresp_half.symm, hresp_half.symm⟩
  · intro hc2
    set k := c / (2 * β) with hk
    have hk1 : 1 < k := (one_lt_div (by positivity)).2 hc2
    set f : ℝ → ℝ := fun a => tanh (k * a) - a with hf
    have hfc : Continuous f :=
      ((contDiff_tanh (n := 0)).continuous.comp (continuous_const.mul continuous_id)).sub
        continuous_id
    have hd : HasDerivAt f (k - 1) 0 := by
      have h1 : HasDerivAt (fun a => tanh (k * a)) ((1 - tanh (k * 0) ^ 2) * (k * 1)) 0 :=
        (hasDerivAt_tanh (k * 0)).comp 0 ((hasDerivAt_id 0).const_mul k)
      have h2 := h1.sub (hasDerivAt_id' 0)
      simp only [mul_zero, tanh_zero, mul_one] at h2
      convert h2 using 1
      norm_num
    obtain ⟨a₀, ha₀0, ha₀1, hfa₀⟩ : ∃ a₀, 0 < a₀ ∧ a₀ < 1 ∧ 0 < f a₀ := by
      have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t⁻¹ • (f (0 + t) - f 0) :=
        hd.tendsto_slope_zero_right.eventually (lt_mem_nhds (by linarith))
      have hev2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t ∈ Set.Ioo 0 1 :=
        Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨t, ht, ht'⟩ := (hev.and hev2).exists
      have hf0 : f 0 = 0 := by simp [hf]
      rw [zero_add, hf0, smul_eq_mul] at ht
      have htt : f t = t * (t⁻¹ * (f t - 0)) := by
        have : t ≠ 0 := ht'.1.ne'
        field_simp
        ring
      exact ⟨t, ht'.1, ht'.2, by rw [htt]; exact mul_pos ht'.1 ht⟩
    have hf1 : f 1 < 0 := by simp only [hf]; linarith [tanh_lt_one (k * 1)]
    obtain ⟨a, ⟨haa₀, ha1⟩, hfa⟩ :=
      intermediate_value_Icc' (by linarith : a₀ ≤ 1) hfc.continuousOn ⟨hf1.le, hfa₀.le⟩
    have hfix : a = tanh (c * a / (2 * β)) := by
      simp only [hf] at hfa
      rw [show c * a / (2 * β) = k * a by rw [hk]; ring]
      linarith
    have hneg : tanh (c * -a / (2 * β)) = -a := by
      rw [show c * -a / (2 * β) = -(c * a / (2 * β)) by ring, tanh_neg, ← hfix]
    refine ⟨a, by linarith, ?_, hfix, ?_, ?_, ?_⟩
    · rw [hfix]; exact tanh_lt_one _
    · rw [IsLogitEquilibrium, hT, hA, logitResponse_diag_two, ← hfix]
      exact ⟨rfl, rfl⟩
    · have hv : ![(1 - a) / 2, (1 + a) / 2] = ![(1 + -a) / 2, (1 - -a) / 2] := by
        funext i
        fin_cases i
        · simp; ring
        · simp
      rw [IsLogitEquilibrium, hT, hA, hv, logitResponse_diag_two, hneg]
      exact ⟨rfl, rfl⟩
    · rw [IsLogitEquilibrium, hT]
      exact ⟨hresp_half.symm, hresp_half.symm⟩


-- A matrix with zero interaction gives a bilinear form that vanishes on vectors of sum zero.
private lemma sum_bilinear_eq_zero [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {C : X → Y → ℝ} (hC : interaction C = 0) {d : X → ℝ} (hd : ∑ x, d x = 0) {e : Y → ℝ}
    (he : ∑ y, e y = 0) : ∑ x, ∑ y, d x * C x y * e y = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have hsplit : ∀ x y, C x y = (C x y₀ - C x₀ y₀) + C x₀ y := fun x y => by
    have := abs_le_interaction C x x₀ y y₀
    rw [hC] at this
    have h0 := abs_nonpos_iff.1 this
    linarith
  calc ∑ x, ∑ y, d x * C x y * e y
      = ∑ x, (d x * (C x y₀ - C x₀ y₀) * ∑ y, e y + d x * ∑ y, C x₀ y * e y) := by
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun y _ => by rw [hsplit x y]; ring
    _ = 0 := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, hd, he]
        simp

-- The entropy term of two positive vectors is nonnegative and vanishes only when they are equal.
private lemma sum_mul_log_nonneg [Fintype X] {p p' : X → ℝ} (hp : ∀ x, 0 < p x)
    (hp' : ∀ x, 0 < p' x) :
    0 ≤ ∑ x, (p x - p' x) * (log (p x) - log (p' x)) ∧
      (∑ x, (p x - p' x) * (log (p x) - log (p' x)) = 0 → p = p') := by
  have hterm : ∀ x, 0 ≤ (p x - p' x) * (log (p x) - log (p' x)) := fun x => by
    rcases le_total (p' x) (p x) with h | h
    · exact mul_nonneg (by linarith) (by linarith [log_le_log (hp' x) h])
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [log_le_log (hp x) h])
  refine ⟨sum_nonneg fun x _ => hterm x, fun h0 => funext fun x => ?_⟩
  have hx := (sum_eq_zero_iff_of_nonneg fun x _ => hterm x).1 h0 x (mem_univ x)
  rcases mul_eq_zero.1 hx with h | h
  · linarith
  · exact log_injOn_pos (Set.mem_Ioi.2 (hp x)) (Set.mem_Ioi.2 (hp' x)) (by linarith)

-- The entropy term of two logit responses is the bilinear form of the payoffs.
private lemma mul_sum_log_logitResponse [Fintype X] [Fintype Y] [Nonempty X] (A : X → Y → ℝ)
    {β : ℝ} (hβ : β ≠ 0) (q q' : Y → ℝ) :
    β * ∑ x, (logitResponse A β q x - logitResponse A β q' x) *
        (log (logitResponse A β q x) - log (logitResponse A β q' x)) =
      ∑ x, ∑ y, (logitResponse A β q x - logitResponse A β q' x) * A x y * (q y - q' y) := by
  set p := logitResponse A β q with hp
  set p' := logitResponse A β q' with hp'
  set L := logSumExp (fun x => (∑ y, A x y * q y) / β)
  set L' := logSumExp (fun x => (∑ y, A x y * q' y) / β)
  have hlog : ∀ x, β * (log (p x) - log (p' x)) = ∑ y, A x y * (q y - q' y) - β * (L - L') := by
    intro x
    simp only [hp, hp', logitResponse, log_softmax]
    rw [show ∑ y, A x y * (q y - q' y) = ∑ y, A x y * q y - ∑ y, A x y * q' y by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun y _ => by ring]
    field_simp
    ring
  have hsum : ∑ x, (p x - p' x) = 0 := by
    rw [sum_sub_distrib, hp, hp', logitResponse, logitResponse, sum_softmax, sum_softmax]; ring
  calc β * ∑ x, (p x - p' x) * (log (p x) - log (p' x))
      = ∑ x, (p x - p' x) * (β * (log (p x) - log (p' x))) := by
        rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, ((p x - p' x) * ∑ y, A x y * (q y - q' y)) - (β * (L - L')) * ∑ x, (p x - p' x) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by rw [hlog]; ring
    _ = ∑ x, ∑ y, (p x - p' x) * A x y * (q y - q' y) := by
        rw [hsum, mul_zero]
        simp only [mul_sum]
        ring_nf

/-- **For finite nonempty action sets, temperatures $\beta_1, \beta_2 > 0$ and payoffs with
$I(A + B) = 0$, which means that $A(x, y) + B(x, y) = f(x) + g(y)$ for some functions $f$ and $g$,
for instance a zero-sum game $B = -A$, there is exactly one logit equilibrium.** Let $X$ and $Y$ be
finite nonempty sets of actions of the first and of the second player, $A$ and $B$ their payoff
matrices on $X \times Y$, and assume that $|M(x, y) - M(x', y) - M(x, y') + M(x', y')| = 0$ for
$M = A + B$ and all $x, x' \in X$ and $y, y' \in Y$. Let $\beta_1, \beta_2 > 0$ and
$\mathrm{softmax}(u)(x) = e^{u(x)}/\sum_{x'} e^{u(x')}$. Then there is exactly one pair $(p, q)$ of
a vector $p$ on $X$ and a vector $q$ on $Y$ with $p = \mathrm{softmax}(Aq/\beta_1)$ and
$q = \mathrm{softmax}(B^\top p/\beta_2)$, where $(Aq)(x) = \sum_y A(x, y) q(y)$ and
$(B^\top p)(y) = \sum_x B(x, y) p(x)$.

Source: derived here, except that, for $X = Y$, $A(x, y) = P(x, y)$ and $B(x, y) = -P(x, y)$ with $0
\le P(x, y) \le 1$ and $P(x, y) + P(y, x) = 1$ for all $x, y$, and $\beta_1 = \beta_2 = \tau$, it
also follows from the existence and uniqueness of the Nash equilibrium of the regularized preference
game of $P$ with the uniform reference policy and the regularization $\tau$, applied to its logit
equilibria, which are its Nash equilibria (not formalized): [R. Munos et al., *Nash Learning from
Human Feedback* (Section 3)][munos2024nash] (not read; unverified). Without $0 \le P \le 1$ it
follows in the same way from the library's statement of that result, whose generality is derived
there. Logit equilibria are the logit quantal response equilibria of R. D. McKelvey and T. R.
Palfrey, *Quantal response equilibria for normal form games*, Games and Economic Behavior 10 (1995),
6–38 (not read; unverified), who prove that they exist. -/
theorem zero_sum_game [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {A B : X → Y → ℝ}
    (hAB : interaction (A + B) = 0) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    ∃! s : (X → ℝ) × (Y → ℝ), IsLogitEquilibrium A B β₁ β₂ s.1 s.2 := by
  obtain ⟨p, q, hpq⟩ := exists_isLogitEquilibrium A B β₁ β₂
  refine ⟨(p, q), hpq, fun s hs => ?_⟩
  obtain ⟨p', q'⟩ := s
  change IsLogitEquilibrium A B β₁ β₂ p' q' at hs
  suffices hp : p' = p by
    have hq : q' = q := by rw [hs.2, hpq.2, hp]
    rw [hp, hq]
  have h1 : β₁ ≠ 0 := hβ₁.ne'
  have h2 : β₂ ≠ 0 := hβ₂.ne'
  have hD1 := mul_sum_log_logitResponse A h1 q' q
  have hD2 := mul_sum_log_logitResponse (fun y x => B x y) h2 p' p
  rw [← hs.1, ← hpq.1] at hD1
  rw [← hs.2, ← hpq.2] at hD2
  have hsp : ∑ x, (p' x - p x) = 0 := by
    rw [sum_sub_distrib, hs.1, hpq.1, logitResponse, logitResponse, sum_softmax, sum_softmax]
    ring
  have hsq : ∑ y, (q' y - q y) = 0 := by
    rw [sum_sub_distrib, hs.2, hpq.2, logitResponse, logitResponse, sum_softmax, sum_softmax]
    ring
  have hzero := sum_bilinear_eq_zero hAB hsp hsq
  have hT : ∑ x, ∑ y, (p' x - p x) * A x y * (q' y - q y) +
      ∑ y, ∑ x, (q' y - q y) * B x y * (p' x - p x) = 0 := by
    rw [sum_comm (f := fun y x => (q' y - q y) * B x y * (p' x - p x)), ← sum_add_distrib]
    rw [← hzero]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun y _ => by simp only [Pi.add_apply]; ring
  have hpos : ∀ x, 0 < p' x := fun x => by rw [hs.1]; exact softmax_pos _ x
  have hpos' : ∀ x, 0 < p x := fun x => by rw [hpq.1]; exact softmax_pos _ x
  have hqos : ∀ y, 0 < q' y := fun y => by rw [hs.2]; exact softmax_pos _ y
  have hqos' : ∀ y, 0 < q y := fun y => by rw [hpq.2]; exact softmax_pos _ y
  obtain ⟨hDp0, hDp⟩ := sum_mul_log_nonneg hpos hpos'
  obtain ⟨hDq0, -⟩ := sum_mul_log_nonneg hqos hqos'
  have hab : 0 < β₁ * β₂ := mul_pos hβ₁ hβ₂
  apply hDp
  set Dp := ∑ x, (p' x - p x) * (log (p' x) - log (p x))
  set Dq := ∑ y, (q' y - q y) * (log (q' y) - log (q y))
  have hlin : β₁ * Dp + β₂ * Dq = 0 := by rw [hD1, hD2]; exact hT
  have hsq1 : 0 < β₁ ^ 2 := by positivity
  have : β₁ ^ 2 * Dp = -(β₁ * β₂) * Dq := by linear_combination β₁ * hlin
  nlinarith [mul_nonneg hab.le hDq0]

/-- **For $\beta > 0$ and every real $a$ with $a = \tanh(ca/(2\beta))$, simultaneous logit updates
at the temperature $\beta$ in matching pennies with the stake $c$, started from
$((1 + a)/2, (1 - a)/2)$ for the first player and $(\tfrac12, \tfrac12)$ for the second, return to
the start after $4$ steps, and their two total variation distances to $(\tfrac12, \tfrac12)$ add up
to $|a|/2$ at every step, while $(\tfrac12, \tfrac12)$ for both players is the only logit
equilibrium.** Let both players have the actions $0$ and $1$, let the first player receive
$A(x, y) = c$ and the second $B(x, y) = -c$ when $x = y$, and both $0$ otherwise. Let $\beta > 0$,
let $a$ be a real number with $a = \tanh(ca/(2\beta))$, let
$\mathrm{softmax}(u)(x) = e^{u(x)}/\sum_{x'} e^{u(x')}$, let
$H(p, q) = (\mathrm{softmax}(Aq/\beta), \mathrm{softmax}(B^\top p/\beta))$ with
$(Aq)(x) = \sum_y A(x, y) q(y)$ and $(B^\top p)(y) = \sum_x B(x, y) p(x)$, let
$s_0 = (((1 + a)/2, (1 - a)/2), (\tfrac12, \tfrac12))$, $u = (\tfrac12, \tfrac12)$ and
$\mathrm{TV}(\mu, \nu) = \frac12 \sum |\mu - \nu|$. Then:

1. $H^4(s_0) = s_0$;
2. for every $k \ge 0$, the pair $(p_k, q_k) = H^k(s_0)$ has
   $\mathrm{TV}(p_k, u) + \mathrm{TV}(q_k, u) = |a|/2$;
3. a pair $(p, q)$ of vectors on $\{0, 1\}$ has $p = \mathrm{softmax}(Aq/\beta)$ and
   $q = \mathrm{softmax}(B^\top p/\beta)$ exactly when $p = q = u$.

For $a = 0$ the start is the equilibrium; for $c > 0$, a real $a \ne 0$ with
$a = \tanh(ca/(2\beta))$ exists exactly when $c > 2\beta$.

Source: derived here. -/
theorem matching_pennies {c β a : ℝ} (hβ : 0 < β) (hfix : a = tanh (c * a / (2 * β))) :
    (fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (logitResponse (fun x y => if x = y then c else 0) β s.2,
          logitResponse (fun y x => -(if x = y then c else 0)) β s.1))^[4]
        (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2) =
      (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2) ∧
    (∀ k : ℕ, tvDist ((fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (logitResponse (fun x y => if x = y then c else 0) β s.2,
          logitResponse (fun y x => -(if x = y then c else 0)) β s.1))^[k]
          (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2)).1 (fun _ => 1 / 2) +
      tvDist ((fun s : (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        (logitResponse (fun x y => if x = y then c else 0) β s.2,
          logitResponse (fun y x => -(if x = y then c else 0)) β s.1))^[k]
          (![(1 + a) / 2, (1 - a) / 2], fun _ => 1 / 2)).2 (fun _ => 1 / 2) = |a| / 2) ∧
    ∀ p q : Fin 2 → ℝ, IsLogitEquilibrium (fun x y => if x = y then c else 0)
      (fun x y => -(if x = y then c else 0)) β β p q ↔
        p = (fun _ => 1 / 2) ∧ q = fun _ => 1 / 2 := by
  set H : (Fin 2 → ℝ) × (Fin 2 → ℝ) → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun s =>
    (logitResponse (fun x y => if x = y then c else 0) β s.2,
      logitResponse (fun y x => -(if x = y then c else 0)) β s.1) with hH
  set V : ℝ → Fin 2 → ℝ := fun t => ![(1 + t) / 2, (1 - t) / 2] with hV
  have hhalf : (fun _ : Fin 2 => (1 : ℝ) / 2) = V 0 := by
    funext i; fin_cases i <;> simp [hV]
  have hstep : ∀ t u, H (V t, V u) = (V (tanh (c * u / (2 * β))), V (-tanh (c * t / (2 * β)))) :=
    fun t u => by
      simp only [hH, hV]
      rw [logitResponse_diag_two, logitResponse_neg_diag_two]
  have hneg : tanh (c * -a / (2 * β)) = -a := by
    rw [show c * -a / (2 * β) = -(c * a / (2 * β)) by ring, tanh_neg, ← hfix]
  have h0 : tanh (c * 0 / (2 * β)) = 0 := by simp
  have s1 : H (V a, V 0) = (V 0, V (-a)) := by rw [hstep, h0, ← hfix]
  have s2 : H (V 0, V (-a)) = (V (-a), V 0) := by rw [hstep, h0, hneg, neg_zero]
  have s3 : H (V (-a), V 0) = (V 0, V a) := by rw [hstep, h0, hneg, neg_neg]
  have s4 : H (V 0, V a) = (V a, V 0) := by rw [hstep, h0, ← hfix, neg_zero]
  have hstart : (![(1 + a) / 2, (1 - a) / 2], fun _ : Fin 2 => (1 : ℝ) / 2) = (V a, V 0) := by
    rw [hhalf]
  have hper : H^[4] (V a, V 0) = (V a, V 0) := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
    rw [s1, s2, s3, s4]
  have htv : ∀ t, tvDist (V t) (V 0) = |t| / 2 := fun t => by
    rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two, Fin.sum_univ_two]
    simp only [hV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [show (1 + t) / 2 - (1 + 0) / 2 = t / 2 by ring,
      show (1 - t) / 2 - (1 - 0) / 2 = -(t / 2) by ring, abs_neg, abs_div]
    norm_num
  have htv0 : tvDist (V 0) (V 0) = 0 := MathlibExt.Probability.MarkovMixing.tvDist_self _
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [hstart]
    exact hper
  · rw [hstart, hhalf, ← Function.IsPeriodicPt.iterate_mod_apply hper k]
    have hk : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases k % 4
    · simp only [Function.iterate_zero, id_eq]
      rw [htv, htv0]; ring
    · simp only [Function.iterate_one]
      rw [s1, htv0, htv, abs_neg]; ring
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [s1, s2, htv, htv0, abs_neg]; ring
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq]
      rw [s1, s2, s3, htv0, htv]; ring
  · have hAB : interaction ((fun x y : Fin 2 => if x = y then c else 0) +
        fun x y => -(if x = y then c else 0)) = 0 := by
      refine le_antisymm (Real.iSup_le (fun i => ?_) le_rfl) (interaction_nonneg _)
      simp
    obtain ⟨s, hs, huniq⟩ := zero_sum_game hAB hβ hβ
    have heq : IsLogitEquilibrium (fun x y : Fin 2 => if x = y then c else 0)
        (fun x y => -(if x = y then c else 0)) β β (V 0) (V 0) := by
      refine ⟨?_, ?_⟩
      · simp only [hV]
        rw [logitResponse_diag_two]
        simp
      · simp only [hV]
        rw [logitResponse_neg_diag_two]
        simp
    intro p q
    rw [hhalf]
    constructor
    · intro hpq
      have e1 := huniq (p, q) hpq
      have e2 := huniq (V 0, V 0) heq
      have := e1.trans e2.symm
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    · rintro ⟨rfl, rfl⟩
      exact heq

end Cslib.GameTheory.LogitEquilibriumUniqueness
