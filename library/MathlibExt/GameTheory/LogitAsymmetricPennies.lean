/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Logit equilibrium of asymmetric matching pennies: the own-payoff effect

In matching pennies with the row player's payoff for (Top, Left) raised to $x$, the Nash
equilibrium keeps the row player's probability of Top at $1/2$ and moves only the column player.
Do players who choose by noisy, logit best responses also ignore their own payoff?

* `existsUnique_logitEquilibrium`: for $x > -1$ and temperatures $\beta_1, \beta_2 > 0$ there is
  exactly one logit equilibrium $(p, q)$, with $p$ the probability of Top and $q$ that of Left.
* `logitEquilibrium_bounds`: for $\beta_1, \beta_2 > 0$ every logit equilibrium has, for $x > 1$,
  $p > 1/2$ and $1/(1 + x) < q < 1/2$; for $-1 < x < 1$, $p < 1/2$ and $1/2 < q < 1/(1 + x)$; for
  $x = 1$, $p = q = 1/2$.
* `logitEquilibrium_strictMono`: raising $x$ to $x' \ge -1$ strictly raises $p$ and strictly lowers
  $q$, at every pair of temperatures $\beta_1, \beta_2 > 0$.

**Reading.** For $x > 0$ the only Nash equilibrium of this game is $(1/2, 1/(1 + x))$, by the
classification of real $2 \times 2$ games with crossing payoff differences
(`isBimatrixNash_iff_of_crossing`): raising its own payoff does not change how the row player mixes.
In the logit equilibrium it does: for $\beta_1, \beta_2 > 0$ the probability of Top increases
strictly with $x > 0$ and is above $1/2$ when $x > 1$, while for $x > 0$ with $x \ne 1$ the column
player's probability of Left lies strictly between its Nash value $1/(1 + x)$ and $1/2$.

Nothing is claimed about the limit of the logit equilibrium as the temperatures tend to $0$, or
about quantal responses other than the logit one.

## References

* R. D. McKelvey and T. R. Palfrey, *Quantal response equilibria for normal form games*, Games and
  Economic Behavior 10 (1995).
* J. K. Goeree and C. A. Holt, *Ten little treasures of game theory and ten intuitive
  contradictions*, American Economic Review 91 (2001).
* J. K. Goeree, C. A. Holt and T. R. Palfrey, *Regular quantal response equilibrium*, Experimental
  Economics 8 (2005).
-/

@[expose] public section

namespace MathlibExt.GameTheory.LogitAsymmetricPennies

open Real Set

/-! ### The two logit responses -/

-- The row player's logit response increases strictly in the column's probability of Left.
private lemma row_lt {x β₁ q q' : ℝ} (hx : 0 < x + 1) (h1 : 0 < β₁) (h : q < q') :
    sigmoid (((x + 1) * q - 1) / β₁) < sigmoid (((x + 1) * q' - 1) / β₁) :=
  sigmoid_lt (div_lt_div_of_pos_right (by nlinarith) h1)

-- The column player's logit response decreases strictly in the row's probability of Top.
private lemma col_lt {β₂ p p' : ℝ} (h2 : 0 < β₂) (h : p < p') :
    sigmoid ((1 - 2 * p') / β₂) < sigmoid ((1 - 2 * p) / β₂) :=
  sigmoid_lt (div_lt_div_of_pos_right (by linarith) h2)

/-! ### Documented results -/

/-- **In asymmetric matching pennies with row payoff $x > -1$ at (Top, Left), every pair of
temperatures $\beta_1, \beta_2 > 0$ gives exactly one logit equilibrium.** In asymmetric matching
pennies the row player chooses Top or Bottom and the column player Left or Right; the row player
earns $x$ at (Top, Left), $1$ at (Bottom, Right) and $0$ otherwise, and the column player earns $1$
at (Top, Right) and at (Bottom, Left) and $0$ otherwise. When the row player plays Top with
probability $p$ and the column player Left with probability $q$, Top earns $x q$ and Bottom $1 - q$
on average, and Left earns $1 - p$ and Right $p$. For temperatures $\beta_1, \beta_2 > 0$, a logit
equilibrium is a pair $(p, q)$ in which each player chooses each of its actions with probability
proportional to the exponential of the action's average payoff divided by the player's temperature:
$p = \sigma(((x + 1) q - 1) / \beta_1)$ and $q = \sigma((1 - 2 p) / \beta_2)$, with
$\sigma(z) = 1 / (1 + e^{-z})$. Let $x > -1$ and $\beta_1, \beta_2 > 0$. Then exactly one pair of
real numbers $(p, q)$ satisfies the two equations.

Source: the logit equilibrium is that of R. D. McKelvey and T. R. Palfrey, *Quantal response
equilibria for normal form games*, Games and Economic Behavior 10 (1995), where in substance its
existence in every finite game is shown. Derived here: the uniqueness in this game at every pair of
temperatures, with its proof. -/
theorem existsUnique_logitEquilibrium {x β₁ β₂ : ℝ} (hx : -1 < x) (h1 : 0 < β₁) (h2 : 0 < β₂) :
    ∃! pq : ℝ × ℝ, pq.1 = sigmoid (((x + 1) * pq.2 - 1) / β₁) ∧
      pq.2 = sigmoid ((1 - 2 * pq.1) / β₂) := by
  have hx' : 0 < x + 1 := by linarith
  set h : ℝ → ℝ := fun p => sigmoid (((x + 1) * sigmoid ((1 - 2 * p) / β₂) - 1) / β₁) - p
  have hc : ContinuousOn h (Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [h]
    fun_prop
  have hlo : 0 ≤ h 0 := by
    simp only [h]
    linarith [sigmoid_pos (((x + 1) * sigmoid ((1 - 2 * 0) / β₂) - 1) / β₁)]
  have hhi : h 1 ≤ 0 := by
    simp only [h]
    linarith [sigmoid_lt_one (((x + 1) * sigmoid ((1 - 2 * 1) / β₂) - 1) / β₁)]
  obtain ⟨p, -, hp⟩ := intermediate_value_Icc' zero_le_one hc ⟨hhi, hlo⟩
  refine ⟨(p, sigmoid ((1 - 2 * p) / β₂)), ⟨?_, rfl⟩, ?_⟩
  · simp only [h] at hp
    linarith
  · rintro ⟨p', q'⟩ ⟨e1, e2⟩
    simp only at e1 e2
    have hpp : p' = p := by
      rcases lt_trichotomy p' p with hlt | heq | hgt
      · exfalso
        have hq := col_lt h2 hlt
        rw [← e2] at hq
        have := row_lt hx' h1 hq
        simp only [h] at hp
        rw [← e1] at this
        linarith
      · exact heq
      · exfalso
        have hq := col_lt h2 hgt
        rw [← e2] at hq
        have := row_lt hx' h1 hq
        simp only [h] at hp
        rw [← e1] at this
        linarith
    subst hpp
    exact Prod.ext rfl e2

/-- **In asymmetric matching pennies with temperatures $\beta_1, \beta_2 > 0$, a logit equilibrium
has $p > 1/2$ and $1/(1 + x) < q < 1/2$ when $x > 1$, $p < 1/2$ and $1/2 < q < 1/(1 + x)$ when
$-1 < x < 1$, and $p = q = 1/2$ when $x = 1$.** In asymmetric matching pennies the row player
chooses Top or Bottom and the column player Left or Right; the row player earns $x$ at (Top, Left),
$1$ at (Bottom, Right) and $0$ otherwise, and the column player earns $1$ at (Top, Right) and at
(Bottom, Left) and $0$ otherwise. When the row player plays Top with probability $p$ and the column
player Left with probability $q$, Top earns $x q$ and Bottom $1 - q$ on average, and Left earns
$1 - p$ and Right $p$. For temperatures $\beta_1, \beta_2 > 0$, a logit equilibrium is a pair
$(p, q)$ in which each player chooses each of its actions with probability proportional to the
exponential of the action's average payoff divided by the player's temperature:
$p = \sigma(((x + 1) q - 1) / \beta_1)$ and $q = \sigma((1 - 2 p) / \beta_2)$, with
$\sigma(z) = 1 / (1 + e^{-z})$. Let $\beta_1, \beta_2 > 0$ and let $(p, q)$ satisfy the two
equations. Then $1/2 < p$ and $1/(1 + x) < q < 1/2$ if $x > 1$; $p < 1/2$ and $1/2 < q < 1/(1 + x)$
if $-1 < x < 1$; and $p = q = 1/2$ if $x = 1$.

Source: in substance, these bounds for the regular quantal response equilibria of this game are in
J. K. Goeree, C. A. Holt and T. R. Palfrey, *Regular quantal response equilibrium*, Experimental
Economics 8 (2005). Derived here: the proof for logit equilibria at every pair of temperatures. -/
theorem logitEquilibrium_bounds {x β₁ β₂ p q : ℝ} (h1 : 0 < β₁) (h2 : 0 < β₂)
    (hp : p = sigmoid (((x + 1) * q - 1) / β₁)) (hq : q = sigmoid ((1 - 2 * p) / β₂)) :
    (1 < x → 1 / 2 < p ∧ 1 / (1 + x) < q ∧ q < 1 / 2) ∧
      (-1 < x → x < 1 → p < 1 / 2 ∧ 1 / 2 < q ∧ q < 1 / (1 + x)) ∧
      (x = 1 → p = 1 / 2 ∧ q = 1 / 2) := by
  have half : sigmoid 0 = 1 / 2 := by rw [sigmoid_zero]; norm_num
  -- the signs of the arguments decide the side of one half
  have pgt : ∀ z, 0 < z → 1 / 2 < sigmoid z := fun z hz => half ▸ sigmoid_lt hz
  have plt : ∀ z, z < 0 → sigmoid z < 1 / 2 := fun z hz => half ▸ sigmoid_lt hz
  have qpos : 0 < q := hq ▸ sigmoid_pos _
  refine ⟨fun hx => ?_, fun hx hx1 => ?_, fun hx => ?_⟩
  · have hp2 : 1 / 2 < p := by
      by_contra hc
      push Not at hc
      have hq2 : 1 / 2 ≤ q := by
        rw [hq]
        rcases eq_or_lt_of_le hc with e | e
        · rw [e]; norm_num [half]
        · exact (pgt _ (div_pos (by linarith) h2)).le
      have : 1 / 2 < p := hp ▸ pgt _ (div_pos (by nlinarith) h1)
      linarith
    have hq2 : q < 1 / 2 := hq ▸ plt _ (div_neg_of_neg_of_pos (by linarith) h2)
    have hD : 0 < (x + 1) * q - 1 := by
      by_contra hc
      push Not at hc
      have : p ≤ 1 / 2 := by
        rw [hp]
        rcases eq_or_lt_of_le hc with e | e
        · rw [e]; norm_num [half]
        · exact (plt _ (div_neg_of_neg_of_pos e h1)).le
      linarith
    refine ⟨hp2, ?_, hq2⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · have hx' : 0 < x + 1 := by linarith
    have hp2 : p < 1 / 2 := by
      by_contra hc
      push Not at hc
      have hq2 : q ≤ 1 / 2 := by
        rw [hq]
        rcases eq_or_lt_of_le hc with e | e
        · rw [← e]; norm_num [half]
        · exact (plt _ (div_neg_of_neg_of_pos (by linarith) h2)).le
      have : p < 1 / 2 := hp ▸ plt _ (div_neg_of_neg_of_pos (by nlinarith) h1)
      linarith
    have hq2 : 1 / 2 < q := hq ▸ pgt _ (div_pos (by linarith) h2)
    have hD : (x + 1) * q - 1 < 0 := by
      by_contra hc
      push Not at hc
      have : 1 / 2 ≤ p := by
        rw [hp]
        rcases eq_or_lt_of_le hc with e | e
        · rw [← e]; norm_num [half]
        · exact (pgt _ (div_pos e h1)).le
      linarith
    refine ⟨hp2, hq2, ?_⟩
    rw [lt_div_iff₀ (by linarith)]
    linarith
  · subst hx
    rcases lt_trichotomy p (1 / 2) with h | h | h
    · exfalso
      have hq2 : 1 / 2 < q := hq ▸ pgt _ (div_pos (by linarith) h2)
      have : 1 / 2 < p := hp ▸ pgt _ (div_pos (by linarith) h1)
      linarith
    · refine ⟨h, ?_⟩
      rw [hq, h]
      norm_num [half]
    · exfalso
      have hq2 : q < 1 / 2 := hq ▸ plt _ (div_neg_of_neg_of_pos (by linarith) h2)
      have : p < 1 / 2 := hp ▸ plt _ (div_neg_of_neg_of_pos (by linarith) h1)
      linarith

/-- **In asymmetric matching pennies with temperatures $\beta_1, \beta_2 > 0$, raising the row
payoff at (Top, Left) from $x$ to $x' > x$, with $x' \ge -1$, strictly raises the row player's
probability of Top and strictly lowers the column player's probability of Left in logit
equilibrium.** In asymmetric matching pennies the row player chooses Top or Bottom and the column
player Left or Right; the row player earns $x$ at (Top, Left), $1$ at (Bottom, Right) and $0$
otherwise, and the column player earns $1$ at (Top, Right) and at (Bottom, Left) and $0$ otherwise.
When the row player plays Top with probability $p$ and the column player Left with probability $q$,
Top earns $x q$ and Bottom $1 - q$ on average, and Left earns $1 - p$ and Right $p$. For
temperatures $\beta_1, \beta_2 > 0$, a logit equilibrium is a pair $(p, q)$ in which each player
chooses each of its actions with probability proportional to the exponential of the action's average
payoff divided by the player's temperature: $p = \sigma(((x + 1) q - 1) / \beta_1)$ and
$q = \sigma((1 - 2 p) / \beta_2)$, with $\sigma(z) = 1 / (1 + e^{-z})$. Let $\beta_1, \beta_2 > 0$
and $x < x'$ with $x' \ge -1$, let $(p, q)$ satisfy the two equations with the payoff $x$ and
$(p', q')$ with the payoff $x'$. Then $p < p'$ and $q' < q$.

Source: in substance, the reaction of a player to its own payoff in this game is in J. K. Goeree and
C. A. Holt, *Ten little treasures of game theory and ten intuitive contradictions*, American
Economic Review 91 (2001), and its direction for regular quantal response equilibria in J. K.
Goeree, C. A. Holt and T. R. Palfrey, *Regular quantal response equilibrium*, Experimental Economics
8 (2005). Derived here: the strict monotonicity for logit equilibria at every pair of temperatures,
with its proof. -/
theorem logitEquilibrium_strictMono {x x' β₁ β₂ p q p' q' : ℝ} (hx' : -1 ≤ x') (hxx : x < x')
    (h1 : 0 < β₁) (h2 : 0 < β₂)
    (hp : p = sigmoid (((x + 1) * q - 1) / β₁)) (hq : q = sigmoid ((1 - 2 * p) / β₂))
    (hp' : p' = sigmoid (((x' + 1) * q' - 1) / β₁)) (hq' : q' = sigmoid ((1 - 2 * p') / β₂)) :
    p < p' ∧ q' < q := by
  have qpos : 0 < q := hq ▸ sigmoid_pos _
  have hpp : p < p' := by
    by_contra hc
    push Not at hc
    have hqq : q ≤ q' := by
      rw [hq, hq']
      exact sigmoid_le (div_le_div_of_nonneg_right (by linarith) h2.le)
    have : p < p' := by
      rw [hp, hp']
      exact sigmoid_lt (div_lt_div_of_pos_right (by nlinarith) h1)
    linarith
  exact ⟨hpp, hq' ▸ hq ▸ col_lt h2 hpp⟩

end MathlibExt.GameTheory.LogitAsymmetricPennies

end
