/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import MathlibExt.Algebra.Order.Field.AffineRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The zero-one rule of optimal diet choice as a Nash equilibrium

A predator searches microhabitats one at a time. Each search takes the time `τs` and finds a prey
of type `1` with probability `p₁`, of type `2` with probability `p₂`, and nothing otherwise. An
encountered prey of type `i` is attacked with probability `qᵢ`; an attack takes the handling time
`hᵢ` and yields the energy `eᵢ`. By renewal theory the long-term energy intake rate is
`R(q₁, q₂) = (p₁ q₁ e₁ + p₂ q₂ e₂) / (τs + p₁ q₁ h₁ + p₂ q₂ h₂)`
(`DietChoiceParams.energyIntakeRate`), with functional responses
`fᵢ = pᵢ qᵢ / (τs + p₁ q₁ h₁ + p₂ q₂ h₂)` (`DietChoiceParams.dietFunctionalResponse`). Treating the
two decision nodes as players with the common payoff `R` gives a strategic game
(`DietChoiceParams.dietChoiceGame`) whose Nash equilibria, when prey `1` is the more profitable
type, are exactly the optimal diets: the zero-one rule.

## Main results

The first four results and `DietChoiceParams.dietChoiceGame_isNash_iff` assume positive `τs`, `p₁`,
`p₂`, `e₁`, `e₂`, `h₁`, `h₂` and `e₂ / h₂ < e₁ / h₁`; the others need neither positivity nor the
ranking.

* `DietChoiceParams.energyIntakeRate_lt_energyIntakeRate_one`: attacking prey `1` strictly
  dominates, `R(q₁, q₂) < R(1, q₂)` for `q₁ < 1`.
* `DietChoiceParams.isOptimalDiet_zero_one`: every optimal diet has `q₁ = 1`, and `q₂ = 1`, `0`
  or any value in `[0, 1]` according as `e₂ / h₂` is greater than, less than or equal to
  `p₁ e₁ / (τs + p₁ h₁)`.
* `DietChoiceParams.criticalEncounterProb_spec`: the same comparison is `p₁ < p₁*`, `p₁ > p₁*` or
  `p₁ = p₁*` for `p₁* = e₂ τs / (e₁ h₂ - e₂ h₁) > 0`, and prey `2` is taken in every optimal diet
  exactly when `p₁ < p₁*`.
* `DietChoiceParams.isOptimalDiet_independent_of_p₂`: the optimal diets do not change with `p₂`.
* `DietChoiceParams.dietChoiceGame_isNash_of_isOptimalDiet` and
  `DietChoiceParams.dietChoiceGame_isNash_iff`: optimal diets are Nash equilibria, the Nash
  equilibria are exactly the optimal diets, and at `p₁ = p₁*` they form the segment `{1} × [0, 1]`.
* `DietChoiceParams.dietFunctionalResponse_eq_density`: with `τs = 1 / N` and encounter
  probabilities `x / N` and `y / N`, the functional responses in densities, and the Holling type II
  response `x / (1 + x h₁)` for one prey type.
* `exists_suboptimal_isNash_recognitionGame`: in the larger prey recognition game
  (`PreyRecognitionParams.recognitionGame`) a Nash equilibrium can be suboptimal.

## Implementation notes

* **Hypotheses.** The page also assumes `p₁ + p₂ ≤ 1`, which makes the encounter probabilities a
  probability distribution; the results do not use it. Strict ranking `e₂ / h₂ < e₁ / h₁` gives
  `e₁ h₂ - e₂ h₁ > 0`, so the critical encounter probability is positive; when the ranking fails the
  division in `criticalEncounterProb` may be by `0`, read as `x / 0 = 0`, and no result uses it.
* **Players.** In `dietChoiceGame` player `0` is the decision node of prey `1` and player `1` that
  of prey `2`; a profile `σ` gives `q₁ = σ 0` and `q₂ = σ 1`. Nash equilibria are
  `MathlibExt.GameTheory.StrategicGame.IsNash`, which is the source's condition (3).
* **Monotonicity.** For fixed `q₂`, `R` is a ratio of affine functions of `q₁` with a positive
  determinant `p₁ (e₁ τs + p₂ q₂ (e₁ h₂ - e₂ h₁))`, and at `q₁ = 1` a ratio of affine functions of
  `q₂` whose determinant has the sign of `e₂ (τs + p₁ h₁) - p₁ e₁ h₂`
  (`MathlibExt.Algebra.Order.Field.AffineRatio`).
* **Prey recognition.** `recognitionIntakeRate` is the rate (12) of the source's reduced
  recognition tree, in which a predator never leaves an encountered prey and always attacks a
  recognized prey of type `1`; `exists_suboptimal_isNash_recognitionGame` uses the parameters of
  its Figure 7(a).

## References

* R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response
  and optimal foraging behavior", PLoS ONE 9 (2014), e88773: sections "Decision trees and the
  functional response for two prey types", "Decision trees and extensive form games" and "Prey
  recognition effects", Eqs. (1)–(4) and (12), Figures 1, 2, 6 and 7.
-/

@[expose] public section

open Set
open MathlibExt.GameTheory

namespace Domains.Biology.Ecology.OptimalDietChoice

/-- **Parameters of the two-prey diet choice model.** The search time $\tau_s$, the probabilities
$p_1$ and $p_2$ of encountering a prey of type $1$ or $2$ in one search, and for each prey type $i$
the energy $e_i$ gained and the handling time $h_i$ spent when it is attacked. Any values are
allowed.

Source: introduced here, for the parameters of the two-prey decision tree of R. Cressman,
V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal
foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and the functional
response for two prey types" (Figure 1), which are stated there for prey $A$ and $B$ scattered
at random among $N$ microhabitats, at most one prey in each, encountered with probabilities
$p_A = x / N$ and $p_B = y / N$ for densities $x$ and $y$, a search time $\tau_s$, handling times
$\tau_{Ah}$ and $\tau_{Bh}$, and nutritional values $\pi_A$ and $\pi_B$. -/
structure DietChoiceParams where
  /-- The search time `τ_s` of one microhabitat. -/
  τs : ℝ
  /-- The probability `p₁` of encountering a prey of type `1` in one search. -/
  p₁ : ℝ
  /-- The probability `p₂` of encountering a prey of type `2` in one search. -/
  p₂ : ℝ
  /-- The energy `e₁` gained from a prey of type `1`. -/
  e₁ : ℝ
  /-- The energy `e₂` gained from a prey of type `2`. -/
  e₂ : ℝ
  /-- The handling time `h₁` of a prey of type `1`. -/
  h₁ : ℝ
  /-- The handling time `h₂` of a prey of type `2`. -/
  h₂ : ℝ

namespace DietChoiceParams

variable (P : DietChoiceParams)

/-- **Energy intake rate of a two-prey diet.** For parameters `P` (search time $\tau_s$,
encounter probabilities $p_1, p_2$, energies $e_1, e_2$ and handling times $h_1, h_2$) and attack
probabilities $q_1$ and $q_2$ of the two prey types, the rate
$R(q_1, q_2) = (p_1 q_1 e_1 + p_2 q_2 e_2) / (\tau_s + p_1 q_1 h_1 + p_2 q_2 h_2)$, read as the
mean energy gained in one cycle of search and handling over the mean length of the cycle, with
the value $0$ when the denominator is $0$.

Source: introduced here, for the energy intake rate $f(q_A, q_B)$ of R. Cressman, V. Křivan,
J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal foraging
behavior", PLoS ONE 9 (2014), e88773, Eq. (1), which is stated there for attack probabilities
$q_A, q_B \in [0, 1]$ in the two-prey decision tree of Figure 1, as the long-term intake rate
given by renewal theory. -/
noncomputable def energyIntakeRate (q₁ q₂ : ℝ) : ℝ :=
  (P.p₁ * q₁ * P.e₁ + P.p₂ * q₂ * P.e₂) / (P.τs + P.p₁ * q₁ * P.h₁ + P.p₂ * q₂ * P.h₂)

/-- **Functional responses of a two-prey diet.** For parameters `P` (search time $\tau_s$,
encounter probabilities $p_1, p_2$ and handling times $h_1, h_2$) and attack probabilities $q_1$
and $q_2$, the vector of the two functional responses $f_1 = p_1 q_1 / D$ and $f_2 = p_2 q_2 / D$,
where $D = \tau_s + p_1 q_1 h_1 + p_2 q_2 h_2$, read as the long-term numbers of prey of each type
killed per unit time, with the value $0$ when $D = 0$.

Source: introduced here, for the functional responses $f_A(q_A, q_B)$ and $f_B(q_A, q_B)$ of
R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response
and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and the
functional response for two prey types", which are stated there for attack probabilities
$q_A, q_B \in [0, 1]$ in the two-prey decision tree of Figure 1. -/
noncomputable def dietFunctionalResponse (q₁ q₂ : ℝ) : Fin 2 → ℝ :=
  ![P.p₁ * q₁ / (P.τs + P.p₁ * q₁ * P.h₁ + P.p₂ * q₂ * P.h₂),
    P.p₂ * q₂ / (P.τs + P.p₁ * q₁ * P.h₁ + P.p₂ * q₂ * P.h₂)]

/-- **Critical encounter probability of the zero-one rule.** For parameters `P` (search time
$\tau_s$, energies $e_1, e_2$ and handling times $h_1, h_2$), the number
$p_1^* = e_2 \tau_s / (e_1 h_2 - e_2 h_1)$, with the value $0$ when $e_1 h_2 = e_2 h_1$.

Source: introduced here, for the critical encounter probability $p_A^*$ of R. Cressman,
V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal
foraging behavior", PLoS ONE 9 (2014), e88773, Eq. (2), which is stated there for prey $A$ more
profitable than prey $B$, $\pi_A / \tau_{Ah} > \pi_B / \tau_{Bh}$. -/
noncomputable def criticalEncounterProb : ℝ := P.e₂ * P.τs / (P.e₁ * P.h₂ - P.e₂ * P.h₁)

/-- **Optimal two-prey diets.** For parameters `P`, a pair $(q_1, q_2)$ of attack probabilities is
an optimal diet when $q_1, q_2 \in [0, 1]$ and $R(r_1, r_2) \le R(q_1, q_2)$ for all
$r_1, r_2 \in [0, 1]$, where $R$ is the energy intake rate (`energyIntakeRate`).

Source: introduced here, for the optimal foraging strategies of R. Cressman, V. Křivan,
J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal foraging
behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and extensive form games", which
are stated there as the maximizers of the energy intake rate (1) over $q_A, q_B \in [0, 1]$. -/
def IsOptimalDiet (q₁ q₂ : ℝ) : Prop :=
  q₁ ∈ Icc (0 : ℝ) 1 ∧ q₂ ∈ Icc (0 : ℝ) 1 ∧
    ∀ r₁ ∈ Icc (0 : ℝ) 1, ∀ r₂ ∈ Icc (0 : ℝ) 1, P.energyIntakeRate r₁ r₂ ≤ P.energyIntakeRate q₁ q₂

/-- **The two-prey diet choice game.** For parameters `P`, the strategic game with two players
$0$ and $1$, the decision nodes of the two prey types, in which player $0$ chooses the attack
probability $q_1 \in [0, 1]$ of prey type $1$, player $1$ chooses the attack probability
$q_2 \in [0, 1]$ of prey type $2$, and both receive the energy intake rate $R(q_1, q_2)$
(`energyIntakeRate`).

Source: introduced here, for the two-player foraging game of R. Cressman, V. Křivan,
J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal foraging
behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and extensive form games", which
is stated there as the agent normal form of the decision tree of Figure 1: player $1$ at the node
of prey $A$ and player $2$ at the node of prey $B$, with strategy sets $[0, 1]$ and the common
payoff (1). -/
noncomputable def dietChoiceGame : StrategicGame (Fin 2) (fun _ => Icc (0 : ℝ) 1) where
  payoff _ σ := P.energyIntakeRate (σ 0) (σ 1)
  strategy_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩⟩

/-! ### The intake rate in each variable -/

-- The standing hypotheses: positive search time, encounter probabilities, energies and handling
-- times, and prey `1` strictly more profitable than prey `2`.
private structure Hyps : Prop where
  hτs : 0 < P.τs
  hp₁ : 0 < P.p₁
  hp₂ : 0 < P.p₂
  he₁ : 0 < P.e₁
  he₂ : 0 < P.e₂
  hh₁ : 0 < P.h₁
  hh₂ : 0 < P.h₂
  hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁

variable {P}

private theorem Hyps.det_pos (h : P.Hyps) : 0 < P.e₁ * P.h₂ - P.e₂ * P.h₁ := by
  have := (div_lt_div_iff₀ h.hh₂ h.hh₁).1 h.hrank
  linarith

private theorem Hyps.den_pos (h : P.Hyps) {q₁ q₂ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) :
    0 < P.τs + P.p₁ * q₁ * P.h₁ + P.p₂ * q₂ * P.h₂ := by
  have h1 : 0 ≤ P.p₁ * q₁ * P.h₁ := mul_nonneg (mul_nonneg h.hp₁.le hq₁) h.hh₁.le
  have h2 : 0 ≤ P.p₂ * q₂ * P.h₂ := mul_nonneg (mul_nonneg h.hp₂.le hq₂) h.hh₂.le
  linarith [h.hτs]

-- The intake rate as a ratio of affine functions of `q₁`.
private theorem rate_eq_left (q₁ q₂ : ℝ) : P.energyIntakeRate q₁ q₂ =
    (P.p₂ * q₂ * P.e₂ + P.p₁ * P.e₁ * q₁) / (P.τs + P.p₂ * q₂ * P.h₂ + P.p₁ * P.h₁ * q₁) := by
  unfold energyIntakeRate
  congr 1 <;> ring

-- At `q₁ = 1`, the intake rate as a ratio of affine functions of `q₂`.
private theorem rate_eq_right (q₂ : ℝ) : P.energyIntakeRate 1 q₂ =
    (P.p₁ * P.e₁ + P.p₂ * P.e₂ * q₂) / (P.τs + P.p₁ * P.h₁ + P.p₂ * P.h₂ * q₂) := by
  unfold energyIntakeRate
  congr 1 <;> ring

/- For every `q₂ ≥ 0`, the intake rate strictly increases in `q₁` on `[0, 1]`: the determinant is
`p₁ (e₁ τs + p₂ q₂ (e₁ h₂ - e₂ h₁)) > 0`. -/
private theorem strictMonoOn_left (h : P.Hyps) {q₂ : ℝ} (hq₂ : 0 ≤ q₂) :
    StrictMonoOn (fun q₁ => P.energyIntakeRate q₁ q₂) (Icc 0 1) := by
  have hden : ∀ x ∈ Icc (0 : ℝ) 1, 0 < P.τs + P.p₂ * q₂ * P.h₂ + P.p₁ * P.h₁ * x := by
    intro x hx
    have := h.den_pos hx.1 hq₂
    linarith
  have hdet : 0 < P.p₁ * P.e₁ * (P.τs + P.p₂ * q₂ * P.h₂) - P.p₂ * q₂ * P.e₂ * (P.p₁ * P.h₁) := by
    have e : P.p₁ * P.e₁ * (P.τs + P.p₂ * q₂ * P.h₂) - P.p₂ * q₂ * P.e₂ * (P.p₁ * P.h₁) =
        P.p₁ * (P.e₁ * P.τs + P.p₂ * q₂ * (P.e₁ * P.h₂ - P.e₂ * P.h₁)) := by ring
    rw [e]
    exact mul_pos h.hp₁ (add_pos_of_pos_of_nonneg (mul_pos h.he₁ h.hτs)
      (mul_nonneg (mul_nonneg h.hp₂.le hq₂) h.det_pos.le))
  have := MathlibExt.strictMonoOn_affineRatio hden hdet
  have e : (fun q₁ => P.energyIntakeRate q₁ q₂) = fun x =>
      (P.p₂ * q₂ * P.e₂ + P.p₁ * P.e₁ * x) / (P.τs + P.p₂ * q₂ * P.h₂ + P.p₁ * P.h₁ * x) :=
    funext fun x => rate_eq_left x q₂
  rw [e]
  exact this

private theorem rate_lt_rate_one_left (h : P.Hyps) {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Ico (0 : ℝ) 1)
    (hq₂ : 0 ≤ q₂) : P.energyIntakeRate q₁ q₂ < P.energyIntakeRate 1 q₂ :=
  strictMonoOn_left h hq₂ ⟨hq₁.1, hq₁.2.le⟩ ⟨zero_le_one, le_rfl⟩ hq₁.2

private theorem rate_le_rate_one_left (h : P.Hyps) {q₁ q₂ : ℝ} (hq₁ : q₁ ∈ Icc (0 : ℝ) 1)
    (hq₂ : 0 ≤ q₂) : P.energyIntakeRate q₁ q₂ ≤ P.energyIntakeRate 1 q₂ := by
  rcases hq₁.2.lt_or_eq with hlt | heq
  · exact (rate_lt_rate_one_left h ⟨hq₁.1, hlt⟩ hq₂).le
  · rw [heq]

-- The sign of the profitability comparison of the zero-one rule.
private noncomputable def Δ (P : DietChoiceParams) : ℝ :=
  P.e₂ * (P.τs + P.p₁ * P.h₁) - P.p₁ * P.e₁ * P.h₂

private theorem lt_iff_Δ_pos (h : P.Hyps) :
    P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) < P.e₂ / P.h₂ ↔ 0 < Δ P := by
  have hd : 0 < P.τs + P.p₁ * P.h₁ := by
    have := mul_pos h.hp₁ h.hh₁
    linarith [h.hτs]
  rw [div_lt_div_iff₀ hd h.hh₂, Δ]
  constructor <;> intro <;> linarith

private theorem gt_iff_Δ_neg (h : P.Hyps) :
    P.e₂ / P.h₂ < P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) ↔ Δ P < 0 := by
  have hd : 0 < P.τs + P.p₁ * P.h₁ := by
    have := mul_pos h.hp₁ h.hh₁
    linarith [h.hτs]
  rw [div_lt_div_iff₀ h.hh₂ hd, Δ]
  constructor <;> intro <;> linarith

private theorem eq_iff_Δ_eq_zero (h : P.Hyps) :
    P.e₂ / P.h₂ = P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) ↔ Δ P = 0 := by
  have hd : 0 < P.τs + P.p₁ * P.h₁ := by
    have := mul_pos h.hp₁ h.hh₁
    linarith [h.hτs]
  rw [div_eq_div_iff h.hh₂.ne' hd.ne', Δ]
  constructor <;> intro <;> linarith

private theorem den_right_pos (h : P.Hyps) {q₂ : ℝ} (hq₂ : 0 ≤ q₂) :
    0 < P.τs + P.p₁ * P.h₁ + P.p₂ * P.h₂ * q₂ := by
  have := h.den_pos (q₁ := 1) zero_le_one hq₂
  linarith

-- The determinant of the intake rate as a function of `q₂` at `q₁ = 1` is `p₂ Δ`.
private theorem det_right :
    P.p₂ * P.e₂ * (P.τs + P.p₁ * P.h₁) - P.p₁ * P.e₁ * (P.p₂ * P.h₂) = P.p₂ * Δ P := by
  unfold Δ
  ring

/- An optimal diet is a pair `(1, q₂)` with `q₂` a best response to `q₁ = 1`, and conversely. -/
private theorem isOptimalDiet_iff (h : P.Hyps) (q₁ q₂ : ℝ) :
    P.IsOptimalDiet q₁ q₂ ↔ q₁ = 1 ∧ q₂ ∈ Icc (0 : ℝ) 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate 1 t ≤ P.energyIntakeRate 1 q₂ := by
  constructor
  · rintro ⟨hq₁, hq₂, hmax⟩
    have h1 : q₁ = 1 := by
      by_contra hne
      have hlt := rate_lt_rate_one_left h ⟨hq₁.1, lt_of_le_of_ne hq₁.2 hne⟩ hq₂.1
      have := hmax 1 ⟨zero_le_one, le_rfl⟩ q₂ hq₂
      linarith
    subst h1
    exact ⟨rfl, hq₂, fun t ht => hmax 1 ⟨zero_le_one, le_rfl⟩ t ht⟩
  · rintro ⟨rfl, hq₂, hbest⟩
    exact ⟨⟨zero_le_one, le_rfl⟩, hq₂, fun r₁ hr₁ r₂ hr₂ =>
      (rate_le_rate_one_left h hr₁ hr₂.1).trans (hbest r₂ hr₂)⟩

private theorem best_iff_of_Δ_pos (h : P.Hyps) (hΔ : 0 < Δ P) {q₂ : ℝ}
    (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate 1 t ≤ P.energyIntakeRate 1 q₂) ↔ q₂ = 1 := by
  have hmono : StrictMonoOn (fun t => P.energyIntakeRate 1 t) (Icc 0 1) := by
    have := MathlibExt.strictMonoOn_affineRatio (s := Icc (0 : ℝ) 1)
      (fun x hx => den_right_pos h hx.1) (by rw [det_right]; exact mul_pos h.hp₂ hΔ)
    have e : (fun t => P.energyIntakeRate 1 t) = fun x =>
        (P.p₁ * P.e₁ + P.p₂ * P.e₂ * x) / (P.τs + P.p₁ * P.h₁ + P.p₂ * P.h₂ * x) :=
      funext fun x => rate_eq_right x
    rw [e]
    exact this
  constructor
  · intro hb
    by_contra hne
    have := hmono hq₂ ⟨zero_le_one, le_rfl⟩ (lt_of_le_of_ne hq₂.2 hne)
    have := hb 1 ⟨zero_le_one, le_rfl⟩
    simp only at *
    linarith
  · rintro rfl t ht
    exact hmono.monotoneOn ht ⟨zero_le_one, le_rfl⟩ ht.2

private theorem best_iff_of_Δ_neg (h : P.Hyps) (hΔ : Δ P < 0) {q₂ : ℝ}
    (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) :
    (∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate 1 t ≤ P.energyIntakeRate 1 q₂) ↔ q₂ = 0 := by
  have hanti : StrictAntiOn (fun t => P.energyIntakeRate 1 t) (Icc 0 1) := by
    have := MathlibExt.strictAntiOn_affineRatio (s := Icc (0 : ℝ) 1)
      (fun x hx => den_right_pos h hx.1) (by rw [det_right]; exact mul_neg_of_pos_of_neg h.hp₂ hΔ)
    have e : (fun t => P.energyIntakeRate 1 t) = fun x =>
        (P.p₁ * P.e₁ + P.p₂ * P.e₂ * x) / (P.τs + P.p₁ * P.h₁ + P.p₂ * P.h₂ * x) :=
      funext fun x => rate_eq_right x
    rw [e]
    exact this
  constructor
  · intro hb
    by_contra hne
    have := hanti ⟨le_rfl, zero_le_one⟩ hq₂ (lt_of_le_of_ne hq₂.1 (Ne.symm hne))
    have := hb 0 ⟨le_rfl, zero_le_one⟩
    simp only at *
    linarith
  · rintro rfl t ht
    exact hanti.antitoneOn ⟨le_rfl, zero_le_one⟩ ht ht.1

private theorem best_of_Δ_eq_zero (h : P.Hyps) (hΔ : Δ P = 0) {q₂ : ℝ}
    (hq₂ : q₂ ∈ Icc (0 : ℝ) 1) :
    ∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate 1 t ≤ P.energyIntakeRate 1 q₂ := by
  intro t ht
  rw [rate_eq_right, rate_eq_right, MathlibExt.affineRatio_eq_affineRatio_of_det_eq_zero
    (by rw [det_right, hΔ, mul_zero]) (den_right_pos h ht.1).ne' (den_right_pos h hq₂.1).ne']

/-! ### Main results -/

variable (P)

/-- **Attacking the more profitable prey strictly dominates in diet choice.** Let `P` have positive
search time `τs`, encounter probabilities `p₁, p₂`, energies `e₁, e₂` and handling times `h₁, h₂`,
and let prey `1` be strictly more profitable than prey `2`, `e₂ / h₂ < e₁ / h₁`. Then for every
`q₂ ∈ [0, 1]` and every `q₁ ∈ [0, 1)`, the energy intake rate (`energyIntakeRate`) satisfies
`R(q₁, q₂) < R(1, q₂)`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and
extensive form games", for `p_A + p_B ≤ 1` and `π_A / τ_Ah > π_B / τ_Bh`, which states that the
strategy `q_A = 1` of player `1` strictly dominates all its other strategies. -/
theorem energyIntakeRate_lt_energyIntakeRate_one (hτs : 0 < P.τs) (hp₁ : 0 < P.p₁)
    (hp₂ : 0 < P.p₂) (he₁ : 0 < P.e₁) (he₂ : 0 < P.e₂) (hh₁ : 0 < P.h₁) (hh₂ : 0 < P.h₂)
    (hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁) :
    ∀ q₂ ∈ Icc (0 : ℝ) 1, ∀ q₁ ∈ Ico (0 : ℝ) 1,
      P.energyIntakeRate q₁ q₂ < P.energyIntakeRate 1 q₂ :=
  fun _ hq₂ _ hq₁ =>
    rate_lt_rate_one_left ⟨hτs, hp₁, hp₂, he₁, he₂, hh₁, hh₂, hrank⟩ hq₁ hq₂.1

/-- **The zero-one rule of optimal diet choice.** Let `P` have positive search time `τs`,
encounter probabilities `p₁, p₂`, energies `e₁, e₂` and handling times `h₁, h₂`, and let prey `1`
be strictly more profitable than prey `2`, `e₂ / h₂ < e₁ / h₁`. Then every optimal diet
(`IsOptimalDiet`) `(q₁, q₂)` has `q₁ = 1`, and:

1. if `e₂ / h₂ > p₁ e₁ / (τs + p₁ h₁)`, the only optimal diet is `(1, 1)`;
2. if `e₂ / h₂ < p₁ e₁ / (τs + p₁ h₁)`, the only optimal diet is `(1, 0)`;
3. if `e₂ / h₂ = p₁ e₁ / (τs + p₁ h₁)`, the optimal diets are the pairs `(1, q₂)` with
   `q₂ ∈ [0, 1]`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, sections "Decision trees and
the functional response for two prey types" and "Decision trees and extensive form games",
Eq. (4), for `p_A + p_B ≤ 1` and `π_A / τ_Ah > π_B / τ_Bh`. -/
theorem isOptimalDiet_zero_one (hτs : 0 < P.τs) (hp₁ : 0 < P.p₁) (hp₂ : 0 < P.p₂)
    (he₁ : 0 < P.e₁) (he₂ : 0 < P.e₂) (hh₁ : 0 < P.h₁) (hh₂ : 0 < P.h₂)
    (hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁) :
    (∀ q₁ q₂, P.IsOptimalDiet q₁ q₂ → q₁ = 1) ∧
    (P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) < P.e₂ / P.h₂ →
      ∀ q₁ q₂, P.IsOptimalDiet q₁ q₂ ↔ q₁ = 1 ∧ q₂ = 1) ∧
    (P.e₂ / P.h₂ < P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) →
      ∀ q₁ q₂, P.IsOptimalDiet q₁ q₂ ↔ q₁ = 1 ∧ q₂ = 0) ∧
    (P.e₂ / P.h₂ = P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) →
      ∀ q₁ q₂, P.IsOptimalDiet q₁ q₂ ↔ q₁ = 1 ∧ q₂ ∈ Icc (0 : ℝ) 1) := by
  have h : P.Hyps := ⟨hτs, hp₁, hp₂, he₁, he₂, hh₁, hh₂, hrank⟩
  refine ⟨fun q₁ q₂ hq => ((isOptimalDiet_iff h q₁ q₂).1 hq).1, fun hc q₁ q₂ => ?_,
    fun hc q₁ q₂ => ?_, fun hc q₁ q₂ => ?_⟩
  · rw [isOptimalDiet_iff h]
    have hΔ := (lt_iff_Δ_pos h).1 hc
    constructor
    · rintro ⟨h1, hq₂, hb⟩
      exact ⟨h1, (best_iff_of_Δ_pos h hΔ hq₂).1 hb⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, ⟨zero_le_one, le_rfl⟩, (best_iff_of_Δ_pos h hΔ ⟨zero_le_one, le_rfl⟩).2 rfl⟩
  · rw [isOptimalDiet_iff h]
    have hΔ := (gt_iff_Δ_neg h).1 hc
    constructor
    · rintro ⟨h1, hq₂, hb⟩
      exact ⟨h1, (best_iff_of_Δ_neg h hΔ hq₂).1 hb⟩
    · rintro ⟨h1, rfl⟩
      exact ⟨h1, ⟨le_rfl, zero_le_one⟩, (best_iff_of_Δ_neg h hΔ ⟨le_rfl, zero_le_one⟩).2 rfl⟩
  · rw [isOptimalDiet_iff h]
    have hΔ := (eq_iff_Δ_eq_zero h).1 hc
    exact ⟨fun ⟨h1, hq₂, _⟩ => ⟨h1, hq₂⟩, fun ⟨h1, hq₂⟩ => ⟨h1, hq₂, best_of_Δ_eq_zero h hΔ hq₂⟩⟩

/-- **The critical encounter probability of the zero-one rule.** Let `P` have positive search time
`τs`, encounter probabilities `p₁, p₂`, energies `e₁, e₂` and handling times `h₁, h₂`, and let prey
`1` be strictly more profitable than prey `2`, `e₂ / h₂ < e₁ / h₁`. Then `e₁ h₂ - e₂ h₁ > 0`, the
critical encounter probability `p₁* = e₂ τs / (e₁ h₂ - e₂ h₁)` (`criticalEncounterProb`) is
positive, and `e₂ / h₂` is greater than, less than or equal to `p₁ e₁ / (τs + p₁ h₁)` exactly when
`p₁ < p₁*`, `p₁ > p₁*` or `p₁ = p₁*` respectively. Moreover every optimal diet (`IsOptimalDiet`)
`(q₁, q₂)` has `q₂ = 1` if and only if `p₁ < p₁*`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and the
functional response for two prey types", Eq. (2), for `p_A + p_B ≤ 1` and
`π_A / τ_Ah > π_B / τ_Bh`. -/
theorem criticalEncounterProb_spec (hτs : 0 < P.τs) (hp₁ : 0 < P.p₁) (hp₂ : 0 < P.p₂)
    (he₁ : 0 < P.e₁) (he₂ : 0 < P.e₂) (hh₁ : 0 < P.h₁) (hh₂ : 0 < P.h₂)
    (hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁) :
    0 < P.e₁ * P.h₂ - P.e₂ * P.h₁ ∧ 0 < P.criticalEncounterProb ∧
    (P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) < P.e₂ / P.h₂ ↔ P.p₁ < P.criticalEncounterProb) ∧
    (P.e₂ / P.h₂ < P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) ↔ P.criticalEncounterProb < P.p₁) ∧
    (P.e₂ / P.h₂ = P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁) ↔ P.p₁ = P.criticalEncounterProb) ∧
    ((∀ q₁ q₂, P.IsOptimalDiet q₁ q₂ → q₂ = 1) ↔ P.p₁ < P.criticalEncounterProb) := by
  have h : P.Hyps := ⟨hτs, hp₁, hp₂, he₁, he₂, hh₁, hh₂, hrank⟩
  have hK := h.det_pos
  have hΔ : Δ P = P.e₂ * P.τs - P.p₁ * (P.e₁ * P.h₂ - P.e₂ * P.h₁) := by
    unfold Δ
    ring
  have hlt : P.p₁ < P.criticalEncounterProb ↔ 0 < Δ P := by
    rw [criticalEncounterProb, lt_div_iff₀ hK, hΔ]
    constructor <;> intro <;> linarith
  have hgt : P.criticalEncounterProb < P.p₁ ↔ Δ P < 0 := by
    rw [criticalEncounterProb, div_lt_iff₀ hK, hΔ]
    constructor <;> intro <;> linarith
  have heq : P.p₁ = P.criticalEncounterProb ↔ Δ P = 0 := by
    rw [criticalEncounterProb, eq_div_iff hK.ne', hΔ]
    constructor <;> intro <;> linarith
  have hzo := isOptimalDiet_zero_one P hτs hp₁ hp₂ he₁ he₂ hh₁ hh₂ hrank
  refine ⟨hK, div_pos (mul_pos he₂ hτs) hK, (lt_iff_Δ_pos h).trans hlt.symm,
    (gt_iff_Δ_neg h).trans hgt.symm, (eq_iff_Δ_eq_zero h).trans heq.symm, ?_⟩
  constructor
  · intro hall
    by_contra hnot
    -- `(1, 0)` is then optimal
    have hΔ0 : Δ P ≤ 0 := by
      by_contra hpos
      exact hnot (hlt.2 (lt_of_not_ge hpos))
    have hopt : P.IsOptimalDiet 1 0 := by
      rcases hΔ0.lt_or_eq with hneg | hzero
      · exact (hzo.2.2.1 ((gt_iff_Δ_neg h).2 hneg) 1 0).2 ⟨rfl, rfl⟩
      · exact (hzo.2.2.2 ((eq_iff_Δ_eq_zero h).2 hzero) 1 0).2 ⟨rfl, le_rfl, zero_le_one⟩
    exact zero_ne_one (hall 1 0 hopt)
  · intro hp q₁ q₂ hq
    exact ((hzo.2.1 ((lt_iff_Δ_pos h).2 (hlt.1 hp)) q₁ q₂).1 hq).2

/-- **The optimal diet does not depend on the abundance of the less profitable prey.** Let `P`
have positive search time `τs`, encounter probabilities `p₁, p₂`, energies `e₁, e₂` and handling
times `h₁, h₂`, let prey `1` be strictly more profitable than prey `2`, `e₂ / h₂ < e₁ / h₁`, and
let `p₂' > 0`. Then the optimal diets (`IsOptimalDiet`) of `P` are those of the parameters `P'`
obtained from `P` by replacing `p₂` with `p₂'`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and the
functional response for two prey types", for `p_A + p_B ≤ 1` and `π_A / τ_Ah > π_B / τ_Bh`, which
states that the threshold for including the less profitable prey depends only on the density of prey
`A`. -/
theorem isOptimalDiet_independent_of_p₂ (hτs : 0 < P.τs) (hp₁ : 0 < P.p₁) (hp₂ : 0 < P.p₂)
    (he₁ : 0 < P.e₁) (he₂ : 0 < P.e₂) (hh₁ : 0 < P.h₁) (hh₂ : 0 < P.h₂)
    (hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁) {p₂' : ℝ} (hp₂' : 0 < p₂') (q₁ q₂ : ℝ) :
    P.IsOptimalDiet q₁ q₂ ↔ { P with p₂ := p₂' }.IsOptimalDiet q₁ q₂ := by
  have hzo := isOptimalDiet_zero_one P hτs hp₁ hp₂ he₁ he₂ hh₁ hh₂ hrank
  have hzo' := isOptimalDiet_zero_one { P with p₂ := p₂' } hτs hp₁ hp₂' he₁ he₂ hh₁ hh₂ hrank
  rcases lt_trichotomy (P.p₁ * P.e₁ / (P.τs + P.p₁ * P.h₁)) (P.e₂ / P.h₂) with hc | hc | hc
  · rw [hzo.2.1 hc, hzo'.2.1 hc]
  · rw [hzo.2.2.2 hc.symm, hzo'.2.2.2 hc.symm]
  · rw [hzo.2.2.1 hc, hzo'.2.2.1 hc]

-- The Nash condition of the diet choice game, player by player.
private theorem dietChoiceGame_isNash_iff' (σ : Fin 2 → Icc (0 : ℝ) 1) :
    P.dietChoiceGame.IsNash σ ↔
      (∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate t (σ 1) ≤ P.energyIntakeRate (σ 0) (σ 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, P.energyIntakeRate (σ 0) t ≤ P.energyIntakeRate (σ 0) (σ 1) := by
  have h10 : ∀ t : Icc (0 : ℝ) 1, Function.update σ 0 t 1 = σ 1 := fun t =>
    Function.update_of_ne (by decide) _ _
  have h01 : ∀ t : Icc (0 : ℝ) 1, Function.update σ 1 t 0 = σ 0 := fun t =>
    Function.update_of_ne (by decide) _ _
  simp only [StrategicGame.IsNash, StrategicGame.IsBestResponse, Fin.forall_fin_two,
    dietChoiceGame, Function.update_self, Function.update_eq_self, Subtype.forall, h10, h01]

/-- **Optimal diets are Nash equilibria of the diet choice game.** For any parameters `P` and any
strategy profile `σ` of the diet choice game (`dietChoiceGame`), if `(σ 0, σ 1)` is an optimal diet
(`IsOptimalDiet`), then `σ` is a Nash equilibrium (`StrategicGame.IsNash`).

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and
extensive form games", which states that an optimal foraging behavior corresponds to a Nash
equilibrium since it satisfies (3). -/
theorem dietChoiceGame_isNash_of_isOptimalDiet {σ : Fin 2 → Icc (0 : ℝ) 1}
    (hσ : P.IsOptimalDiet (σ 0) (σ 1)) : P.dietChoiceGame.IsNash σ := by
  rw [dietChoiceGame_isNash_iff']
  exact ⟨fun t ht => hσ.2.2 t ht _ (σ 1).2, fun t ht => hσ.2.2 _ (σ 0).2 t ht⟩

/-- **Nash equilibria of the diet choice game follow the zero-one rule.** Let `P` have positive
search time `τs`, encounter probabilities `p₁, p₂`, energies `e₁, e₂` and handling times `h₁, h₂`,
let prey `1` be strictly more profitable than prey `2`, `e₂ / h₂ < e₁ / h₁`, and let
`p₁* = e₂ τs / (e₁ h₂ - e₂ h₁)` (`criticalEncounterProb`). Then a strategy profile `σ` of the diet
choice game (`dietChoiceGame`) is a Nash equilibrium (`StrategicGame.IsNash`) if and only if
`(σ 0, σ 1)` is an optimal diet (`IsOptimalDiet`). So the Nash equilibria are given by the
zero-one rule:

1. if `p₁ < p₁*`, `σ` is a Nash equilibrium if and only if `σ 0 = 1` and `σ 1 = 1`;
2. if `p₁ > p₁*`, `σ` is a Nash equilibrium if and only if `σ 0 = 1` and `σ 1 = 0`;
3. if `p₁ = p₁*`, `σ` is a Nash equilibrium if and only if `σ 0 = 1`: the Nash equilibria form
   the segment `{1} × [0, 1]`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and
extensive form games", Eqs. (3) and (4) and Figure 2, for `p_A + p_B ≤ 1` and
`π_A / τ_Ah > π_B / τ_Bh`, which describes the segment at `p_A = p_A*` as a Nash equilibrium
component. -/
theorem dietChoiceGame_isNash_iff (hτs : 0 < P.τs) (hp₁ : 0 < P.p₁) (hp₂ : 0 < P.p₂)
    (he₁ : 0 < P.e₁) (he₂ : 0 < P.e₂) (hh₁ : 0 < P.h₁) (hh₂ : 0 < P.h₂)
    (hrank : P.e₂ / P.h₂ < P.e₁ / P.h₁) (σ : Fin 2 → Icc (0 : ℝ) 1) :
    (P.dietChoiceGame.IsNash σ ↔ P.IsOptimalDiet (σ 0) (σ 1)) ∧
    (P.p₁ < P.criticalEncounterProb →
      (P.dietChoiceGame.IsNash σ ↔ (σ 0 : ℝ) = 1 ∧ (σ 1 : ℝ) = 1)) ∧
    (P.criticalEncounterProb < P.p₁ →
      (P.dietChoiceGame.IsNash σ ↔ (σ 0 : ℝ) = 1 ∧ (σ 1 : ℝ) = 0)) ∧
    (P.p₁ = P.criticalEncounterProb → (P.dietChoiceGame.IsNash σ ↔ (σ 0 : ℝ) = 1)) := by
  have h : P.Hyps := ⟨hτs, hp₁, hp₂, he₁, he₂, hh₁, hh₂, hrank⟩
  have hiff : P.dietChoiceGame.IsNash σ ↔ P.IsOptimalDiet (σ 0) (σ 1) := by
    refine ⟨fun hN => ?_, dietChoiceGame_isNash_of_isOptimalDiet P⟩
    rw [dietChoiceGame_isNash_iff'] at hN
    obtain ⟨h1, h2⟩ := hN
    have hq₁ : (σ 0 : ℝ) = 1 := by
      by_contra hne
      have := rate_lt_rate_one_left h ⟨(σ 0).2.1, lt_of_le_of_ne (σ 0).2.2 hne⟩ (σ 1).2.1
      have := h1 1 ⟨zero_le_one, le_rfl⟩
      linarith
    rw [isOptimalDiet_iff h]
    refine ⟨hq₁, (σ 1).2, fun t ht => ?_⟩
    have := h2 t ht
    rwa [hq₁] at this
  have hspec := criticalEncounterProb_spec P hτs hp₁ hp₂ he₁ he₂ hh₁ hh₂ hrank
  have hzo := isOptimalDiet_zero_one P hτs hp₁ hp₂ he₁ he₂ hh₁ hh₂ hrank
  refine ⟨hiff, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · rw [hiff, hzo.2.1 (hspec.2.2.1.2 hc)]
  · rw [hiff, hzo.2.2.1 (hspec.2.2.2.1.2 hc)]
  · rw [hiff, hzo.2.2.2 (hspec.2.2.2.2.1.2 hc)]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', (σ 1).2⟩⟩

/-- **With one prey type the diet functional response is Holling type II.** Let `P` have
`τs = 1 / N` for some `N ≠ 0`, the number of microhabitats, and encounter probabilities
`p₁ = x / N` and `p₂ = y / N` for prey densities `x` and `y`. Then the functional responses
(`dietFunctionalResponse`) at attack probabilities `q₁, q₂` are
`f₁ = x q₁ / (1 + x q₁ h₁ + y q₂ h₂)` and `f₂ = y q₂ / (1 + x q₁ h₁ + y q₂ h₂)`. With one prey
type, `y = 0`, and `q₁ = 1`, the first is the Holling type II response `f₁ = x / (1 + x h₁)`.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Decision trees and
the functional response for two prey types", for `N τ_s = 1`, `p_A = x / N` and `p_B = y / N`,
which states the Holling II response `f(x) = x / (1 + x τ_h)` for `y = 0` and `q_A = 1`. -/
theorem dietFunctionalResponse_eq_density {N x y : ℝ} (hN : N ≠ 0) (hτs : P.τs = 1 / N)
    (hp₁ : P.p₁ = x / N) (hp₂ : P.p₂ = y / N) (q₁ q₂ : ℝ) :
    P.dietFunctionalResponse q₁ q₂ 0 = x * q₁ / (1 + x * q₁ * P.h₁ + y * q₂ * P.h₂) ∧
    P.dietFunctionalResponse q₁ q₂ 1 = y * q₂ / (1 + x * q₁ * P.h₁ + y * q₂ * P.h₂) ∧
    (y = 0 → P.dietFunctionalResponse 1 q₂ 0 = x / (1 + x * P.h₁)) := by
  have key : ∀ a r₁ r₂ : ℝ, a / N / (1 / N + x / N * r₁ * P.h₁ + y / N * r₂ * P.h₂) =
      a / (1 + x * r₁ * P.h₁ + y * r₂ * P.h₂) := by
    intro a r₁ r₂
    have e : 1 / N + x / N * r₁ * P.h₁ + y / N * r₂ * P.h₂ =
        (1 + x * r₁ * P.h₁ + y * r₂ * P.h₂) / N := by
      field_simp
    rw [e, div_div_div_cancel_right₀ hN]
  have hgen : ∀ r₁ r₂ : ℝ,
      P.dietFunctionalResponse r₁ r₂ 0 = x * r₁ / (1 + x * r₁ * P.h₁ + y * r₂ * P.h₂) ∧
      P.dietFunctionalResponse r₁ r₂ 1 = y * r₂ / (1 + x * r₁ * P.h₁ + y * r₂ * P.h₂) := by
    intro r₁ r₂
    constructor
    · simp only [dietFunctionalResponse, Matrix.cons_val_zero, hτs, hp₁, hp₂]
      rw [← key (x * r₁) r₁ r₂]
      ring_nf
    · simp only [dietFunctionalResponse, Matrix.cons_val_one, Matrix.cons_val_zero, hτs, hp₁, hp₂]
      rw [← key (y * r₂) r₁ r₂]
      ring_nf
  refine ⟨(hgen q₁ q₂).1, (hgen q₁ q₂).2, fun hy => ?_⟩
  rw [(hgen 1 q₂).1, hy]
  congr 1 <;> ring

end DietChoiceParams

/-! ### A larger decision tree: prey recognition -/

/-- **Parameters of the prey recognition diet model.** The parameters of the two-prey diet choice
model (`DietChoiceParams`) together with a recognition time $\tau_r$, the extra time a predator
spends to learn the type of an encountered prey. Any values are allowed.

Source: introduced here, for the parameters of the prey recognition decision tree of
R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response
and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Prey recognition effects"
(Figure 6), which are stated there for two prey types encountered as in Figure 1, with nutritional
values $\pi_1, \pi_2$, handling times $\tau_{1h}, \tau_{2h}$ and a recognition time $\tau_r$ equal
for both types. -/
structure PreyRecognitionParams extends DietChoiceParams where
  /-- The recognition time `τ_r`. -/
  τr : ℝ

namespace PreyRecognitionParams

variable (P : PreyRecognitionParams)

/-- **Energy intake rate of the prey recognition diet.** For parameters `P` (search time
$\tau_s$, encounter probabilities $p_1, p_2$, energies $e_1, e_2$, handling times $h_1, h_2$ and
recognition time $\tau_r$), the probability $q_A$ of attacking an encountered prey at once,
without recognizing it, and the probability $q_{A2}$ of attacking a prey recognized as type $2$,
the rate $(p_1 e_1 + p_2 e_2 a) / D$, where $a = q_A + (1 - q_A) q_{A2}$ and
$D = \tau_s + p_1 h_1 + p_2 h_2 a + (p_1 + p_2) \tau_r (1 - q_A)$, with the value $0$ when
$D = 0$: a predator that finds a prey either attacks it at once or spends the time $\tau_r$ to
recognize it, then always attacks a prey of type $1$ and attacks a prey of type $2$ with
probability $q_{A2}$.

Source: introduced here, for the energy intake rate $f(q_A, q_{A2})$ of R. Cressman, V. Křivan,
J. S. Brown and J. Garay, "Game-theoretic methods for functional response and optimal foraging
behavior", PLoS ONE 9 (2014), e88773, Eq. (12), which is stated there for the reduced decision
tree of Figure 6, in which a predator never leaves an encountered prey and always attacks a
recognized prey of type $1$, the more profitable type. -/
noncomputable def recognitionIntakeRate (qA qA2 : ℝ) : ℝ :=
  (P.p₁ * P.e₁ + P.p₂ * P.e₂ * (qA + (1 - qA) * qA2)) /
    (P.τs + P.p₁ * P.h₁ + P.p₂ * P.h₂ * (qA + (1 - qA) * qA2) + (P.p₁ + P.p₂) * P.τr * (1 - qA))

/-- **The prey recognition game.** For parameters `P`, the strategic game with two players in
which player $0$ chooses the probability $q_A \in [0, 1]$ of attacking an encountered prey at
once, player $1$ chooses the probability $q_{A2} \in [0, 1]$ of attacking a prey recognized as
type $2$, and both receive the energy intake rate (`recognitionIntakeRate`).

Source: introduced here, for the two-player game of the reduced prey recognition tree of
R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional response
and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Prey recognition effects",
which is stated there with player $1$ at the information set of the encountered prey and player
$2$ at the node of a recognized prey of type $2$, with the common payoff (12). -/
noncomputable def recognitionGame : StrategicGame (Fin 2) (fun _ => Icc (0 : ℝ) 1) where
  payoff _ σ := P.recognitionIntakeRate (σ 0) (σ 1)
  strategy_nonempty _ := ⟨⟨0, le_rfl, zero_le_one⟩⟩

-- The Nash condition of the prey recognition game, player by player.
private theorem recognitionGame_isNash_iff' (σ : Fin 2 → Icc (0 : ℝ) 1) :
    P.recognitionGame.IsNash σ ↔
      (∀ t ∈ Icc (0 : ℝ) 1,
        P.recognitionIntakeRate t (σ 1) ≤ P.recognitionIntakeRate (σ 0) (σ 1)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        P.recognitionIntakeRate (σ 0) t ≤ P.recognitionIntakeRate (σ 0) (σ 1) := by
  have h10 : ∀ t : Icc (0 : ℝ) 1, Function.update σ 0 t 1 = σ 1 := fun t =>
    Function.update_of_ne (by decide) _ _
  have h01 : ∀ t : Icc (0 : ℝ) 1, Function.update σ 1 t 0 = σ 0 := fun t =>
    Function.update_of_ne (by decide) _ _
  simp only [StrategicGame.IsNash, StrategicGame.IsBestResponse, Fin.forall_fin_two,
    recognitionGame, Function.update_self, Function.update_eq_self, Subtype.forall, h10, h01]

end PreyRecognitionParams

/-- **A suboptimal Nash equilibrium in the prey recognition game.** There are parameters `P` of the
prey recognition diet model (`PreyRecognitionParams`), with positive search time `τs`, encounter
probabilities `p₁, p₂` with `p₁ + p₂ ≤ 1`, energies `e₁, e₂`, handling times `h₁, h₂` and
recognition time `τr`, and with prey `1` strictly more profitable than prey `2`,
`e₂ / h₂ < e₁ / h₁`, such that the prey recognition game (`recognitionGame`) has a Nash equilibrium
(`StrategicGame.IsNash`) `σ` and a profile `σ'` with a larger common payoff.

Source: R. Cressman, V. Křivan, J. S. Brown and J. Garay, "Game-theoretic methods for functional
response and optimal foraging behavior", PLoS ONE 9 (2014), e88773, section "Prey recognition
effects" and Figure 7(a), which states for `τ_s = 1`, `τ_1h = 1`, `τ_2h = 2`, `π₁ = 2`, `π₂ = 1`,
`p₁ = p₂ = 1/2` and `0 < τ_r < 1/6` that the Nash equilibria `(1, q_A2)` with `q_A2* ≤ q_A2 ≤ 1`
form a suboptimal Nash equilibrium component; section "Decision trees and extensive form games"
states that decision trees with more than two levels may have Nash equilibria that do not correspond
to optimal foraging. -/
theorem exists_suboptimal_isNash_recognitionGame :
    ∃ P : PreyRecognitionParams, 0 < P.τs ∧ 0 < P.p₁ ∧ 0 < P.p₂ ∧ P.p₁ + P.p₂ ≤ 1 ∧
      0 < P.e₁ ∧ 0 < P.e₂ ∧ 0 < P.h₁ ∧ 0 < P.h₂ ∧ 0 < P.τr ∧ P.e₂ / P.h₂ < P.e₁ / P.h₁ ∧
      ∃ σ σ' : Fin 2 → Icc (0 : ℝ) 1, P.recognitionGame.IsNash σ ∧
        P.recognitionGame.payoff 0 σ < P.recognitionGame.payoff 0 σ' := by
  let P : PreyRecognitionParams :=
    { τs := 1, p₁ := 1 / 2, p₂ := 1 / 2, e₁ := 2, e₂ := 1, h₁ := 1, h₂ := 2, τr := 1 / 10 }
  refine ⟨P, by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P],
    by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P], by norm_num [P],
    fun _ => ⟨1, zero_le_one, le_rfl⟩, fun _ => ⟨0, le_rfl, zero_le_one⟩, ?_, ?_⟩
  · rw [PreyRecognitionParams.recognitionGame_isNash_iff']
    refine ⟨fun t ht => ?_, fun t _ => ?_⟩
    · simp only [PreyRecognitionParams.recognitionIntakeRate, P]
      have e : t + (1 - t) * 1 = 1 := by ring
      rw [e]
      rw [div_le_div_iff₀ (by nlinarith [ht.1, ht.2]) (by norm_num)]
      nlinarith [ht.1, ht.2]
    · simp only [PreyRecognitionParams.recognitionIntakeRate, P]
      norm_num
  · simp only [PreyRecognitionParams.recognitionGame, PreyRecognitionParams.recognitionIntakeRate,
      P]
    norm_num

end Domains.Biology.Ecology.OptimalDietChoice
