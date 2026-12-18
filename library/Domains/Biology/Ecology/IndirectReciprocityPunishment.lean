/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryGame
public import Mathlib.Data.Set.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evolutionary stability of cooperative action rules under indirect reciprocity

Ohtsuki, Iwasa and Nowak (2009) study indirect reciprocity with costly punishment. In a large
population, a donor meets a random recipient and cooperates (`C`: cost `c` to the donor,
benefit `b` to the recipient), defects (`D`: nothing) or punishes (`P`: cost `α` to the donor,
cost `β` to the recipient). Reputations are good (`G`) or bad (`B`). An action rule
`s : Reputation → Action` gives the donor's move against a recipient of each reputation, and a
social norm `n : Action → Reputation → Reputation` gives the donor's new reputation from the
donor's action and the recipient's reputation. Each new reputation is recorded wrongly, and
adopted by everyone, with probability `μ`, and `q = 1 - 2μ` is the social resolution.

In a population that follows `s`, the fraction `g` of good individuals moves as
`dg/dt ∝ goodChance μ n s g - g` (Supplementary Information, eq. (3)), where
`goodChance μ n s g` is the probability that a donor following `s` earns a good reputation when
its recipient is good with probability `g`; `equilibriumGood μ n s` is its rest point. A rare
mutant following `t` meets recipients drawn from that equilibrium, and its own reputation,
reassigned at each of its donations, is good with probability `goodChance μ n t g`.
`invasionPayoff b c α β μ n t s` is its long-run payoff per interaction, acting as donor and as
recipient with probability `1/2` each: the limit `ω → 1` of the source's return probability, in
which the source states its results. An action rule is evolutionarily stable when it is so in
the symmetric game with these payoffs (`MathlibExt.GameTheory.EvolutionaryGame`), and a social
norm stabilizes it when, in addition, at least a fraction `1 - μ` of the interactions of the
monomorphic population are cooperative (the source's cooperativity criterion asks for more than
that fraction, which its own solutions attain with equality).

## Main definitions

* `equilibriumGood μ n s`: the equilibrium fraction of good individuals.
* `invasionPayoff b c α β μ n t s`: the payoff of a rare mutant `t` among residents `s`.
* `Stabilizes b c α β μ n s`: the norm `n` stabilizes cooperation under the action rule `s`.

## Main results

* `evolutionarilyStable_cooperative_action_rules`: of the action rules that cooperate with good
  recipients, only `CD` and `CP` can be evolutionarily stable; the norms that stabilize each of
  them, and the thresholds `q > c/b` and `q > max {c, α}/(b + β)`; `DD` is always
  evolutionarily stable; and the window where punishment stabilizes cooperation and `CD`
  cannot.

## References

* H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Indirect reciprocity provides only a narrow margin of
  efficiency for costly punishment", Nature 457 (2009), 79–82, main text and Supplementary
  Information, Sections 1–3; <https://doi.org/10.1038/nature07601>.
-/

@[expose] public section

namespace Domains.Biology.Ecology.IndirectReciprocityPunishment

open MathlibExt.GameTheory

-- The donor's three actions: cooperation, defection and punishment.
inductive Action
  | C
  | D
  | P
  deriving DecidableEq

-- The two reputations: good and bad.
inductive Reputation
  | G
  | B
  deriving DecidableEq

-- An action rule: the donor's move against a recipient of each reputation.
abbrev ActionRule := Reputation → Action

-- A social norm: the donor's new reputation from the donor's action and the recipient's
-- reputation.
abbrev SocialNorm := Action → Reputation → Reputation

-- The action rule `xy` that plays `x` against good recipients and `y` against bad ones.
def actionRule (x y : Action) : ActionRule
  | .G => x
  | .B => y

-- The cost of an action to the donor.
def cost (c α : ℝ) : Action → ℝ
  | .C => c
  | .D => 0
  | .P => α

-- The benefit of an action to the recipient (negative for punishment).
def benefit (b β : ℝ) : Action → ℝ
  | .C => b
  | .D => 0
  | .P => -β

-- The probability that a reputation the norm assigns is recorded as good: `1 - μ` for an
-- assigned good reputation and `μ` for an assigned bad one.
def goodRecord (μ : ℝ) : Reputation → ℝ
  | .G => 1 - μ
  | .B => μ

-- The probability that a donor following `t` earns a good reputation when its recipient is good
-- with probability `g`.
def goodChance (μ : ℝ) (n : SocialNorm) (t : ActionRule) (g : ℝ) : ℝ :=
  g * goodRecord μ (n (t .G) .G) + (1 - g) * goodRecord μ (n (t .B) .B)

/-- **Equilibrium fraction of good individuals under indirect reciprocity.** For the reputation
error rate `μ`, the social norm `n` and the action rule `s`, write `a = goodRecord μ (n (s B) B)`
and `k = goodRecord μ (n (s G) G) - a`, where `goodRecord μ` is `1 - μ` at the reputation `G` and
`μ` at `B`. Then `equilibriumGood μ n s = a / (1 - k)`, with `x / 0 = 0`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, Supplementary
Information, eqs. (3) and (4): the rest point of the reputation dynamics of a population whose
members all follow `s`, given there case by case. -/
noncomputable def equilibriumGood (μ : ℝ) (n : SocialNorm) (s : ActionRule) : ℝ :=
  goodRecord μ (n (s .B) .B) /
    (1 - (goodRecord μ (n (s .G) .G) - goodRecord μ (n (s .B) .B)))

/-- **Payoff of a rare mutant action rule under indirect reciprocity.** For the benefit `b` and
cost `c` of cooperation, the cost `α` of punishing and `β` of being punished, the reputation error
rate `μ`, the social norm `n`, the mutant action rule `t` and the resident action rule `s`, let
`g = equilibriumGood μ n s` and
`h = g · goodRecord μ (n (t G) G) + (1 - g) · goodRecord μ (n (t B) B)`, where `goodRecord μ` is
`1 - μ` at the reputation `G` and `μ` at `B`. Then `invasionPayoff b c α β μ n t s` is
`(-(g · κ (t G) + (1 - g) · κ (t B)) + h · ε (s G) + (1 - h) · ε (s B)) / 2`, where the donor's
cost `κ` is `c`, `0` and `α` for `C`, `D` and `P`, and the recipient's benefit `ε` is `b`, `0`
and `-β`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, Supplementary
Information, Sections 1 and 2.2: a player acts as donor or as recipient with probability `1/2`
each, meets recipients drawn from residents at their equilibrium fraction of good individuals,
and is reassessed by the norm after each of its donations; the source states its results in the
limit `ω → 1` of the return probability `ω`. -/
noncomputable def invasionPayoff (b c α β μ : ℝ) (n : SocialNorm) (t s : ActionRule) : ℝ :=
  (-(equilibriumGood μ n s * cost c α (t .G) + (1 - equilibriumGood μ n s) * cost c α (t .B)) +
    (goodChance μ n t (equilibriumGood μ n s) * benefit b β (s .G) +
      (1 - goodChance μ n t (equilibriumGood μ n s)) * benefit b β (s .B))) / 2

-- The fraction of cooperative interactions in a population whose members all follow `s`, at
-- the equilibrium fraction of good individuals.
noncomputable def cooperationRate (μ : ℝ) (n : SocialNorm) (s : ActionRule) : ℝ :=
  equilibriumGood μ n s * (if s .G = .C then 1 else 0) +
    (1 - equilibriumGood μ n s) * (if s .B = .C then 1 else 0)

/-- **Social norm stabilizing an action rule under indirect reciprocity.** For the parameters `b`,
`c`, `α`, `β` and `μ` of `invasionPayoff`, the social norm `n` stabilizes the action rule `s` when
`1 - μ ≤ g · χ (s G) + (1 - g) · χ (s B)`, where `g = equilibriumGood μ n s` and `χ x` is `1` for
`x = C` and `0` otherwise, and `s` is evolutionarily stable
(`EvolutionaryGame.IsEvolutionarilyStable`) in the symmetric game whose payoff of `t` against `s`
is `invasionPayoff b c α β μ n t s`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, Supplementary
Information, Section 2, criteria CO and ES; CO there asks for more than a fraction `1 - μ` of
cooperative interactions, which the source's own solutions attain with equality. -/
def Stabilizes (b c α β μ : ℝ) (n : SocialNorm) (s : ActionRule) : Prop :=
  1 - μ ≤ cooperationRate μ n s ∧
    EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) s

section Equilibrium

variable {μ : ℝ} {n : SocialNorm} {s : ActionRule}

/- For `0 < μ ≤ 1/2`, `equilibriumGood μ n s` is the unique rest point of the reputation
dynamics `dg/dt ∝ goodChance μ n s g - g`. -/

theorem goodChance_equilibriumGood (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) :
    goodChance μ n s (equilibriumGood μ n s) = equilibriumGood μ n s := by
  have hne : 1 - (goodRecord μ (n (s .G) .G) - goodRecord μ (n (s .B) .B)) ≠ 0 := by
    cases n (s .G) .G <;> cases n (s .B) .B <;> simp only [goodRecord] <;> intro h <;> linarith
  unfold goodChance equilibriumGood
  field_simp
  ring

theorem eq_equilibriumGood_of_goodChance_eq (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) {g : ℝ}
    (hg : goodChance μ n s g = g) : g = equilibriumGood μ n s := by
  have hne : 1 - (goodRecord μ (n (s .G) .G) - goodRecord μ (n (s .B) .B)) ≠ 0 := by
    cases n (s .G) .G <;> cases n (s .B) .B <;> simp only [goodRecord] <;> intro h <;> linarith
  unfold equilibriumGood
  rw [eq_div_iff hne]
  unfold goodChance at hg
  linarith

end Equilibrium

@[simp] theorem actionRule_G (x y : Action) : actionRule x y .G = x := rfl

@[simp] theorem actionRule_B (x y : Action) : actionRule x y .B = y := rfl

section Stability

variable {b c α β μ : ℝ} {n : SocialNorm}

-- `1` at a good reputation and `0` at a bad one.
private def goodIndicator : Reputation → ℝ
  | .G => 1
  | .B => 0

@[simp] private theorem goodIndicator_G : goodIndicator .G = 1 := rfl

@[simp] private theorem goodIndicator_B : goodIndicator .B = 0 := rfl

private theorem goodIndicator_mem (r : Reputation) : 0 ≤ goodIndicator r ∧ goodIndicator r ≤ 1 := by
  cases r <;> norm_num [goodIndicator]

private theorem goodRecord_eq (μ : ℝ) (r : Reputation) :
    goodRecord μ r = μ + (1 - 2 * μ) * goodIndicator r := by
  cases r <;> simp only [goodRecord, goodIndicator] <;> ring

-- The score of the action `X` against a recipient of reputation `J` among residents following
-- `s`: minus its cost, plus the social resolution times the residents' benefit gap between good
-- and bad recipients when the norm then assigns the donor a good reputation.
private def score (b c α β μ : ℝ) (n : SocialNorm) (s : ActionRule) (J : Reputation)
    (X : Action) : ℝ :=
  -cost c α X + (1 - 2 * μ) * (benefit b β (s .G) - benefit b β (s .B)) * goodIndicator (n X J)

-- A mutant's payoff advantage is half the average, over the recipient's reputation, of its score
-- advantage.
private theorem invasionPayoff_sub (t s : ActionRule) :
    invasionPayoff b c α β μ n t s - invasionPayoff b c α β μ n s s =
      (equilibriumGood μ n s * (score b c α β μ n s .G (t .G) - score b c α β μ n s .G (s .G)) +
        (1 - equilibriumGood μ n s) *
          (score b c α β μ n s .B (t .B) - score b c α β μ n s .B (s .B))) / 2 := by
  simp only [invasionPayoff, goodChance, goodRecord_eq, score]
  ring

-- For `0 < μ ≤ 1/2`, the equilibrium fraction of good individuals is `1 - μ` when the norm
-- rewards following `s` against both reputations, and `1/2` or `μ` otherwise.
private theorem equilibriumGood_cases (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) (s : ActionRule) :
    (n (s .G) .G = .G ∧ n (s .B) .B = .G ∧ equilibriumGood μ n s = 1 - μ) ∨
      ((n (s .G) .G = .B ∨ n (s .B) .B = .B) ∧
        (equilibriumGood μ n s = 1 / 2 ∨ equilibriumGood μ n s = μ)) := by
  unfold equilibriumGood
  cases hG : n (s .G) .G <;> cases hB : n (s .B) .B
  · left
    refine ⟨rfl, rfl, ?_⟩
    simp only [goodRecord, sub_self, sub_zero, div_one]
  · right
    refine ⟨Or.inr rfl, Or.inl ?_⟩
    simp only [goodRecord]
    rw [div_eq_iff (by intro h; linarith)]
    ring
  · right
    refine ⟨Or.inl rfl, Or.inl ?_⟩
    simp only [goodRecord]
    rw [div_eq_iff (by intro h; linarith)]
    ring
  · right
    refine ⟨Or.inl rfl, Or.inr ?_⟩
    simp only [goodRecord, sub_self, sub_zero, div_one]

-- For `0 < μ ≤ 1/2`, the equilibrium fraction of good individuals lies strictly between `0` and
-- `1`.
private theorem equilibriumGood_pos_lt_one (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) (s : ActionRule) :
    0 < equilibriumGood μ n s ∧ equilibriumGood μ n s < 1 := by
  rcases equilibriumGood_cases (n := n) h0 h1 s with ⟨-, -, h⟩ | ⟨-, h | h⟩ <;> rw [h] <;>
    constructor <;> linarith

-- For `0 < μ ≤ 1/2`, an action rule whose prescribed action is the unique best score against each
-- reputation is evolutionarily stable.
private theorem isEvolutionarilyStable_of_score (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) {s : ActionRule}
    (hs : ∀ J X, X ≠ s J → score b c α β μ n s J X < score b c α β μ n s J (s J)) :
    EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) s := by
  obtain ⟨hg0, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 s
  intro t ht
  left
  have hd := invasionPayoff_sub (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n) t s
  have hle : ∀ J, score b c α β μ n s J (t J) ≤ score b c α β μ n s J (s J) := by
    intro J
    by_cases h : t J = s J
    · rw [h]
    · exact (hs J _ h).le
  have hex : t .G ≠ s .G ∨ t .B ≠ s .B := by
    by_contra hc
    push Not at hc
    exact ht (funext fun J => by cases J; exacts [hc.1, hc.2])
  rcases hex with h | h
  · have e1 := mul_neg_of_pos_of_neg hg0 (sub_neg.2 (hs .G _ h))
    have e2 : (1 - equilibriumGood μ n s) *
        (score b c α β μ n s .B (t .B) - score b c α β μ n s .B (s .B)) ≤ 0 := by
      nlinarith [sub_nonneg.2 hg1.le, sub_nonpos.2 (hle .B)]
    linarith
  · have e1 := mul_neg_of_pos_of_neg (sub_pos.2 hg1) (sub_neg.2 (hs .B _ h))
    have e2 : equilibriumGood μ n s *
        (score b c α β μ n s .G (t .G) - score b c α β μ n s .G (s .G)) ≤ 0 := by
      nlinarith [hg0.le, sub_nonpos.2 (hle .G)]
    linarith

-- A strategy that another strategy beats against it is not evolutionarily stable.
private theorem not_isEvolutionarilyStable_of_lt {X : Type*} {E : X → X → ℝ} {s t : X}
    (h : E s s < E t s) : ¬ EvolutionaryGame.IsEvolutionarilyStable E s := by
  intro hs
  have ht : t ≠ s := by
    rintro rfl
    exact lt_irrefl _ h
  rcases hs t ht with h' | ⟨h', -⟩ <;> linarith

-- A strategy `s` is not evolutionarily stable when some `t ≠ s` earns at least as much as `s`
-- against `s`, and `s` earns at most as much as `t` against `t`.
private theorem not_isEvolutionarilyStable_of_le {X : Type*} {E : X → X → ℝ} {s t : X}
    (ht : t ≠ s) (h₁ : E s s ≤ E t s) (h₂ : E s t ≤ E t t) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable E s := by
  intro hs
  rcases hs t ht with h' | ⟨-, h'⟩ <;> linarith

private theorem actionRule_ne {x y x' y' : Action} (h : x ≠ x' ∨ y ≠ y') :
    actionRule x y ≠ actionRule x' y' := by
  intro he
  rcases h with h | h
  · exact h (congrFun he .G)
  · exact h (congrFun he .B)

-- The payoff advantage of the mutant `t` among residents `s`, with the scores written out (no
-- hypotheses).
private theorem invasionPayoff_sub' (t s : ActionRule) :
    invasionPayoff b c α β μ n t s - invasionPayoff b c α β μ n s s =
      (equilibriumGood μ n s * (cost c α (s .G) - cost c α (t .G) +
          (1 - 2 * μ) * (benefit b β (s .G) - benefit b β (s .B)) *
            (goodIndicator (n (t .G) .G) - goodIndicator (n (s .G) .G))) +
        (1 - equilibriumGood μ n s) * (cost c α (s .B) - cost c α (t .B) +
          (1 - 2 * μ) * (benefit b β (s .G) - benefit b β (s .B)) *
            (goodIndicator (n (t .B) .B) - goodIndicator (n (s .B) .B)))) / 2 := by
  rw [invasionPayoff_sub]
  simp only [score]
  ring

-- For `c > 0` and `0 < μ ≤ 1/2`, unconditional cooperation is not evolutionarily stable:
-- unconditional defectors earn more.
private theorem not_isEvolutionarilyStable_CC (hc : 0 < c) (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .C) := by
  apply not_isEvolutionarilyStable_of_lt (t := actionRule .D .D)
  have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
    (actionRule .D .D) (actionRule .C .C)
  obtain ⟨hg0, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .C)
  simp only [actionRule_G, actionRule_B, cost, sub_self, mul_zero, zero_mul, add_zero,
    sub_zero] at hd
  nlinarith

-- For `c > 0`, `α > 0` and `0 < μ ≤ 1/2`, unconditional defection is evolutionarily stable under
-- every norm.
private theorem isEvolutionarilyStable_DD (hc : 0 < c) (hα : 0 < α) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2) :
    EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .D .D) := by
  apply isEvolutionarilyStable_of_score h0 h1
  intro J X hX
  cases J <;> cases X <;> simp_all [score, cost]

-- Residents that do not discriminate: a mutant gains exactly the cost it saves.
private theorem invasionPayoff_sub_of_uniform (t : ActionRule) (x : Action) :
    invasionPayoff b c α β μ n t (actionRule x x) -
        invasionPayoff b c α β μ n (actionRule x x) (actionRule x x) =
      (equilibriumGood μ n (actionRule x x) * (cost c α x - cost c α (t .G)) +
        (1 - equilibriumGood μ n (actionRule x x)) * (cost c α x - cost c α (t .B))) / 2 := by
  rw [invasionPayoff_sub']
  simp only [actionRule_G, actionRule_B, sub_self, mul_zero, zero_mul, add_zero]

-- For `b > 0`, `c > 0` and `0 < μ ≤ 1/2`, if `CD` is evolutionarily stable then `c < q b`:
-- otherwise unconditional defectors, who save `c` and lose at most `q b`, do at least as well.
private theorem lt_of_isEvolutionarilyStable_CD (hb : 0 < b) (hc : 0 < c) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2)
    (h : EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n)
      (actionRule .C .D)) :
    c < (1 - 2 * μ) * b := by
  by_contra hle
  push Not at hle
  obtain ⟨hg0, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .D)
  obtain ⟨hg0', hg1'⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .D .D)
  refine not_isEvolutionarilyStable_of_le (t := actionRule .D .D)
    (actionRule_ne (Or.inl (by decide))) ?_ ?_ h
  · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
      (actionRule .D .D) (actionRule .C .D)
    simp only [actionRule_G, actionRule_B, cost, benefit, sub_self, mul_zero, add_zero,
      sub_zero] at hd
    obtain ⟨hD0, hD1⟩ := goodIndicator_mem (n .D .G)
    obtain ⟨hC0, hC1⟩ := goodIndicator_mem (n .C .G)
    have hq : 0 ≤ 1 - 2 * μ := by linarith
    have key : 0 ≤ c + (1 - 2 * μ) * b * (goodIndicator (n .D .G) - goodIndicator (n .C .G)) := by
      nlinarith [mul_nonneg (mul_nonneg hq hb.le) hD0, mul_nonneg (mul_nonneg hq hb.le)
        (sub_nonneg.2 hC1)]
    nlinarith [mul_nonneg hg0.le key]
  · have hd := invasionPayoff_sub_of_uniform (b := b) (c := c) (α := α) (β := β) (μ := μ)
      (n := n) (actionRule .C .D) .D
    simp only [actionRule_G, actionRule_B, cost] at hd
    nlinarith [mul_nonneg hg0'.le hc.le]

-- For `c > 0`, `α > 0` and `0 < μ ≤ 1/2`, under a norm that gives a good reputation for
-- cooperating with good recipients and for defecting against bad ones, and a bad one for
-- defecting against good ones and, when `α ≤ c`, for punishing them, `CD` is evolutionarily
-- stable when `c < q b`.
private theorem isEvolutionarilyStable_CD (hc : 0 < c) (hα : 0 < α) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2) (hCG : n .C .G = .G) (hDG : n .D .G = .B) (hDB : n .D .B = .G)
    (hPG : α ≤ c → n .P .G = .B) (hq : c < (1 - 2 * μ) * b) :
    EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .D) := by
  apply isEvolutionarilyStable_of_score h0 h1
  have hqb : 0 < (1 - 2 * μ) * b := hc.trans hq
  obtain ⟨-, hC1⟩ := goodIndicator_mem (n .C .B)
  obtain ⟨-, hP1⟩ := goodIndicator_mem (n .P .B)
  obtain ⟨-, hPG1⟩ := goodIndicator_mem (n .P .G)
  have e1 := mul_le_mul_of_nonneg_left hC1 hqb.le
  have e2 := mul_le_mul_of_nonneg_left hP1 hqb.le
  have e3 := mul_le_mul_of_nonneg_left hPG1 hqb.le
  intro J X hX
  cases J <;> cases X <;> simp only [score, actionRule_G, actionRule_B, cost, benefit, hCG, hDG,
    hDB, goodIndicator_G, goodIndicator_B, sub_zero, ne_eq, not_true_eq_false] at hX ⊢
  · nlinarith
  · by_cases hac : α ≤ c
    · simp only [hPG hac, goodIndicator_B]
      nlinarith
    · nlinarith
  · nlinarith
  · nlinarith

-- For `b > 0`, `β > 0` and `0 < μ ≤ 1/2`, if `CP` is evolutionarily stable then `c < q (b + β)`,
-- else defecting against good recipients does as well, and `α < q (b + β)`, else defecting
-- against bad recipients does as well.
private theorem lt_of_isEvolutionarilyStable_CP (hb : 0 < b) (hβ : 0 < β) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2)
    (h : EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n)
      (actionRule .C .P)) :
    c < (1 - 2 * μ) * (b + β) ∧ α < (1 - 2 * μ) * (b + β) := by
  have hq : 0 ≤ 1 - 2 * μ := by linarith
  obtain ⟨hg0, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .P)
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨hg0', hg1'⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .D .P)
    refine not_isEvolutionarilyStable_of_le (t := actionRule .D .P)
      (actionRule_ne (Or.inl (by decide))) ?_ ?_ h
    · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
        (actionRule .D .P) (actionRule .C .P)
      simp only [actionRule_G, actionRule_B, cost, benefit, sub_self, mul_zero, add_zero,
        sub_zero] at hd
      obtain ⟨hD0, -⟩ := goodIndicator_mem (n .D .G)
      obtain ⟨-, hC1⟩ := goodIndicator_mem (n .C .G)
      have hK : 0 ≤ (1 - 2 * μ) * (b - -β) := by nlinarith
      have key : 0 ≤ c + (1 - 2 * μ) * (b - -β) *
          (goodIndicator (n .D .G) - goodIndicator (n .C .G)) := by
        nlinarith [mul_nonneg hK hD0, mul_nonneg hK (sub_nonneg.2 hC1)]
      nlinarith [mul_nonneg hg0.le key]
    · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
        (actionRule .C .P) (actionRule .D .P)
      simp only [actionRule_G, actionRule_B, cost, benefit, sub_self, mul_zero, add_zero,
        zero_sub, neg_neg] at hd
      obtain ⟨-, hC1⟩ := goodIndicator_mem (n .C .G)
      obtain ⟨hD0, -⟩ := goodIndicator_mem (n .D .G)
      have hqβ : 0 ≤ (1 - 2 * μ) * β := mul_nonneg hq hβ.le
      have key :
          -c + (1 - 2 * μ) * β * (goodIndicator (n .C .G) - goodIndicator (n .D .G)) ≤ 0 := by
        nlinarith [mul_nonneg hqβ hD0, mul_nonneg hqβ (sub_nonneg.2 hC1), mul_nonneg hq hb.le]
      nlinarith [mul_nonneg hg0'.le (neg_nonneg.2 key)]
  · by_contra hle
    push Not at hle
    obtain ⟨hg0', hg1'⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .D)
    refine not_isEvolutionarilyStable_of_le (t := actionRule .C .D)
      (actionRule_ne (Or.inr (by decide))) ?_ ?_ h
    · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
        (actionRule .C .D) (actionRule .C .P)
      simp only [actionRule_G, actionRule_B, cost, benefit, sub_self, mul_zero, zero_add,
        sub_zero] at hd
      obtain ⟨hD0, -⟩ := goodIndicator_mem (n .D .B)
      obtain ⟨-, hP1⟩ := goodIndicator_mem (n .P .B)
      have hK : 0 ≤ (1 - 2 * μ) * (b - -β) := by nlinarith
      have key : 0 ≤ α + (1 - 2 * μ) * (b - -β) *
          (goodIndicator (n .D .B) - goodIndicator (n .P .B)) := by
        nlinarith [mul_nonneg hK hD0, mul_nonneg hK (sub_nonneg.2 hP1)]
      nlinarith [mul_nonneg (sub_nonneg.2 hg1.le) key]
    · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
        (actionRule .C .P) (actionRule .C .D)
      simp only [actionRule_G, actionRule_B, cost, benefit, sub_self, mul_zero, zero_add,
        sub_zero, zero_sub] at hd
      obtain ⟨-, hP1⟩ := goodIndicator_mem (n .P .B)
      obtain ⟨hD0, -⟩ := goodIndicator_mem (n .D .B)
      have hqb : 0 ≤ (1 - 2 * μ) * b := mul_nonneg hq hb.le
      have key :
          -α + (1 - 2 * μ) * b * (goodIndicator (n .P .B) - goodIndicator (n .D .B)) ≤ 0 := by
        nlinarith [mul_nonneg hqb hD0, mul_nonneg hqb (sub_nonneg.2 hP1), mul_nonneg hq hβ.le]
      nlinarith [mul_nonneg (sub_nonneg.2 hg1'.le) (neg_nonneg.2 key)]

-- For `c > 0`, `α > 0` and `0 < μ ≤ 1/2`, under a norm that gives a good reputation for
-- cooperating with good recipients and for punishing bad ones, and a bad one for defecting, for
-- punishing good recipients when `α ≤ c` and for cooperating with bad ones when `c ≤ α`, `CP` is
-- evolutionarily stable when `c < q (b + β)` and `α < q (b + β)`.
private theorem isEvolutionarilyStable_CP (hc : 0 < c) (hα : 0 < α) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2) (hCG : n .C .G = .G) (hDG : n .D .G = .B) (hDB : n .D .B = .B)
    (hPB : n .P .B = .G) (hPG : α ≤ c → n .P .G = .B) (hCB : c ≤ α → n .C .B = .B)
    (hqc : c < (1 - 2 * μ) * (b + β)) (hqα : α < (1 - 2 * μ) * (b + β)) :
    EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .P) := by
  apply isEvolutionarilyStable_of_score h0 h1
  rw [← sub_neg_eq_add] at hqc hqα
  have hK : 0 < (1 - 2 * μ) * (b - -β) := hc.trans hqc
  obtain ⟨-, hC1⟩ := goodIndicator_mem (n .C .B)
  obtain ⟨-, hPG1⟩ := goodIndicator_mem (n .P .G)
  have e1 := mul_le_mul_of_nonneg_left hC1 hK.le
  have e3 := mul_le_mul_of_nonneg_left hPG1 hK.le
  intro J X hX
  cases J <;> cases X <;> simp only [score, actionRule_G, actionRule_B, cost, benefit, hCG, hDG,
    hDB, hPB, goodIndicator_G, goodIndicator_B, ne_eq, not_true_eq_false] at hX ⊢
  · nlinarith
  · by_cases hac : α ≤ c
    · simp only [hPG hac, goodIndicator_B]
      nlinarith
    · nlinarith
  · by_cases hca : c ≤ α
    · simp only [hCB hca, goodIndicator_B]
      nlinarith
    · nlinarith
  · nlinarith

private theorem eq_G_of_ne_B {r : Reputation} (h : r ≠ .B) : r = .G := by
  cases r
  · rfl
  · exact absurd rfl h

-- For `c > 0` and `0 < μ ≤ 1/2`, `CD` is not evolutionarily stable when the norm gives a good
-- reputation both for cooperating with and for defecting against good recipients.
private theorem not_isEvolutionarilyStable_CD_of_DG (hc : 0 < c) (h0 : 0 < μ) (h1 : μ ≤ 1 / 2)
    (hCG : n .C .G = .G) (hDG : n .D .G = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .D) := by
  apply not_isEvolutionarilyStable_of_lt (t := actionRule .D .D)
  have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
    (actionRule .D .D) (actionRule .C .D)
  obtain ⟨hg0, -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .D)
  simp only [actionRule_G, actionRule_B, cost, hCG, hDG, sub_self, mul_zero, add_zero,
    sub_zero] at hd
  nlinarith [mul_pos hg0 hc]

-- For `0 < μ ≤ 1/2` and `α ≤ c`, `CD` is not evolutionarily stable when the norm gives a good
-- reputation both for cooperating with and for punishing good recipients.
private theorem not_isEvolutionarilyStable_CD_of_PG (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) (hac : α ≤ c)
    (hCG : n .C .G = .G) (hPG : n .P .G = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .D) := by
  obtain ⟨hg0, -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .D)
  obtain ⟨hg0', -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .P .D)
  refine not_isEvolutionarilyStable_of_le (t := actionRule .P .D)
    (actionRule_ne (Or.inl (by decide))) ?_ ?_
  · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
      (actionRule .P .D) (actionRule .C .D)
    simp only [actionRule_G, actionRule_B, cost, hCG, hPG, sub_self, mul_zero, add_zero] at hd
    nlinarith [mul_nonneg hg0.le (sub_nonneg.2 hac)]
  · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
      (actionRule .C .D) (actionRule .P .D)
    simp only [actionRule_G, actionRule_B, cost, hCG, hPG, sub_self, mul_zero, add_zero] at hd
    nlinarith [mul_nonneg hg0'.le (sub_nonneg.2 hac)]

-- For `c > 0` and `0 < μ ≤ 1/2`, `CP` is not evolutionarily stable when the norm gives a good
-- reputation both for cooperating with and for defecting against good recipients.
private theorem not_isEvolutionarilyStable_CP_of_DG (hc : 0 < c) (h0 : 0 < μ) (h1 : μ ≤ 1 / 2)
    (hCG : n .C .G = .G) (hDG : n .D .G = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .P) := by
  apply not_isEvolutionarilyStable_of_lt (t := actionRule .D .P)
  have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
    (actionRule .D .P) (actionRule .C .P)
  obtain ⟨hg0, -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .P)
  simp only [actionRule_G, actionRule_B, cost, hCG, hDG, sub_self, mul_zero, add_zero,
    sub_zero] at hd
  nlinarith [mul_pos hg0 hc]

-- For `α > 0` and `0 < μ ≤ 1/2`, `CP` is not evolutionarily stable when the norm gives a good
-- reputation both for punishing and for defecting against bad recipients.
private theorem not_isEvolutionarilyStable_CP_of_DB (hα : 0 < α) (h0 : 0 < μ) (h1 : μ ≤ 1 / 2)
    (hPB : n .P .B = .G) (hDB : n .D .B = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .P) := by
  apply not_isEvolutionarilyStable_of_lt (t := actionRule .C .D)
  have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
    (actionRule .C .D) (actionRule .C .P)
  obtain ⟨-, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .P)
  simp only [actionRule_G, actionRule_B, cost, hPB, hDB, sub_self, mul_zero, add_zero,
    sub_zero, zero_add] at hd
  nlinarith [mul_pos (sub_pos.2 hg1) hα]

-- For `0 < μ ≤ 1/2` and `α ≤ c`, `CP` is not evolutionarily stable when the norm gives a good
-- reputation both for cooperating with and for punishing good recipients.
private theorem not_isEvolutionarilyStable_CP_of_PG (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) (hac : α ≤ c)
    (hCG : n .C .G = .G) (hPG : n .P .G = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .P) := by
  obtain ⟨hg0, -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .P)
  obtain ⟨hg0', -⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .P .P)
  refine not_isEvolutionarilyStable_of_le (t := actionRule .P .P)
    (actionRule_ne (Or.inl (by decide))) ?_ ?_
  · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
      (actionRule .P .P) (actionRule .C .P)
    simp only [actionRule_G, actionRule_B, cost, hCG, hPG, sub_self, mul_zero, add_zero] at hd
    nlinarith [mul_nonneg hg0.le (sub_nonneg.2 hac)]
  · have hd := invasionPayoff_sub_of_uniform (b := b) (c := c) (α := α) (β := β) (μ := μ)
      (n := n) (actionRule .C .P) .P
    simp only [actionRule_G, actionRule_B, cost, sub_self, mul_zero, add_zero] at hd
    nlinarith [mul_nonneg hg0'.le (sub_nonneg.2 hac)]

-- For `0 < μ ≤ 1/2` and `c ≤ α`, `CP` is not evolutionarily stable when the norm gives a good
-- reputation both for punishing and for cooperating with bad recipients.
private theorem not_isEvolutionarilyStable_CP_of_CB (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) (hca : c ≤ α)
    (hPB : n .P .B = .G) (hCB : n .C .B = .G) :
    ¬ EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) (actionRule .C .P) := by
  obtain ⟨-, hg1⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .P)
  obtain ⟨-, hg1'⟩ := equilibriumGood_pos_lt_one (n := n) h0 h1 (actionRule .C .C)
  refine not_isEvolutionarilyStable_of_le (t := actionRule .C .C)
    (actionRule_ne (Or.inr (by decide))) ?_ ?_
  · have hd := invasionPayoff_sub' (b := b) (c := c) (α := α) (β := β) (μ := μ) (n := n)
      (actionRule .C .C) (actionRule .C .P)
    simp only [actionRule_G, actionRule_B, cost, hPB, hCB, sub_self, mul_zero, add_zero,
      zero_add] at hd
    nlinarith [mul_nonneg (sub_nonneg.2 hg1.le) (sub_nonneg.2 hca)]
  · have hd := invasionPayoff_sub_of_uniform (b := b) (c := c) (α := α) (β := β) (μ := μ)
      (n := n) (actionRule .C .P) .C
    simp only [actionRule_G, actionRule_B, cost, sub_self, mul_zero, zero_add] at hd
    nlinarith [mul_nonneg (sub_nonneg.2 hg1'.le) (sub_nonneg.2 hca)]

-- For a rule that cooperates with good recipients only, the cooperation rate is the
-- equilibrium fraction of good individuals.
private theorem cooperationRate_eq {s : ActionRule} (hG : s .G = .C) (hB : s .B ≠ .C) :
    cooperationRate μ n s = equilibriumGood μ n s := by
  simp [cooperationRate, hG, hB]

-- For `0 < μ < 1/2` and such a rule, cooperativity means that the norm rewards following the
-- rule against both reputations.
private theorem cooperative_iff (h0 : 0 < μ) (h1 : μ < 1 / 2) {s : ActionRule} (hG : s .G = .C)
    (hB : s .B ≠ .C) :
    1 - μ ≤ cooperationRate μ n s ↔ n (s .G) .G = .G ∧ n (s .B) .B = .G := by
  rw [cooperationRate_eq hG hB]
  rcases equilibriumGood_cases (n := n) h0 h1.le s with ⟨h₁, h₂, h⟩ | ⟨h₁, h | h⟩
  · simp only [h₁, h₂, h, le_refl, and_self]
  · rw [h]
    constructor
    · intro hle
      linarith
    · rintro ⟨h₂, h₃⟩
      rcases h₁ with h₁ | h₁ <;> simp_all
  · rw [h]
    constructor
    · intro hle
      linarith
    · rintro ⟨h₂, h₃⟩
      rcases h₁ with h₁ | h₁ <;> simp_all

-- If `0 < x`, `0 < y` and `x < (1 - 2μ) y`, then `μ < 1/2`.
private theorem lt_half_of_lt_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x < (1 - 2 * μ) * y) :
    μ < 1 / 2 := by
  by_contra hle
  push Not at hle
  nlinarith

-- For `b, c, α > 0` and `0 < μ ≤ 1/2`, a norm stabilizes `CD` if and only if it is a `CD` norm
-- and `c < q b`.
private theorem stabilizes_CD_iff (hb : 0 < b) (hc : 0 < c) (hα : 0 < α) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2) :
    Stabilizes b c α β μ n (actionRule .C .D) ↔
      (n .C .G = .G ∧ n .D .G = .B ∧ n .D .B = .G ∧ (α ≤ c → n .P .G = .B)) ∧
        c < (1 - 2 * μ) * b := by
  constructor
  · rintro ⟨hco, hes⟩
    have hq := lt_of_isEvolutionarilyStable_CD hb hc h0 h1 hes
    obtain ⟨hCG, hDB⟩ := (cooperative_iff (n := n) h0 (lt_half_of_lt_mul hc hb hq)
      (s := actionRule .C .D) rfl (by decide)).1 hco
    simp only [actionRule_G, actionRule_B] at hCG hDB
    refine ⟨⟨hCG, ?_, hDB, fun hac => ?_⟩, hq⟩
    · by_contra hDG
      exact not_isEvolutionarilyStable_CD_of_DG hc h0 h1 hCG (eq_G_of_ne_B hDG) hes
    · by_contra hPG
      exact not_isEvolutionarilyStable_CD_of_PG h0 h1 hac hCG (eq_G_of_ne_B hPG) hes
  · rintro ⟨⟨hCG, hDG, hDB, hPG⟩, hq⟩
    refine ⟨(cooperative_iff (n := n) h0 (lt_half_of_lt_mul hc hb hq)
      (s := actionRule .C .D) rfl (by decide)).2 ⟨hCG, hDB⟩, ?_⟩
    exact isEvolutionarilyStable_CD hc hα h0 h1 hCG hDG hDB hPG hq

-- For `b, c, α, β > 0` and `0 < μ ≤ 1/2`, a norm stabilizes `CP` if and only if it is a `CP` norm,
-- `c < q (b + β)` and `α < q (b + β)`.
private theorem stabilizes_CP_iff (hb : 0 < b) (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β)
    (h0 : 0 < μ) (h1 : μ ≤ 1 / 2) :
    Stabilizes b c α β μ n (actionRule .C .P) ↔
      (n .C .G = .G ∧ n .D .G = .B ∧ n .D .B = .B ∧ n .P .B = .G ∧ (α ≤ c → n .P .G = .B) ∧
        (c ≤ α → n .C .B = .B)) ∧
        c < (1 - 2 * μ) * (b + β) ∧ α < (1 - 2 * μ) * (b + β) := by
  have hbβ : 0 < b + β := by linarith
  constructor
  · rintro ⟨hco, hes⟩
    obtain ⟨hqc, hqα⟩ := lt_of_isEvolutionarilyStable_CP hb hβ h0 h1 hes
    obtain ⟨hCG, hPB⟩ := (cooperative_iff (n := n) h0 (lt_half_of_lt_mul hc hbβ hqc)
      (s := actionRule .C .P) rfl (by decide)).1 hco
    simp only [actionRule_G, actionRule_B] at hCG hPB
    refine ⟨⟨hCG, ?_, ?_, hPB, fun hac => ?_, fun hca => ?_⟩, hqc, hqα⟩
    · by_contra hDG
      exact not_isEvolutionarilyStable_CP_of_DG hc h0 h1 hCG (eq_G_of_ne_B hDG) hes
    · by_contra hDB
      exact not_isEvolutionarilyStable_CP_of_DB hα h0 h1 hPB (eq_G_of_ne_B hDB) hes
    · by_contra hPG
      exact not_isEvolutionarilyStable_CP_of_PG h0 h1 hac hCG (eq_G_of_ne_B hPG) hes
    · by_contra hCB
      exact not_isEvolutionarilyStable_CP_of_CB h0 h1 hca hPB (eq_G_of_ne_B hCB) hes
  · rintro ⟨⟨hCG, hDG, hDB, hPB, hPG, hCB⟩, hqc, hqα⟩
    refine ⟨(cooperative_iff (n := n) h0 (lt_half_of_lt_mul hc hbβ hqc)
      (s := actionRule .C .P) rfl (by decide)).2 ⟨hCG, hPB⟩, ?_⟩
    exact isEvolutionarilyStable_CP hc hα h0 h1 hCG hDG hDB hPB hPG hCB hqc hqα

-- For `c > 0` and `0 < μ ≤ 1/2`, an evolutionarily stable action rule that cooperates with good
-- recipients is `CD` or `CP`.
private theorem eq_CD_or_CP_of_isEvolutionarilyStable (hc : 0 < c) (h0 : 0 < μ)
    (h1 : μ ≤ 1 / 2) {s : ActionRule} (hG : s .G = .C)
    (h : EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) s) :
    s = actionRule .C .D ∨ s = actionRule .C .P := by
  have hs : s = actionRule .C (s .B) := funext fun J => by cases J <;> simp [hG]
  cases hB : s .B
  · rw [hs, hB] at h
    exact absurd h (not_isEvolutionarilyStable_CC hc h0 h1)
  · left
    rw [hs, hB]
  · right
    rw [hs, hB]

end Stability

/-- **Evolutionary stability of cooperative action rules under indirect reciprocity.** Let
`b, c, α, β > 0`, let `0 < μ ≤ 1/2` be the probability of a reputation error and `q = 1 - 2μ` the
social resolution, and write `CD`, `CP` and `DD` for the action rules that cooperate with good
recipients and defect against bad ones, cooperate with good recipients and punish bad ones, and
always defect. An action rule `s` is evolutionarily stable under a social norm `n` when it is so
in the symmetric game whose payoff of `t` against `s` is `invasionPayoff b c α β μ n t s`
(`EvolutionaryGame.IsEvolutionarilyStable`). Call `n` a `CD` norm when it gives a good
reputation for cooperating with a good recipient and for defecting against a bad one, and a bad
reputation for defecting against a good one and, when `α ≤ c`, for punishing a good one; call it
a `CP` norm when it gives a good reputation for cooperating with a good recipient and for
punishing a bad one, and a bad reputation for defecting against either, for punishing a good
recipient when `α ≤ c` and for cooperating with a bad one when `c ≤ α`. Then:

1. every action rule that cooperates with good recipients and is evolutionarily stable under some
   norm is `CD` or `CP`; and an action rule that cooperates with good recipients is stabilized
   (`Stabilizes`) by some norm, for some parameters `b', c', α', β' > 0` and `0 < μ' ≤ 1/2`,
   if and only if it is `CD` or `CP`;
2. under a `CD` norm, `CD` is evolutionarily stable if and only if `q > c/b`;
3. under a `CP` norm, `CP` is evolutionarily stable if and only if `q > max {c, α}/(b + β)`;
4. `DD` is evolutionarily stable under every norm;
5. if `max {c, α}/(b + β) < q < c/b`, then `CD` is evolutionarily stable under no norm, and every
   `CP` norm stabilizes `CP`;
6. some error rate `μ'` with `0 < μ' ≤ 1/2` satisfies `max {c, α}/(b + β) < 1 - 2μ' < c/b`
   if and only if `α/(b + β) < c/b` and `max {c, α} < b + β`; the second condition
   follows from the first when `c ≤ b`; and under both, the set of error rates `μ'` with
   `0 < μ' ≤ 1/2` at which some norm stabilizes `CD` is a proper subset of the set of those at
   which some norm stabilizes `CP`;
7. a norm stabilizes `CD` if and only if it is a `CD` norm and `q > c/b`, and it stabilizes `CP`
   if and only if it is a `CP` norm and `q > max {c, α}/(b + β)`;
8. a norm that stabilizes an action rule that cooperates with good recipients gives a good
   reputation for following the rule against a recipient of either reputation, and a bad one for
   every action that costs less than the action the rule prescribes against that recipient.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, main text and Fig. 2,
and Supplementary Information, Sections 2 and 3, for the model with `0 < μ < 1/2`, the norms
that stabilize `CD` and `CP` when `α < c` and when `α > c`, the thresholds `q > c/b` and
`q > max {c, α}/(b + β)` (the limits `ω → 1` of `ωqb > (2 - ω)c` and
`ωq(b + β) > (2 - ω) max {c, α}`), the stability of `DD`, the instability of unconditional
cooperation, the general pattern of item 8, and the stabilization of cooperation by punishment
for some `q < c/b`. The source treats neither `α = c` nor the condition for the window of item 6
to hold admissible values of `q`. -/
theorem evolutionarilyStable_cooperative_action_rules {b c α β μ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hα : 0 < α) (hβ : 0 < β) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1 / 2) :
    let q := 1 - 2 * μ
    let CD := actionRule .C .D
    let CP := actionRule .C .P
    let DD := actionRule .D .D
    let ESS := fun (n : SocialNorm) (s : ActionRule) =>
      EvolutionaryGame.IsEvolutionarilyStable (invasionPayoff b c α β μ n) s
    let NormCD := fun (n : SocialNorm) =>
      n .C .G = .G ∧ n .D .G = .B ∧ n .D .B = .G ∧ (α ≤ c → n .P .G = .B)
    let NormCP := fun (n : SocialNorm) =>
      n .C .G = .G ∧ n .D .G = .B ∧ n .D .B = .B ∧ n .P .B = .G ∧ (α ≤ c → n .P .G = .B) ∧
        (c ≤ α → n .C .B = .B)
    ((∀ n s, s .G = .C → ESS n s → s = CD ∨ s = CP) ∧
      ∀ s : ActionRule, s .G = .C →
        ((∃ b' c' α' β' μ' : ℝ, 0 < b' ∧ 0 < c' ∧ 0 < α' ∧ 0 < β' ∧ 0 < μ' ∧ μ' ≤ 1 / 2 ∧
          ∃ n, Stabilizes b' c' α' β' μ' n s) ↔ s = CD ∨ s = CP)) ∧
    (∀ n, NormCD n → (ESS n CD ↔ c / b < q)) ∧
    (∀ n, NormCP n → (ESS n CP ↔ max c α / (b + β) < q)) ∧
    (∀ n, ESS n DD) ∧
    (max c α / (b + β) < q → q < c / b →
      (∀ n, ¬ ESS n CD) ∧ ∀ n, NormCP n → Stabilizes b c α β μ n CP) ∧
    ((∃ μ' : ℝ, 0 < μ' ∧ μ' ≤ 1 / 2 ∧ max c α / (b + β) < 1 - 2 * μ' ∧ 1 - 2 * μ' < c / b) ↔
        α / (b + β) < c / b ∧ max c α < b + β) ∧
      (c ≤ b → α / (b + β) < c / b → max c α < b + β) ∧
      (α / (b + β) < c / b → max c α < b + β →
        {μ' : ℝ | 0 < μ' ∧ μ' ≤ 1 / 2 ∧ ∃ n, Stabilizes b c α β μ' n CD} ⊂
          {μ' : ℝ | 0 < μ' ∧ μ' ≤ 1 / 2 ∧ ∃ n, Stabilizes b c α β μ' n CP}) ∧
    (∀ n, Stabilizes b c α β μ n CD ↔ NormCD n ∧ c / b < q) ∧
    (∀ n, Stabilizes b c α β μ n CP ↔ NormCP n ∧ max c α / (b + β) < q) ∧
    ∀ n s, s .G = .C → Stabilizes b c α β μ n s →
      (∀ J, n (s J) J = .G) ∧ ∀ J X, cost c α X < cost c α (s J) → n X J = .B := by
  intro q CD CP DD ESS NormCD NormCP
  simp only [q, CD, CP, DD, ESS, NormCD, NormCP]
  have hbβ : 0 < b + β := by linarith
  have hCDq (μ' : ℝ) : c / b < 1 - 2 * μ' ↔ c < (1 - 2 * μ') * b := div_lt_iff₀ hb
  have hCPq (μ' : ℝ) : max c α / (b + β) < 1 - 2 * μ' ↔
      c < (1 - 2 * μ') * (b + β) ∧ α < (1 - 2 * μ') * (b + β) := by
    rw [div_lt_iff₀ hbβ, max_lt_iff]
  -- A norm that gives a good reputation only for cooperating with good recipients and for
  -- defecting against bad ones, and one that does so only for cooperating with good recipients
  -- and for punishing bad ones.
  let m₀ : SocialNorm := fun X J =>
    match X, J with
    | .C, .G => .G
    | .D, .B => .G
    | _, _ => .B
  let n₀ : SocialNorm := fun X J =>
    match X, J with
    | .C, .G => .G
    | .P, .B => .G
    | _, _ => .B
  have hCPstab (μ' : ℝ) (h0 : 0 < μ') (h1 : μ' ≤ 1 / 2) (h : max c α / (b + β) < 1 - 2 * μ') :
      Stabilizes b c α β μ' n₀ (actionRule .C .P) :=
    (stabilizes_CP_iff hb hc hα hβ h0 h1).2
      ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, (hCPq μ').1 h⟩
  have hwindow (h₁ : α / (b + β) < c / b) : max c α / (b + β) < c / b := by
    rw [div_lt_iff₀ hbβ, max_lt_iff]
    refine ⟨?_, (div_lt_iff₀ hbβ).1 h₁⟩
    rw [div_mul_eq_mul_div, lt_div_iff₀ hb]
    nlinarith
  have harith : (∃ μ' : ℝ, 0 < μ' ∧ μ' ≤ 1 / 2 ∧ max c α / (b + β) < 1 - 2 * μ' ∧
      1 - 2 * μ' < c / b) ↔ α / (b + β) < c / b ∧ max c α < b + β := by
    constructor
    · rintro ⟨μ', h0', -, hlo, hhi⟩
      have hmax : α / (b + β) ≤ max c α / (b + β) :=
        div_le_div_of_nonneg_right (le_max_right c α) hbβ.le
      refine ⟨by linarith, ?_⟩
      have h₁ : max c α / (b + β) < 1 := by linarith
      rwa [div_lt_one hbβ] at h₁
    · rintro ⟨h₁, h₂⟩
      have hm0 : 0 < max c α / (b + β) := div_pos (lt_max_of_lt_left hc) hbβ
      have hm1 : max c α / (b + β) < 1 := (div_lt_one hbβ).2 h₂
      have hmu : max c α / (b + β) < min (c / b) 1 := lt_min (hwindow h₁) hm1
      have hu1 : min (c / b) 1 ≤ 1 := min_le_right _ _
      have huc : min (c / b) 1 ≤ c / b := min_le_left _ _
      refine ⟨(1 - (max c α / (b + β) + min (c / b) 1) / 2) / 2, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨⟨fun n s hG h => eq_CD_or_CP_of_isEvolutionarilyStable hc hμ₀ hμ₁ hG h,
    fun s hG => ⟨?_, ?_⟩⟩, ?_, ?_, fun n => isEvolutionarilyStable_DD hc hα hμ₀ hμ₁, ?_, harith,
    ?_, ?_, fun n => by rw [stabilizes_CD_iff hb hc hα hμ₀ hμ₁, hCDq μ],
    fun n => by rw [stabilizes_CP_iff hb hc hα hβ hμ₀ hμ₁, hCPq μ], ?_⟩
  · rintro ⟨b', c', α', β', μ', -, hc', -, -, h0', h1', n, -, hes⟩
    exact eq_CD_or_CP_of_isEvolutionarilyStable hc' h0' h1' hG hes
  · rintro (rfl | rfl)
    · refine ⟨4, 1, 1, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, m₀, ?_⟩
      exact (stabilizes_CD_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)).2 ⟨⟨rfl, rfl, rfl, fun _ => rfl⟩, by norm_num⟩
    · refine ⟨4, 1, 1, 1, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, n₀, ?_⟩
      exact (stabilizes_CP_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
        ⟨⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩, by norm_num, by norm_num⟩
  · rintro n ⟨hCG, hDG, hDB, hPG⟩
    rw [hCDq μ]
    exact ⟨lt_of_isEvolutionarilyStable_CD hb hc hμ₀ hμ₁,
      isEvolutionarilyStable_CD hc hα hμ₀ hμ₁ hCG hDG hDB hPG⟩
  · rintro n ⟨hCG, hDG, hDB, hPB, hPG, hCB⟩
    rw [hCPq μ]
    exact ⟨lt_of_isEvolutionarilyStable_CP hb hβ hμ₀ hμ₁,
      fun h => isEvolutionarilyStable_CP hc hα hμ₀ hμ₁ hCG hDG hDB hPB hPG hCB h.1 h.2⟩
  · intro hlo hhi
    refine ⟨fun n hn => ?_, fun n hn => (stabilizes_CP_iff hb hc hα hβ hμ₀ hμ₁).2
      ⟨hn, (hCPq μ).1 hlo⟩⟩
    have := (hCDq μ).2 (lt_of_isEvolutionarilyStable_CD hb hc hμ₀ hμ₁ hn)
    linarith
  · intro hcb h₁
    have hcb' : c / b ≤ 1 := (div_le_one hb).2 hcb
    have hα' : α < c / b * (b + β) := (div_lt_iff₀ hbβ).1 h₁
    have := mul_le_mul_of_nonneg_right hcb' hbβ.le
    exact max_lt (by linarith) (by linarith)
  · intro h₁ h₂
    have hsub : {μ' : ℝ | 0 < μ' ∧ μ' ≤ 1 / 2 ∧ ∃ n, Stabilizes b c α β μ' n (actionRule .C .D)} ⊆
        {μ' : ℝ | 0 < μ' ∧ μ' ≤ 1 / 2 ∧ ∃ n, Stabilizes b c α β μ' n (actionRule .C .P)} := by
      rintro μ' ⟨h0', h1', n, hn⟩
      refine ⟨h0', h1', n₀, hCPstab μ' h0' h1' ?_⟩
      have := (hCDq μ').2 ((stabilizes_CD_iff hb hc hα h0' h1').1 hn).2
      linarith [hwindow h₁]
    rw [Set.ssubset_iff_of_subset hsub]
    obtain ⟨μ', h0', h1', hlo, hhi⟩ := harith.2 ⟨h₁, h₂⟩
    refine ⟨μ', ⟨h0', h1', n₀, hCPstab μ' h0' h1' hlo⟩, ?_⟩
    rintro ⟨-, -, n, hn⟩
    have := (hCDq μ').2 ((stabilizes_CD_iff hb hc hα h0' h1').1 hn).2
    linarith
  · intro n s hG hs
    rcases eq_CD_or_CP_of_isEvolutionarilyStable hc hμ₀ hμ₁ hG hs.2 with rfl | rfl
    · obtain ⟨⟨hCG, hDG, hDB, hPG⟩, -⟩ := (stabilizes_CD_iff hb hc hα hμ₀ hμ₁).1 hs
      refine ⟨fun J => by cases J; exacts [hCG, hDB], fun J X hX => ?_⟩
      cases J <;> cases X <;> simp only [actionRule_G, actionRule_B, cost] at hX
      all_goals first | exact hDG | exact hPG hX.le | (exfalso; linarith)
    · obtain ⟨⟨hCG, hDG, hDB, hPB, hPG, hCB⟩, -⟩ := (stabilizes_CP_iff hb hc hα hβ hμ₀ hμ₁).1 hs
      refine ⟨fun J => by cases J; exacts [hCG, hPB], fun J X hX => ?_⟩
      cases J <;> cases X <;> simp only [actionRule_G, actionRule_B, cost] at hX
      all_goals first | exact hDG | exact hDB | exact hPG hX.le | exact hCB hX.le |
        (exfalso; linarith)

end Domains.Biology.Ecology.IndirectReciprocityPunishment
