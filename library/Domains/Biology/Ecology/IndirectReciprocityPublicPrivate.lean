/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.EvolutionaryGame
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Honest and hypocritical action rules under indirect reciprocity

Ohtsuki, Iwasa and Nowak (2015) study indirect reciprocity when interactions are public or
private. In an infinitely large population, a donor meets a random recipient and cooperates
(`C`: cost `c` to the donor, benefit `b` to the recipient) or defects (`D`: nothing). An
interaction is public with probability `p`, and then always observed, and private with
probability `1 - p`, and then observed with probability `q`; so an interaction is observed with
probability `q̄ = p + (1 - p) q` (`meanObs p q`). Reputations are good (`G`) or bad (`B`), and
everyone agrees on them. An action rule `a : Situation → Reputation → Action` gives the donor's
move in each situation against a recipient of each reputation; `rule x y z w` is the rule written
`xyzw` in the source, so `rule .C .D .C .D` is the honest rule `CDCD` and `rule .C .D .D .D` the
hypocritical rule `CDDD`. A second-order social norm `n : Situation → Reputation → Action →
Reputation` gives an observed donor's new reputation from the situation, the recipient's
reputation and the donor's action. In situation `s` the new reputation is recorded wrongly, and
adopted by everyone, with probability `e s`; the source's reduced model lets these error rates
tend to `0`.

No player leaves the population (the source's continuation probability `ω` is `1`; its reduced
model takes `ω → 1`). The fraction of good players among those following `t`, when a fraction
`g` of the whole population is good, moves as `goodInflow p q e n t g - q̄ g'`
(`reputationDrift`). Reputations equilibrate before selection acts: residents following `a` sit
at the rest point `goodFraction p q e n a`, and a rare mutant following `t` at the rest point of
its own dynamics in that population. `mutantPayoff b c p q e n t a` is the mutant's payoff per
interaction, as donor and as recipient with probability `1/2` each. An action rule is
evolutionarily stable when it is so in the symmetric game with these payoffs
(`MathlibExt.GameTheory.EvolutionaryGame`), and `IsESSUnderRareErrors` asks for this at all small
enough positive error rates.

## Main definitions

* `goodFraction p q e n a`: the equilibrium fraction of good players among residents.
* `mutantPayoff b c p q e n t a`: the payoff of a rare mutant `t` among residents `a`.
* `IsESSUnderRareErrors b c p q n a`: `a` is evolutionarily stable under `n` at all small enough
  positive error rates.

## Main results

* `honest_and_hypocritical_rules_ess`: across all 256 norms, `DDDD` is always evolutionarily
  stable, and the only stable rule when `b/c < q̄/q` and `b/c < q̄/p`; the hypocritical rule `CDDD`
  is stable under some norm when `b/c > q̄/p`; the honest rule `CDCD` is stable under a norm
  exactly when `b/c > q̄/q` and the norm assesses by Simple Standing, Stern Judging or Shunning in
  each situation; `CCCD` and `CDCC` are stable under some norm when `b/c > q̄/((1 - p) q)` and
  `b/c > q̄/(p q)` respectively; and `q̄/q = 1 + p (1 - q)/q < 1/q` for `q < 1`.

## Implementation notes

`reputationDrift_goodFraction` and `eq_goodFraction_of_reputationDrift_eq_zero` show that
`goodFraction` is the unique rest point of the residents' reputation dynamics, and
`reputationDrift_eq_zero_iff` gives a mutant's. `mutantPayoff_sub_mutantPayoff` splits the payoff
difference between a mutant and the residents into one term for each situation and recipient's
reputation, weighted by how often it occurs: the change in `actionValue`, minus the donor's cost
plus `obs q s · v` times the weight of a good record, where `v = marginalValue b p q a` is the
source's marginal value of a good reputation. So an action rule beats every mutant when each of
its moves is the strictly better one there (`mutantPayoff_lt_of_forall_lt`,
`isEvolutionarilyStable_of_forall_lt`, and `isESSUnderRareErrors_of_forall_lt` at rare errors),
and is evolutionarily stable only if each of its moves is at least as good as the other one
(`actionValue_le_of_isEvolutionarilyStable`, `actionValue_le_of_isESSUnderRareErrors`).
`honest_assessment_iff` describes Simple Standing, Stern Judging and Shunning by what they call
good, and `card_actionRule` and `card_socialNorm` count the rules and the norms.

## References

* H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and private interactions",
  PLoS Comput. Biol. 11(11) (2015), e1004527, Models and Results, Figs. 1–3, and S1 Text,
  Sections 1–5; <https://doi.org/10.1371/journal.pcbi.1004527>.
-/

@[expose] public section

namespace Domains.Biology.Ecology.IndirectReciprocityPublicPrivate

open MathlibExt.GameTheory

-- Whether an interaction is public, and then always observed, or private.
inductive Situation
  | inPublic
  | inPrivate
  deriving DecidableEq

-- The two reputations: good and bad.
inductive Reputation
  | G
  | B
  deriving DecidableEq

-- The donor's two actions: cooperation and defection.
inductive Action
  | C
  | D
  deriving DecidableEq

instance : Fintype Situation :=
  ⟨{.inPublic, .inPrivate}, fun s => by cases s <;> simp⟩

instance : Fintype Reputation :=
  ⟨{.G, .B}, fun r => by cases r <;> simp⟩

instance : Fintype Action :=
  ⟨{.C, .D}, fun x => by cases x <;> simp⟩

-- An action rule: the donor's move in each situation against a recipient of each reputation.
abbrev ActionRule := Situation → Reputation → Action

-- An assessment rule: an observed donor's new reputation from the recipient's reputation and
-- the donor's action.
abbrev AssessmentRule := Reputation → Action → Reputation

-- A second-order social norm: an assessment rule for each situation.
abbrev SocialNorm := Situation → AssessmentRule

-- The action rule `xyzw`: `x` against a good and `y` against a bad recipient in public, `z` and
-- `w` in private.
def rule (x y z w : Action) : ActionRule
  | .inPublic, .G => x
  | .inPublic, .B => y
  | .inPrivate, .G => z
  | .inPrivate, .B => w

-- Simple Standing: cooperation is good, and defection is good against a bad recipient only.
def simpleStanding : AssessmentRule
  | _, .C => .G
  | .G, .D => .B
  | .B, .D => .G

-- Stern Judging: cooperating with a good recipient and defecting against a bad one are good;
-- the other two actions are bad.
def sternJudging : AssessmentRule
  | .G, .C => .G
  | .G, .D => .B
  | .B, .C => .B
  | .B, .D => .G

-- Shunning: only cooperation with a good recipient is good.
def shunning : AssessmentRule
  | .G, .C => .G
  | .G, .D => .B
  | .B, _ => .B

-- Scoring: cooperation is good and defection bad, whatever the recipient's reputation.
def scoring : AssessmentRule
  | _, .C => .G
  | _, .D => .B

-- `1` for cooperation and `0` for defection.
def coop : Action → ℝ
  | .C => 1
  | .D => 0

-- The weight `1 - e` of a good record for an assigned good reputation and `e` for an assigned
-- bad one, when records are wrong at the rate `e`.
def goodRecord (e : ℝ) : Reputation → ℝ
  | .G => 1 - e
  | .B => e

-- The observation probability of each situation: `1` in public and `q` in private.
def obs (q : ℝ) : Situation → ℝ
  | .inPublic => 1
  | .inPrivate => q

-- The average observation probability `q̄ = p + (1 - p) q`.
def meanObs (p q : ℝ) : ℝ := p + (1 - p) * q

-- The weight of a good record for a donor following `t` in situation `s`, when a fraction `g` of
-- recipients are good.
def recordedGood (e : Situation → ℝ) (n : SocialNorm) (t : ActionRule) (g : ℝ) (s : Situation) :
    ℝ :=
  g * goodRecord (e s) (n s .G (t s .G)) + (1 - g) * goodRecord (e s) (n s .B (t s .B))

-- The rate at which donors following `t` are observed and recorded good, when a fraction `g` of
-- recipients are good: public interactions at the rate `p`, private ones at `(1 - p) q`.
def goodInflow (p q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (t : ActionRule) (g : ℝ) : ℝ :=
  p * recordedGood e n t g .inPublic + (1 - p) * q * recordedGood e n t g .inPrivate

-- The rate of change of the fraction `g'` of good players among those following `t`, when a
-- fraction `g` of the whole population is good (source, S1 Text, eq. (5.5), with `ω = 1`).
def reputationDrift (p q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (t : ActionRule)
    (g g' : ℝ) : ℝ :=
  goodInflow p q e n t g - meanObs p q * g'

/-- **Equilibrium fraction of good players under public and private indirect reciprocity.** For
the frequency `p` of public interactions, the observation probability `q` of private ones, the
error rate `e s` of recorded reputations in each situation `s`, the social norm `n` and the
action rule `a`, let `I g = p · R inPublic g + (1 - p) q · R inPrivate g` (`goodInflow`), where
`R s g = g · ρ s (n s G (a s G)) + (1 - g) · ρ s (n s B (a s B))` and `ρ s` is `1 - e s` at the
reputation `G` and `e s` at `B`. With `q̄ = p + (1 - p) q`, `goodFraction p q e n a` is
`I 0 / (q̄ - (I 1 - I 0))`, where `x / 0 = 0`. When `0 < p < 1`, `0 ≤ q ≤ 1` and each `e s` lies
in `(0, 1)`, it is read as the equilibrium fraction of good players among residents following
`a`, whose reputation dynamics are `dg/dt = I g - q̄ g`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527, S1 Text,
Section 2.4, eq. (2.3), and Section 5.1, eq. (5.5) (the reputation dynamics and their unique
equilibrium `g*`); the continuation probability `ω` is set to `1` here, where the source's reduced
model takes `ω → 1` (Section 4.1), and the closed form is derived here. -/
noncomputable def goodFraction (p q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (a : ActionRule) :
    ℝ :=
  goodInflow p q e n a 0 / (meanObs p q - (goodInflow p q e n a 1 - goodInflow p q e n a 0))

-- The weight of cooperation by a donor following `t` in situation `s`, when a fraction `g` of
-- recipients are good.
def coopWeight (t : ActionRule) (g : ℝ) (s : Situation) : ℝ :=
  g * coop (t s .G) + (1 - g) * coop (t s .B)

/-- **Payoff of a rare mutant under public and private indirect reciprocity.** For the benefit
`b` and cost `c` of cooperation, the frequency `p` of public interactions, the observation
probability `q` of private ones, the error rates `e`, the social norm `n`, the mutant action rule
`t` and the resident action rule `a`, let `g = goodFraction p q e n a`, `q̄ = p + (1 - p) q` and
`h = I / q̄`, where `I = p · R inPublic + (1 - p) q · R inPrivate`,
`R s = g · ρ s (n s G (t s G)) + (1 - g) · ρ s (n s B (t s B))`, `ρ s` is `1 - e s` at the
reputation `G` and `e s` at `B`, and `x / 0 = 0`. Write `χ x` for `1` at `x = C` and `0` at `D`,
and `K r f s = r · χ (f s G) + (1 - r) · χ (f s B)`. Then `mutantPayoff b c p q e n t a` is
`(-c · (p · K g t inPublic + (1 - p) · K g t inPrivate) +
b · (p · K h a inPublic + (1 - p) · K h a inPrivate)) / 2`. When `0 < p < 1`, `0 ≤ q ≤ 1` and
each `e s` lies in `(0, 1)`, it is read as the payoff per interaction of a rare player following
`t` among residents following `a`: as donor it meets recipients good with probability `g`, and as
recipient it is good with probability `h`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527, S1 Text,
Section 5.1, eqs. (5.5)–(5.7) (the payoff per interaction, a player acting as donor or as
recipient with probability `1/2` each), for a rare mutant, with the continuation probability `ω`
set to `1` (derived here; the source's reduced model takes `ω → 1`, Section 4.1). -/
noncomputable def mutantPayoff (b c p q : ℝ) (e : Situation → ℝ) (n : SocialNorm)
    (t a : ActionRule) : ℝ :=
  (-c * (p * coopWeight t (goodFraction p q e n a) .inPublic +
        (1 - p) * coopWeight t (goodFraction p q e n a) .inPrivate) +
    b * (p * coopWeight a (goodInflow p q e n t (goodFraction p q e n a) / meanObs p q) .inPublic +
        (1 - p) *
          coopWeight a (goodInflow p q e n t (goodFraction p q e n a) / meanObs p q) .inPrivate)) /
    2

/-- **Evolutionary stability at rare errors under public and private indirect reciprocity.** For
the benefit `b` and cost `c` of cooperation, the frequency `p` of public interactions, the
observation probability `q` of private ones, the social norm `n` and the action rule `a`,
`IsESSUnderRareErrors b c p q n a` holds when there is `ε > 0` such that, for all error rates
`e` with `0 < e s < ε` in both situations, `a` is evolutionarily stable
(`EvolutionaryGame.IsEvolutionarilyStable`, Maynard Smith and Price) in the symmetric game whose
payoff of `t` against `a` is `mutantPayoff b c p q e n t a`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527, S1 Text,
Section 2.3 (an action rule is an ESS when it is its own best response, the case of several best
responses left aside) and Section 4.1, Table G (the reduced model: error rates negligibly small
but positive). Here stability is Maynard Smith and Price's, in the game of a rare mutant's
payoffs, asked for at every error rate below some `ε > 0`. -/
def IsESSUnderRareErrors (b c p q : ℝ) (n : SocialNorm) (a : ActionRule) : Prop :=
  ∃ ε > 0, ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < ε) →
    EvolutionaryGame.IsEvolutionarilyStable (mutantPayoff b c p q e n) a

-- The marginal value of a good reputation in a population following `a`,
-- `b (p d₁ + (1 - p) d₂) / q̄` with `dᵢ = χ (a s G) - χ (a s B)` in public and in private
-- (source, S1 Text, eq. (2.2), with `ω = 1`).
noncomputable def marginalValue (b p q : ℝ) (a : ActionRule) : ℝ :=
  b * (p * (coop (a .inPublic .G) - coop (a .inPublic .B)) +
      (1 - p) * (coop (a .inPrivate .G) - coop (a .inPrivate .B))) / meanObs p q

-- The value of the action `x` to a donor in situation `s` meeting a recipient of reputation `r`,
-- when a good reputation is worth `v`: minus its cost, plus `obs q s · v` times the weight of a
-- good record (source, S1 Text, Table E, with `ω = 1`).
def actionValue (c q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (v : ℝ) (s : Situation)
    (r : Reputation) (x : Action) : ℝ :=
  -c * coop x + obs q s * v * goodRecord (e s) (n s r x)

section Basic

@[simp] theorem rule_inPublic_G (x y z w : Action) : rule x y z w .inPublic .G = x := rfl
@[simp] theorem rule_inPublic_B (x y z w : Action) : rule x y z w .inPublic .B = y := rfl
@[simp] theorem rule_inPrivate_G (x y z w : Action) : rule x y z w .inPrivate .G = z := rfl
@[simp] theorem rule_inPrivate_B (x y z w : Action) : rule x y z w .inPrivate .B = w := rfl

@[simp] theorem coop_C : coop .C = 1 := rfl
@[simp] theorem coop_D : coop .D = 0 := rfl
@[simp] theorem goodRecord_G (e : ℝ) : goodRecord e .G = 1 - e := rfl
@[simp] theorem goodRecord_B (e : ℝ) : goodRecord e .B = e := rfl
@[simp] theorem obs_inPublic (q : ℝ) : obs q .inPublic = 1 := rfl
@[simp] theorem obs_inPrivate (q : ℝ) : obs q .inPrivate = q := rfl

/- There are `16` action rules and `256` second-order social norms. -/

@[simp] theorem card_situation : Fintype.card Situation = 2 := rfl
@[simp] theorem card_reputation : Fintype.card Reputation = 2 := rfl
@[simp] theorem card_action : Fintype.card Action = 2 := rfl

theorem card_actionRule : Fintype.card ActionRule = 16 := by
  simp

theorem card_socialNorm : Fintype.card SocialNorm = 256 := by
  simp

/- Simple Standing, Stern Judging and Shunning are the assessment rules that call cooperation
with a good recipient good and defection against one bad, and that do not call cooperation with a
bad recipient good and defection against one bad. -/

theorem honest_assessment_iff (m : AssessmentRule) :
    (m = simpleStanding ∨ m = sternJudging ∨ m = shunning) ↔
      m .G .C = .G ∧ m .G .D = .B ∧ ¬(m .B .C = .G ∧ m .B .D = .B) := by
  revert m
  decide

end Basic

section Equilibrium

variable {p q : ℝ} {e : Situation → ℝ} {n : SocialNorm}

-- For `0 < x < 1`, both weights of a good record are positive.
private theorem goodRecord_pos {x : ℝ} (hx : 0 < x ∧ x < 1) (r : Reputation) :
    0 < goodRecord x r := by
  cases r <;> simp <;> linarith [hx.1, hx.2]

-- For `0 < x < 1`, both weights of a good record are below `1`.
private theorem goodRecord_lt_one {x : ℝ} (hx : 0 < x ∧ x < 1) (r : Reputation) :
    goodRecord x r < 1 := by
  cases r <;> simp <;> linarith [hx.1, hx.2]

-- For `0 < p < 1` and `0 ≤ q`, `q̄ > 0`.
private theorem meanObs_pos (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) : 0 < meanObs p q := by
  unfold meanObs
  nlinarith

-- The rate `goodInflow` is affine in the fraction of good recipients (no hypotheses).
private theorem goodInflow_eq (t : ActionRule) (g : ℝ) :
    goodInflow p q e n t g =
      goodInflow p q e n t 0 + g * (goodInflow p q e n t 1 - goodInflow p q e n t 0) := by
  simp only [goodInflow, recordedGood]
  ring

-- For `0 < p < 1`, `0 ≤ q` and error rates `e s` in `(0, 1)`, the denominator of `goodFraction`
-- exceeds its numerator, which is positive.
private theorem goodFraction_bounds (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) (a : ActionRule) :
    0 < goodInflow p q e n a 0 ∧
      goodInflow p q e n a 0 <
        meanObs p q - (goodInflow p q e n a 1 - goodInflow p q e n a 0) := by
  have h1 := goodRecord_pos (he .inPublic) (n .inPublic .B (a .inPublic .B))
  have h2 := goodRecord_pos (he .inPrivate) (n .inPrivate .B (a .inPrivate .B))
  have h3 := goodRecord_lt_one (he .inPublic) (n .inPublic .G (a .inPublic .G))
  have h4 := goodRecord_lt_one (he .inPrivate) (n .inPrivate .G (a .inPrivate .G))
  have hpq : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) hq
  simp only [goodInflow, recordedGood, meanObs]
  constructor
  · nlinarith [mul_nonneg hpq h2.le]
  · nlinarith [mul_nonneg hpq (sub_nonneg.2 h4.le)]

theorem goodFraction_pos (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) (a : ActionRule) : 0 < goodFraction p q e n a := by
  obtain ⟨h0, h1⟩ := goodFraction_bounds (n := n) hp hp1 hq he a
  exact div_pos h0 (h0.trans h1)

theorem goodFraction_lt_one (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) (a : ActionRule) : goodFraction p q e n a < 1 := by
  obtain ⟨h0, h1⟩ := goodFraction_bounds (n := n) hp hp1 hq he a
  exact (div_lt_one (h0.trans h1)).2 h1

/- `goodFraction p q e n a` is the unique rest point of the reputation dynamics of residents
following `a`, `dg/dt = reputationDrift p q e n a g g`. -/

theorem reputationDrift_goodFraction (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) (a : ActionRule) :
    reputationDrift p q e n a (goodFraction p q e n a) (goodFraction p q e n a) = 0 := by
  obtain ⟨h0, h1⟩ := goodFraction_bounds (n := n) hp hp1 hq he a
  have hd : meanObs p q - (goodInflow p q e n a 1 - goodInflow p q e n a 0) ≠ 0 := by linarith
  unfold reputationDrift goodFraction
  rw [goodInflow_eq]
  field_simp
  ring

theorem eq_goodFraction_of_reputationDrift_eq_zero (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) {a : ActionRule} {g : ℝ}
    (hg : reputationDrift p q e n a g g = 0) : g = goodFraction p q e n a := by
  obtain ⟨h0, h1⟩ := goodFraction_bounds (n := n) hp hp1 hq he a
  have hd : meanObs p q - (goodInflow p q e n a 1 - goodInflow p q e n a 0) ≠ 0 := by linarith
  unfold goodFraction
  rw [eq_div_iff hd]
  unfold reputationDrift at hg
  rw [goodInflow_eq] at hg
  linarith

/- A rare mutant following `t`, in a population whose good fraction is `g`, has the unique rest
point `goodInflow p q e n t g / q̄` of its reputation dynamics. -/

theorem reputationDrift_eq_zero_iff (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q) (t : ActionRule)
    (g g' : ℝ) :
    reputationDrift p q e n t g g' = 0 ↔ g' = goodInflow p q e n t g / meanObs p q := by
  have hm := (meanObs_pos hp hp1 hq).ne'
  unfold reputationDrift
  rw [eq_div_iff hm]
  constructor <;> intro h <;> linarith

end Equilibrium

section Payoff

variable {b c p q : ℝ} {e : Situation → ℝ} {n : SocialNorm}

/- The payoff difference between a mutant `t` and the residents `a` is the sum, over the four
situations and recipient's reputations, of how often each occurs times the difference in
`actionValue` between the mutant's move and the residents' there. -/

theorem mutantPayoff_sub_mutantPayoff (t a : ActionRule) :
    mutantPayoff b c p q e n t a - mutantPayoff b c p q e n a a =
      (p * (goodFraction p q e n a *
              (actionValue c q e n (marginalValue b p q a) .inPublic .G (t .inPublic .G) -
                actionValue c q e n (marginalValue b p q a) .inPublic .G (a .inPublic .G)) +
            (1 - goodFraction p q e n a) *
              (actionValue c q e n (marginalValue b p q a) .inPublic .B (t .inPublic .B) -
                actionValue c q e n (marginalValue b p q a) .inPublic .B (a .inPublic .B))) +
        (1 - p) * (goodFraction p q e n a *
              (actionValue c q e n (marginalValue b p q a) .inPrivate .G (t .inPrivate .G) -
                actionValue c q e n (marginalValue b p q a) .inPrivate .G (a .inPrivate .G)) +
            (1 - goodFraction p q e n a) *
              (actionValue c q e n (marginalValue b p q a) .inPrivate .B (t .inPrivate .B) -
                actionValue c q e n (marginalValue b p q a) .inPrivate .B (a .inPrivate .B)))) /
        2 := by
  simp only [mutantPayoff, coopWeight, goodInflow, recordedGood, marginalValue, actionValue,
    obs_inPublic, obs_inPrivate]
  ring

/- An action rule beats every mutant when each of its moves is the strictly better one, given the
marginal value of a good reputation. -/

theorem mutantPayoff_lt_of_forall_lt (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) {a : ActionRule}
    (h : ∀ s r x, x ≠ a s r →
      actionValue c q e n (marginalValue b p q a) s r x <
        actionValue c q e n (marginalValue b p q a) s r (a s r))
    {t : ActionRule} (ht : t ≠ a) :
    mutantPayoff b c p q e n t a < mutantPayoff b c p q e n a a := by
  have hg0 := goodFraction_pos (n := n) hp hp1 hq he a
  have hg1 := goodFraction_lt_one (n := n) hp hp1 hq he a
  set g := goodFraction p q e n a
  set V := actionValue c q e n (marginalValue b p q a)
  have hle : ∀ s r, V s r (t s r) - V s r (a s r) ≤ 0 := by
    intro s r
    by_cases hsr : t s r = a s r
    · rw [hsr, sub_self]
    · exact (sub_neg.2 (h s r _ hsr)).le
  have hne : ∃ s r, t s r ≠ a s r := by
    by_contra hcon
    exact ht (funext fun s => funext fun r => by_contra fun h' => hcon ⟨s, r, h'⟩)
  obtain ⟨s₀, r₀, h₀⟩ := hne
  have hlt := sub_neg.2 (h s₀ r₀ _ h₀)
  have key := mutantPayoff_sub_mutantPayoff (b := b) (c := c) (p := p) (q := q) (e := e) (n := n)
    t a
  have w1 : 0 < 1 - p := by linarith
  have w2 : 0 < 1 - g := by linarith
  have a1 := hle .inPublic .G
  have a2 := hle .inPublic .B
  have a3 := hle .inPrivate .G
  have a4 := hle .inPrivate .B
  rw [← sub_neg, key]
  have b1 := mul_nonneg (mul_nonneg hp.le hg0.le) (neg_nonneg.2 a1)
  have b2 := mul_nonneg (mul_nonneg hp.le w2.le) (neg_nonneg.2 a2)
  have b3 := mul_nonneg (mul_nonneg w1.le hg0.le) (neg_nonneg.2 a3)
  have b4 := mul_nonneg (mul_nonneg w1.le w2.le) (neg_nonneg.2 a4)
  cases s₀ <;> cases r₀
  · nlinarith [mul_pos (mul_pos hp hg0) (neg_pos.2 hlt)]
  · nlinarith [mul_pos (mul_pos hp w2) (neg_pos.2 hlt)]
  · nlinarith [mul_pos (mul_pos w1 hg0) (neg_pos.2 hlt)]
  · nlinarith [mul_pos (mul_pos w1 w2) (neg_pos.2 hlt)]

/- No mutant beats an evolutionarily stable action rule, so each of its moves is at least as good
as the other one, given the marginal value of a good reputation. -/

theorem actionValue_le_of_isEvolutionarilyStable (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) {a : ActionRule}
    (ha : EvolutionaryGame.IsEvolutionarilyStable (mutantPayoff b c p q e n) a) (s : Situation)
    (r : Reputation) (x : Action) :
    actionValue c q e n (marginalValue b p q a) s r x ≤
      actionValue c q e n (marginalValue b p q a) s r (a s r) := by
  have hg0 := goodFraction_pos (n := n) hp hp1 hq he a
  have hg1 := goodFraction_lt_one (n := n) hp hp1 hq he a
  set g := goodFraction p q e n a
  set V := actionValue c q e n (marginalValue b p q a)
  -- the mutant that differs from `a` only in situation `s` against reputation `r`
  set t : ActionRule := fun s' r' => if s' = s ∧ r' = r then x else a s' r' with ht_def
  have hweak : mutantPayoff b c p q e n t a ≤ mutantPayoff b c p q e n a a := by
    by_cases hta : t = a
    · rw [hta]
    · rcases ha t hta with h | h
      · exact h.le
      · exact h.1.le
  have key := mutantPayoff_sub_mutantPayoff (b := b) (c := c) (p := p) (q := q) (e := e) (n := n)
    t a
  have hd : mutantPayoff b c p q e n t a - mutantPayoff b c p q e n a a ≤ 0 := by linarith
  rw [key] at hd
  have w1 : 0 < 1 - p := by linarith
  have w2 : 0 < 1 - g := by linarith
  cases s <;> cases r <;> simp [t] at hd
  · nlinarith [mul_pos hp hg0]
  · nlinarith [mul_pos hp w2]
  · nlinarith [mul_pos w1 hg0]
  · nlinarith [mul_pos w1 w2]

/- So an action rule each of whose moves is the strictly better one is evolutionarily stable. -/

theorem isEvolutionarilyStable_of_forall_lt (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    (he : ∀ s, 0 < e s ∧ e s < 1) {a : ActionRule}
    (h : ∀ s r x, x ≠ a s r →
      actionValue c q e n (marginalValue b p q a) s r x <
        actionValue c q e n (marginalValue b p q a) s r (a s r)) :
    EvolutionaryGame.IsEvolutionarilyStable (mutantPayoff b c p q e n) a :=
  fun _ ht => Or.inl (mutantPayoff_lt_of_forall_lt hp hp1 hq he h ht)

end Payoff

section Rules

variable {b c p q : ℝ} {e : Situation → ℝ} {n : SocialNorm}

theorem actionValue_C_sub_D (c q : ℝ) (e : Situation → ℝ) (n : SocialNorm) (v : ℝ)
    (s : Situation) (r : Reputation) :
    actionValue c q e n v s r .C - actionValue c q e n v s r .D =
      -c + obs q s * v * (goodRecord (e s) (n s r .C) - goodRecord (e s) (n s r .D)) := by
  simp only [actionValue, coop_C, coop_D]
  ring

-- Each move of `a` is the strictly better one when cooperating gains where `a` cooperates and
-- loses where `a` defects (no hypotheses).
private theorem forall_lt_of_signs {v : ℝ} {a : ActionRule}
    (h : ∀ s r, (a s r = .C → 0 < actionValue c q e n v s r .C - actionValue c q e n v s r .D) ∧
      (a s r = .D → actionValue c q e n v s r .C - actionValue c q e n v s r .D < 0)) :
    ∀ s r x, x ≠ a s r → actionValue c q e n v s r x < actionValue c q e n v s r (a s r) := by
  intro s r x hx
  obtain ⟨hC, hD⟩ := h s r
  cases hxa : a s r
  · rw [hxa] at hx
    cases x
    · exact absurd rfl hx
    · linarith [hC hxa]
  · rw [hxa] at hx
    cases x
    · linarith [hD hxa]
    · exact absurd rfl hx

theorem marginalValue_rule (x y z w : Action) :
    marginalValue b p q (rule x y z w) =
      b * (p * (coop x - coop y) + (1 - p) * (coop z - coop w)) / meanObs p q := rfl

-- Two cooperation indicators differ by at most `1` (no hypotheses).
private theorem abs_coop_sub_le (x y : Action) : |coop x - coop y| ≤ 1 := by
  cases x <;> cases y <;> norm_num

-- For `0 < x < 1`, two weights of a good record differ by at most `1`.
private theorem abs_goodRecord_sub_le {x : ℝ} (hx : 0 < x ∧ x < 1) (r r' : Reputation) :
    |goodRecord x r - goodRecord x r'| ≤ 1 := by
  rw [abs_le]
  cases r <;> cases r' <;> simp <;> constructor <;> linarith [hx.1, hx.2]

-- For `b ≥ 0`, `0 ≤ p ≤ 1` and `q̄ > 0`, `|v| ≤ b / q̄`.
private theorem abs_marginalValue_le (hb : 0 ≤ b) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hm : 0 < meanObs p q)
    (a : ActionRule) : |marginalValue b p q a| ≤ b / meanObs p q := by
  have hX : |p * (coop (a .inPublic .G) - coop (a .inPublic .B)) +
      (1 - p) * (coop (a .inPrivate .G) - coop (a .inPrivate .B))| ≤ 1 := by
    calc |p * (coop (a .inPublic .G) - coop (a .inPublic .B)) +
          (1 - p) * (coop (a .inPrivate .G) - coop (a .inPrivate .B))|
        ≤ |p * (coop (a .inPublic .G) - coop (a .inPublic .B))| +
          |(1 - p) * (coop (a .inPrivate .G) - coop (a .inPrivate .B))| := abs_add_le _ _
      _ = p * |coop (a .inPublic .G) - coop (a .inPublic .B)| +
          (1 - p) * |coop (a .inPrivate .G) - coop (a .inPrivate .B)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.2 hp1)]
      _ ≤ p * 1 + (1 - p) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (abs_coop_sub_le _ _) hp)
              (mul_le_mul_of_nonneg_left (abs_coop_sub_le _ _) (sub_nonneg.2 hp1))
      _ = 1 := by ring
  unfold marginalValue
  rw [abs_div, abs_mul, abs_of_nonneg hb, abs_of_pos hm]
  calc b * |p * (coop (a .inPublic .G) - coop (a .inPublic .B)) +
        (1 - p) * (coop (a .inPrivate .G) - coop (a .inPrivate .B))| / meanObs p q
      ≤ b * 1 / meanObs p q := by gcongr
    _ = b / meanObs p q := by rw [mul_one]

-- For `b ≥ 0`, `p ≥ 0`, `q̄ > 0` and a rule defecting in private, `|v| ≤ b p / q̄`.
private theorem abs_marginalValue_le_of_private (hb : 0 ≤ b) (hp : 0 ≤ p) (hm : 0 < meanObs p q)
    {a : ActionRule} (hG : a .inPrivate .G = .D) (hB : a .inPrivate .B = .D) :
    |marginalValue b p q a| ≤ b * p / meanObs p q := by
  have hX : |coop (a .inPublic .G) - coop (a .inPublic .B)| ≤ 1 := abs_coop_sub_le _ _
  unfold marginalValue
  rw [hG, hB, abs_div, abs_of_pos hm]
  simp only [sub_self, mul_zero, add_zero, abs_mul, abs_of_nonneg hb, abs_of_nonneg hp]
  calc b * (p * |coop (a .inPublic .G) - coop (a .inPublic .B)|) / meanObs p q
      ≤ b * (p * 1) / meanObs p q := by gcongr
    _ = b * p / meanObs p q := by rw [mul_one]

-- For `0 < c m < K` and `x < (K - c m) / (2 K)`, `c m < K (1 - 2 x)`.
private theorem lt_mul_one_sub_two_mul {c m K x : ℝ} (hcm : 0 < c * m) (hK : c * m < K)
    (hx : x < (K - c * m) / (2 * K)) : c * m < K * (1 - 2 * x) := by
  have hK0 : 0 < K := by linarith
  rw [lt_div_iff₀ (by positivity)] at hx
  nlinarith

-- For `c > 0`, `w > 0` and `0 < x < 1/2`, `0 ≤ -c + w (ρ r - ρ r')`, with `ρ = goodRecord x`,
-- forces `r = G`, `r' = B` and `c ≤ w (1 - 2 x)`.
private theorem eq_G_and_eq_B_of_nonneg {c w x : ℝ} (hc : 0 < c) (hw : 0 < w)
    (hx : 0 < x ∧ x < 1 / 2) {r r' : Reputation}
    (h : 0 ≤ -c + w * (goodRecord x r - goodRecord x r')) :
    r = .G ∧ r' = .B ∧ c ≤ w * (1 - 2 * x) := by
  have h2 : 0 < w * (1 - 2 * x) := mul_pos hw (by linarith [hx.2])
  cases r <;> cases r' <;> simp at h ⊢ <;> nlinarith

-- For `w > 0` and `x₁ ≠ x₂`, `-c + w (ρ r - ρ r') ≤ 0` with `c ≤ w (1 - 2 x)` at both rates
-- `x = x₁, x₂` (with `ρ = goodRecord x`) rules out `r = G` with `r' = B`.
private theorem not_eq_G_and_eq_B {c w x₁ x₂ : ℝ} (hw : 0 < w) (hx : x₁ ≠ x₂) {r r' : Reputation}
    (h₁ : -c + w * (goodRecord x₁ r - goodRecord x₁ r') ≤ 0) (h₁' : c ≤ w * (1 - 2 * x₁))
    (h₂ : -c + w * (goodRecord x₂ r - goodRecord x₂ r') ≤ 0) (h₂' : c ≤ w * (1 - 2 * x₂)) :
    ¬(r = .G ∧ r' = .B) := by
  rintro ⟨rfl, rfl⟩
  simp only [goodRecord_G, goodRecord_B] at h₁ h₂
  have h : w * (1 - 2 * x₁) = w * (1 - 2 * x₂) := by linarith
  exact hx (by linarith [mul_left_cancel₀ hw.ne' h])

-- For `0 < p < 1`, `0 ≤ q` and `δ > 0`, stability at rare errors follows when each move of `a` is
-- the strictly better one at every error rate below `δ` and below `1 / 4`.
theorem isESSUnderRareErrors_of_forall_lt (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    {a : ActionRule} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < δ ∧ e s < 1 / 4) →
      ∀ s r x, x ≠ a s r →
        actionValue c q e n (marginalValue b p q a) s r x <
          actionValue c q e n (marginalValue b p q a) s r (a s r)) :
    IsESSUnderRareErrors b c p q n a := by
  refine ⟨min δ (1 / 4), lt_min hδ (by norm_num), fun e he => ?_⟩
  have he' : ∀ s, 0 < e s ∧ e s < δ ∧ e s < 1 / 4 := fun s =>
    ⟨(he s).1, (he s).2.trans_le (min_le_left _ _), (he s).2.trans_le (min_le_right _ _)⟩
  exact isEvolutionarilyStable_of_forall_lt hp hp1 hq
    (fun s => ⟨(he' s).1, by linarith [(he' s).2.2]⟩) (h e he')

-- For `0 < p < 1` and `0 ≤ q`, stability at rare errors gives some `ε ∈ (0, 1/4]` such that each
-- move of `a` is at least as good as the other one at every error rate in `(0, ε)`.
theorem actionValue_le_of_isESSUnderRareErrors (hp : 0 < p) (hp1 : p < 1) (hq : 0 ≤ q)
    {a : ActionRule} (ha : IsESSUnderRareErrors b c p q n a) :
    ∃ ε > 0, ε ≤ 1 / 4 ∧ ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < ε) → ∀ s r x,
      actionValue c q e n (marginalValue b p q a) s r x ≤
        actionValue c q e n (marginalValue b p q a) s r (a s r) := by
  obtain ⟨ε, hε, hall⟩ := ha
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), min_le_right _ _, fun e he => ?_⟩
  have hlt : ∀ s, 0 < e s ∧ e s < ε := fun s => ⟨(he s).1, (he s).2.trans_le (min_le_left _ _)⟩
  have h1 : ∀ s, 0 < e s ∧ e s < 1 := fun s =>
    ⟨(he s).1, by linarith [(he s).2, min_le_right ε (1 / 4)]⟩
  exact actionValue_le_of_isEvolutionarilyStable hp hp1 hq h1 (hall e hlt)

-- The norm with Simple Standing in public, calling every observed private action good.
private def normCDDD : SocialNorm
  | .inPublic => simpleStanding
  | .inPrivate => fun _ _ => .G

-- The norm with Scoring in public and Simple Standing in private.
private def normCCCD : SocialNorm
  | .inPublic => scoring
  | .inPrivate => simpleStanding

-- The norm with Simple Standing in public and Scoring in private.
private def normCDCC : SocialNorm
  | .inPublic => simpleStanding
  | .inPrivate => scoring

end Rules

/-- **Thresholds for honest and hypocritical rules under public and private indirect reciprocity.**
Let `0 < c < b`, `0 < p < 1`, `0 < q ≤ 1` and `q̄ = p + (1 - p) q`. Read `rule x y z w` as the
action rule `xyzw`, which plays `x` against a good and `y` against a bad recipient in public and
`z` and `w` in private, and stability under a social norm `n` as `IsESSUnderRareErrors b c p q n`
(evolutionary stability at all small enough positive error rates of recorded reputations). Then
there are `16` action rules and `256` second-order social norms, and:

* `DDDD` is stable under every norm;
* if `b/c < q̄/q` and `b/c < q̄/p`, then under every norm `DDDD` is the only stable rule;
* if `b/c > q̄/p`, then the hypocritical rule `CDDD` is stable under some norm;
* the honest rule `CDCD` is stable under `n` exactly when `b/c > q̄/q` and `n` assesses, in public
  and in private, by Simple Standing (cooperation good, defection good only against a bad
  recipient), Stern Judging (cooperation good only with a good recipient, defection good only
  against a bad one) or Shunning (only cooperation with a good recipient good), possibly a
  different one of the three in each situation;
* if `b/c > q̄/((1 - p) q)`, then `CCCD` is stable under some norm, and if `b/c > q̄/(p q)`, then
  `CDCC` is stable under some norm;
* if `q < 1`, then `q̄/q = 1 + p (1 - q)/q < 1/q`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, PLoS Comput. Biol. 11 (2015), e1004527: the counts
of rules and norms, Models and Fig. 1; the thresholds and the norms of `CDCD`, Results and
Fig. 2, and S1 Text, Section 3.4 (the action rules `α`, `β`, `γ` and `ϵ` with their norms) and
Section 4.2, eq. (4.4) and Table H (the reduced model's thresholds, and `DDDD` alone below both
`q̄/q` and `q̄/p`); `DDDD` stable under every norm, Results and S1 Text, Section 3.1; `q̄/q` below
the earlier threshold `1/q`, Results. Derived here: the identity `q̄/q = 1 + p (1 - q)/q`; the
rules whose good reputation is worth less than a bad one, which the source treats by swapping
good and bad (S1 Text, Section 3.1); and the proofs, through `mutantPayoff_sub_mutantPayoff`, at
small positive error rates, where the source takes the limit of its conditions. -/
theorem honest_and_hypocritical_rules_ess {b c p q : ℝ} (hc : 0 < c) (hcb : c < b) (hp : 0 < p)
    (hp1 : p < 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    Fintype.card ActionRule = 16 ∧ Fintype.card SocialNorm = 256 ∧
      (∀ n, IsESSUnderRareErrors b c p q n (rule .D .D .D .D)) ∧
      (b / c < meanObs p q / q → b / c < meanObs p q / p →
        ∀ n a, IsESSUnderRareErrors b c p q n a → a = rule .D .D .D .D) ∧
      (meanObs p q / p < b / c → ∃ n, IsESSUnderRareErrors b c p q n (rule .C .D .D .D)) ∧
      (∀ n, IsESSUnderRareErrors b c p q n (rule .C .D .C .D) ↔
        meanObs p q / q < b / c ∧
          ∀ s, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning) ∧
      (meanObs p q / ((1 - p) * q) < b / c →
        ∃ n, IsESSUnderRareErrors b c p q n (rule .C .C .C .D)) ∧
      (meanObs p q / (p * q) < b / c →
        ∃ n, IsESSUnderRareErrors b c p q n (rule .C .D .C .C)) ∧
      (q < 1 → meanObs p q / q = 1 + p * (1 - q) / q ∧ meanObs p q / q < 1 / q) := by
  have hm : 0 < meanObs p q := meanObs_pos hp hp1 hq.le
  have hb : 0 < b := hc.trans hcb
  have hp1' : 0 < 1 - p := by linarith
  have hcm : 0 < c * meanObs p q := mul_pos hc hm
  refine ⟨card_actionRule, card_socialNorm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `DDDD`: a good reputation is worth nothing, so cooperating only costs.
    intro n
    refine isESSUnderRareErrors_of_forall_lt hp hp1 hq.le one_pos fun e _ => ?_
    apply forall_lt_of_signs
    intro s r
    have hv : marginalValue b p q (rule .D .D .D .D) = 0 := by simp [marginalValue_rule]
    rw [actionValue_C_sub_D, hv]
    cases s <;> cases r <;> simp <;> linarith
  · -- Only `DDDD`: a cooperative move would need `b/c ≥ q̄/q`, or `b/c ≥ q̄/p` in public.
    intro hrq hrp n a ha
    have hbq : b * q < meanObs p q * c := (div_lt_div_iff₀ hc hq).1 hrq
    have hbp : b * p < meanObs p q * c := (div_lt_div_iff₀ hc hp).1 hrp
    obtain ⟨ε, hε, hε4, hall⟩ := actionValue_le_of_isESSUnderRareErrors hp hp1 hq.le ha
    have hw := hall (fun _ => ε / 2) (fun _ => ⟨half_pos hε, half_lt_self hε⟩)
    have he1 : ∀ s : Situation, 0 < (fun _ => ε / 2 : Situation → ℝ) s ∧
        (fun _ => ε / 2 : Situation → ℝ) s < 1 := fun _ =>
      ⟨half_pos hε, (by linarith : ε / 2 < 1)⟩
    -- cooperating where `a` does loses nothing, so `c ≤ obs q s · |v|`
    have key : ∀ s r, a s r = .C → c ≤ obs q s * |marginalValue b p q a| := by
      intro s r har
      have h1 := hw s r .D
      rw [har] at h1
      have h2 := actionValue_C_sub_D c q (fun _ => ε / 2) n (marginalValue b p q a) s r
      have hρ := abs_goodRecord_sub_le (he1 s) (n s r .C) (n s r .D)
      have hobs : 0 ≤ obs q s := by cases s <;> simp [hq.le]
      have h3 : marginalValue b p q a * (goodRecord (ε / 2) (n s r .C) -
          goodRecord (ε / 2) (n s r .D)) ≤ |marginalValue b p q a| :=
        calc marginalValue b p q a * (goodRecord (ε / 2) (n s r .C) -
              goodRecord (ε / 2) (n s r .D))
            ≤ |marginalValue b p q a * (goodRecord (ε / 2) (n s r .C) -
              goodRecord (ε / 2) (n s r .D))| := le_abs_self _
          _ = |marginalValue b p q a| *
              |goodRecord (ε / 2) (n s r .C) - goodRecord (ε / 2) (n s r .D)| := abs_mul _ _
          _ ≤ |marginalValue b p q a| * 1 := by gcongr
          _ = |marginalValue b p q a| := mul_one _
      have h4 := mul_le_mul_of_nonneg_left h3 hobs
      nlinarith
    have hpriv : ∀ r, a .inPrivate r = .D := by
      intro r
      by_contra hr
      have har : a .inPrivate r = .C := by cases h : a .inPrivate r <;> simp_all
      have h1 := key .inPrivate r har
      have h2 := abs_marginalValue_le hb.le hp.le hp1.le hm a
      rw [le_div_iff₀ hm] at h2
      simp only [obs_inPrivate] at h1
      nlinarith [abs_nonneg (marginalValue b p q a)]
    have hpub : ∀ r, a .inPublic r = .D := by
      intro r
      by_contra hr
      have har : a .inPublic r = .C := by cases h : a .inPublic r <;> simp_all
      have h1 := key .inPublic r har
      have h2 := abs_marginalValue_le_of_private hb.le hp.le hm (hpriv .G) (hpriv .B)
      simp only [obs_inPublic, one_mul] at h1
      rw [le_div_iff₀ hm] at h2
      nlinarith
    funext s r
    cases s <;> cases r <;> simp [hpriv, hpub]
  · -- `CDDD` under Simple Standing in public, with every observed private action good.
    intro hr
    have hK : c * meanObs p q < b * p := by
      have := (div_lt_div_iff₀ hp hc).1 hr
      linarith
    refine ⟨normCDDD, isESSUnderRareErrors_of_forall_lt hp hp1 hq.le
      (δ := (b * p - c * meanObs p q) / (2 * (b * p))) (div_pos (by linarith) (by positivity))
      fun e he => ?_⟩
    have hv : marginalValue b p q (rule .C .D .D .D) = b * p / meanObs p q := by
      simp [marginalValue_rule]
    have h1 := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
    have h2 : c < marginalValue b p q (rule .C .D .D .D) * (1 - 2 * e .inPublic) := by
      rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
      linarith
    apply forall_lt_of_signs
    intro s r
    rw [actionValue_C_sub_D]
    cases s <;> cases r <;> simp [normCDDD, simpleStanding] <;> linarith
  · -- `CDCD` exactly under the combinations of Simple Standing, Stern Judging and Shunning.
    intro n
    have hv : marginalValue b p q (rule .C .D .C .D) = b / meanObs p q := by
      simp [marginalValue_rule]
    have hvpos : 0 < marginalValue b p q (rule .C .D .C .D) := by
      rw [hv]
      positivity
    constructor
    · intro ha
      obtain ⟨ε, hε, hε4, hall⟩ := actionValue_le_of_isESSUnderRareErrors hp hp1 hq.le ha
      have hw₁ := hall (fun _ => ε / 2) (fun _ => ⟨half_pos hε, half_lt_self hε⟩)
      have hw₂ := hall (fun _ => ε / 4) (fun _ => ⟨by positivity, by linarith⟩)
      have hx₁ : 0 < ε / 2 ∧ ε / 2 < 1 / 2 := ⟨half_pos hε, by linarith⟩
      have hx₂ : 0 < ε / 4 ∧ ε / 4 < 1 / 2 := ⟨by positivity, by linarith⟩
      have hne : ε / 2 ≠ ε / 4 := by intro h; linarith
      -- the four moves, at both error rates
      have g₁ := hw₁ .inPublic .G .D
      have g₂ := hw₂ .inPublic .G .D
      have g₃ := hw₁ .inPrivate .G .D
      have g₄ := hw₂ .inPrivate .G .D
      have d₁ := hw₁ .inPublic .B .C
      have d₂ := hw₂ .inPublic .B .C
      have d₃ := hw₁ .inPrivate .B .C
      have d₄ := hw₂ .inPrivate .B .C
      simp only [rule_inPublic_G, rule_inPrivate_G] at g₁ g₂ g₃ g₄
      simp only [rule_inPublic_B, rule_inPrivate_B] at d₁ d₂ d₃ d₄
      rw [← sub_nonneg, actionValue_C_sub_D] at g₁ g₂ g₃ g₄
      rw [← sub_nonpos, actionValue_C_sub_D] at d₁ d₂ d₃ d₄
      simp only [obs_inPublic, obs_inPrivate, one_mul] at g₁ g₂ g₃ g₄ d₁ d₂ d₃ d₄
      have hqv : 0 < q * marginalValue b p q (rule .C .D .C .D) := mul_pos hq hvpos
      obtain ⟨hG₁, hB₁, k₁⟩ := eq_G_and_eq_B_of_nonneg hc hvpos hx₁ g₁
      obtain ⟨-, -, k₂⟩ := eq_G_and_eq_B_of_nonneg hc hvpos hx₂ g₂
      obtain ⟨hG₃, hB₃, k₃⟩ := eq_G_and_eq_B_of_nonneg hc hqv hx₁ g₃
      obtain ⟨-, -, k₄⟩ := eq_G_and_eq_B_of_nonneg hc hqv hx₂ g₄
      have n₁ := not_eq_G_and_eq_B hvpos hne d₁ k₁ d₂ k₂
      have n₃ := not_eq_G_and_eq_B hqv hne d₃ k₃ d₄ k₄
      refine ⟨?_, fun s => ?_⟩
      · -- `c ≤ q v (1 - ε)` with `v = b / q̄` gives `q̄ / q < b / c`
        rw [div_lt_div_iff₀ hq hc]
        rw [hv] at k₃
        have : c < q * (b / meanObs p q) := by nlinarith
        rw [mul_div_assoc', lt_div_iff₀ hm] at this
        linarith
      · rw [honest_assessment_iff]
        cases s
        · exact ⟨hG₁, hB₁, n₁⟩
        · exact ⟨hG₃, hB₃, n₃⟩
    · rintro ⟨hr, hn⟩
      have hK : c * meanObs p q < q * b := by
        have := (div_lt_div_iff₀ hq hc).1 hr
        linarith
      have hcol : ∀ s, n s .G .C = .G ∧ n s .G .D = .B ∧ ¬(n s .B .C = .G ∧ n s .B .D = .B) :=
        fun s => (honest_assessment_iff (n s)).1 (hn s)
      refine isESSUnderRareErrors_of_forall_lt hp hp1 hq.le
        (δ := (q * b - c * meanObs p q) / (2 * (q * b))) (div_pos (by linarith) (by positivity))
        fun e he => ?_
      have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
      have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
      have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
      have he₂ : 0 < 1 - 2 * e .inPrivate := by linarith [(he .inPrivate).2.2]
      have k₁ : c < marginalValue b p q (rule .C .D .C .D) * (1 - 2 * e .inPublic) := by
        rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
        nlinarith
      have k₂ : c < q * marginalValue b p q (rule .C .D .C .D) * (1 - 2 * e .inPrivate) := by
        rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
        linarith
      -- a bad recipient's column is not `G`-`B`, so cooperating with one gains nothing
      have bad : ∀ s, goodRecord (e s) (n s .B .C) - goodRecord (e s) (n s .B .D) ≤ 0 := by
        intro s
        have hes := (he s).2.2
        have hcs := (hcol s).2.2
        cases hC : n s .B .C <;> cases hD : n s .B .D <;> simp [hC, hD] at hcs ⊢
        linarith
      apply forall_lt_of_signs
      intro s r
      rw [actionValue_C_sub_D]
      cases s <;> cases r
      · simp only [rule_inPublic_G, (hcol .inPublic).1, (hcol .inPublic).2.1]
        simp only [obs_inPublic, goodRecord_G, goodRecord_B]
        refine ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
      · have := bad .inPublic
        simp only [rule_inPublic_B, obs_inPublic, one_mul]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        nlinarith
      · simp only [rule_inPrivate_G, (hcol .inPrivate).1, (hcol .inPrivate).2.1]
        simp only [obs_inPrivate, goodRecord_G, goodRecord_B]
        refine ⟨fun _ => by linarith, fun h => absurd h (by decide)⟩
      · have := bad .inPrivate
        simp only [rule_inPrivate_B, obs_inPrivate]
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        nlinarith
  · -- `CCCD` under Scoring in public and Simple Standing in private.
    intro hr
    have hK : c * meanObs p q < (1 - p) * q * b := by
      have := (div_lt_div_iff₀ (mul_pos hp1' hq) hc).1 hr
      linarith
    refine ⟨normCCCD, isESSUnderRareErrors_of_forall_lt hp hp1 hq.le
      (δ := ((1 - p) * q * b - c * meanObs p q) / (2 * ((1 - p) * q * b)))
      (div_pos (by linarith) (by positivity)) fun e he => ?_⟩
    have hv : marginalValue b p q (rule .C .C .C .D) = b * (1 - p) / meanObs p q := by
      simp [marginalValue_rule]
    have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
    have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
    have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
    have k₁ : c < marginalValue b p q (rule .C .C .C .D) * (1 - 2 * e .inPublic) := by
      rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
      nlinarith
    have k₂ : c < q * marginalValue b p q (rule .C .C .C .D) * (1 - 2 * e .inPrivate) := by
      rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
      linarith
    apply forall_lt_of_signs
    intro s r
    rw [actionValue_C_sub_D]
    cases s <;> cases r <;> simp [normCCCD, scoring, simpleStanding] <;> linarith
  · -- `CDCC` under Simple Standing in public and Scoring in private.
    intro hr
    have hK : c * meanObs p q < p * q * b := by
      have := (div_lt_div_iff₀ (mul_pos hp hq) hc).1 hr
      linarith
    refine ⟨normCDCC, isESSUnderRareErrors_of_forall_lt hp hp1 hq.le
      (δ := (p * q * b - c * meanObs p q) / (2 * (p * q * b)))
      (div_pos (by linarith) (by positivity)) fun e he => ?_⟩
    have hv : marginalValue b p q (rule .C .D .C .C) = b * p / meanObs p q := by
      simp [marginalValue_rule]
    have hpub := lt_mul_one_sub_two_mul hcm hK (he .inPublic).2.1
    have hprv := lt_mul_one_sub_two_mul hcm hK (he .inPrivate).2.1
    have he₁ : 0 < 1 - 2 * e .inPublic := by linarith [(he .inPublic).2.2]
    have k₁ : c < marginalValue b p q (rule .C .D .C .C) * (1 - 2 * e .inPublic) := by
      rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hm]
      nlinarith
    have k₂ : c < q * marginalValue b p q (rule .C .D .C .C) * (1 - 2 * e .inPrivate) := by
      rw [hv, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ hm]
      linarith
    apply forall_lt_of_signs
    intro s r
    rw [actionValue_C_sub_D]
    cases s <;> cases r <;> simp [normCDCC, scoring, simpleStanding] <;> linarith
  · -- The arithmetic of the threshold `q̄/q`.
    intro hq1'
    constructor
    · unfold meanObs
      field_simp
      ring
    · rw [div_lt_div_iff_of_pos_right hq]
      unfold meanObs
      nlinarith

end Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
