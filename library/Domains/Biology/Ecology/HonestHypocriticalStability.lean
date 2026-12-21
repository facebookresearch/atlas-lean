/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.IndirectReciprocityPublicPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Evolutionary stability of honest and hypocritical action rules

Indirect reciprocity with public and private interactions, over the model of
`Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`. Donors follow one of 16 action rules;
reputations are assigned by one of 256 second-order social norms. A rule is a strict
evolutionarily stable strategy (ESS) when, at all small positive error rates, it is the unique
best response to itself among all rules, with the payoffs `mutantPayoff` of that model.
-/

@[expose] public section

namespace WantedExt.Biology.HonestHypocriticalStabilityWanted

open Domains.Biology.Ecology.IndirectReciprocityPublicPrivate

/-- **Strict evolutionary stability at rare errors.** For the benefit `b` and cost `c` of
cooperation, the frequency `p` of public interactions, the observation probability `q` of private
ones, the social norm `n` and the action rule `a`, `IsStrictESSUnderRareErrors b c p q n a` holds
when there is `ε > 0` such that, for all error rates `e` with `0 < e s < ε` in both situations,
`a` is the unique best response to itself: every other action rule `t` has
`mutantPayoff b c p q e n t a < mutantPayoff b c p q e n a a`. -/
def IsStrictESSUnderRareErrors (b c p q : ℝ) (n : SocialNorm) (a : ActionRule) : Prop :=
  ∃ ε > 0, ∀ e : Situation → ℝ, (∀ s, 0 < e s ∧ e s < ε) →
    ∀ t : ActionRule, t ≠ a → mutantPayoff b c p q e n t a < mutantPayoff b c p q e n a a

/-- **Evolutionary stability of honest and hypocritical action rules.** Across all 256 norms:
unconditional defection `DDDD` is an ESS under every norm; it is the only ESS when `b / c` is
below both `q̄ / q` and `q̄ / p`; above `q̄ / p` the hypocritical rule `CDDD` is an ESS under
suitable norms; the honest rule `CDCD` is an ESS exactly when `b / c > q̄ / q` and each situation
is assessed by Simple Standing, Stern Judging or Shunning (9 such norms); above
`q̄ / ((1 - p) * q)` the rule `CCCD`, and above `q̄ / (p * q)` the rule `CDCC`, are ESS under
suitable norms. Moreover `q̄ / q = 1 + p * (1 - q) / q < 1 / q`.

The model is `Domains.Biology.Ecology.IndirectReciprocityPublicPrivate`: donor cooperation costs
`c` and confers benefit `b`; interactions are public with probability `p` (always observed) and
private otherwise (observed with probability `q`); `q̄ = meanObs p q`; the rules `XYZW` are
`rule X Y Z W`, giving the action toward good and bad recipients in public, then in private.
An ESS is the strict notion `IsStrictESSUnderRareErrors`, the unique best response at all small
positive error rates, with payoffs `mutantPayoff`.

Source: H. Ohtsuki, Y. Iwasa and M. A. Nowak, "Reputation effects in public and
private interactions", PLoS Computational Biology 11 (2015), e1004527,
Introduction, Models and Results, and S1 Text, Sections 1.1, 2.3, 3.4 and 4.1,
https://doi.org/10.1371/journal.pcbi.1004527. -/
theorem honest_hypocritical_stability (b c p q : ℝ) (hc : 0 < c)
    (hbc : c < b) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1) :
    let qb := meanObs p q
    (∀ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .D .D .D .D)) ∧
      ((b / c < qb / q ∧ b / c < qb / p) →
        ∀ n : SocialNorm, ∀ a : ActionRule,
          IsStrictESSUnderRareErrors b c p q n a → a = rule .D .D .D .D) ∧
      ((qb / p < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .D .D)) ∧
      (∀ n : SocialNorm,
        IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .D) ↔
          (qb / q < b / c ∧
            ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning)) ∧
      (Fintype.card
            {n : SocialNorm //
              ∀ s : Situation, n s = simpleStanding ∨ n s = sternJudging ∨ n s = shunning} =
          9) ∧
      ((qb / ((1 - p) * q) < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .C .C .D)) ∧
      ((qb / (p * q) < b / c) →
        ∃ n : SocialNorm, IsStrictESSUnderRareErrors b c p q n (rule .C .D .C .C)) ∧
      (qb / q = 1 + p * (1 - q) / q ∧ qb / q < 1 / q) ∧
      (Fintype.card ActionRule = 16 ∧ Fintype.card SocialNorm = 256) := by
  have strict_iff (n : SocialNorm) (a : ActionRule) :
      IsStrictESSUnderRareErrors b c p q n a ↔ IsESSUnderRareErrors b c p q n a := by
    constructor
    · rintro ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun e he t ht => Or.inl (h e he t ht)⟩
    intro ha
    obtain ⟨ε, hε, hε4, best⟩ := actionValue_le_of_isESSUnderRareErrors hp.1 hp.2 hq.1.le ha
    refine ⟨ε / 2, half_pos hε, fun e he t ht => ?_⟩
    have he1 : ∀ s, 0 < e s ∧ e s < 1 := fun s => ⟨(he s).1, by linarith [(he s).2]⟩
    refine mutantPayoff_lt_of_forall_lt hp.1 hp.2 hq.1.le he1 ?_ ht
    intro s r x hx
    -- The resident's advantage is affine in the error rate, with only the cost
    -- difference left when records are uninformative (error rate one half).
    let w := obs q s * marginalValue b p q a
    let k := w * (goodRecord 0 (n s r (a s r)) - goodRecord 0 (n s r x))
    have gap (f : Situation → ℝ) :
        actionValue c q f n (marginalValue b p q a) s r (a s r) -
          actionValue c q f n (marginalValue b p q a) s r x =
        c * (coop x - coop (a s r)) + k * (1 - 2 * f s) := by
      unfold actionValue k w
      cases n s r (a s r) <;> cases n s r x <;> simp only [goodRecord_G, goodRecord_B] <;> ring
    -- A tie between two nonnegative values of this affine gap forces zero slope.
    have lo := sub_nonneg.mpr (best (fun i => e i / 2)
      (fun i => ⟨half_pos (he i).1, by linarith [(he i).2]⟩) s r x)
    have hi := sub_nonneg.mpr (best (fun i => 2 * e i)
      (fun i => ⟨by linarith [(he i).1], by linarith [(he i).2]⟩) s r x)
    rw [gap] at lo hi
    rw [← sub_pos, gap]
    by_contra! h
    have hk : k * e s = 0 := by linarith only [lo, hi, h]
    have hk0 := (mul_eq_zero.mp hk).resolve_right (he s).1.ne'
    rw [hk0, zero_mul, add_zero] at lo h
    have hd := (mul_eq_zero.mp (le_antisymm h lo)).resolve_left hc.ne'
    cases x <;> cases ha' : a s r <;> simp [ha'] at hx hd
  obtain ⟨hr, hn, hd, honly, hh, ha, h₁, h₂, hq'⟩ :=
    honest_and_hypocritical_rules_ess hc hbc hp.1 hp.2 hq.1 hq.2.le
  simp only [strict_iff]
  refine ⟨hd, fun h => honly h.1 h.2, hh, ha, ?_, h₁, h₂, hq' hq.2, hr, hn⟩
  -- Choose one of the three assessments independently in each situation.
  let P := fun m : AssessmentRule => m = simpleStanding ∨ m = sternJudging ∨ m = shunning
  have hthree : Fintype.card {m : AssessmentRule // P m} = 3 := by decide
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ : Situation => P)),
    Fintype.card_fun, hthree, card_situation]
  rfl

end WantedExt.Biology.HonestHypocriticalStabilityWanted
