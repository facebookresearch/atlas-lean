/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.BehavioralNash
public import MathlibExt.GameTheory.ExtensiveFormGame.LeafProbability
import Mathlib.Tactic

/-!
# A bluffing game with two cards: value $ab/(2a + b)$ and only equilibrium for $a, b > 0$

Each of two players stakes $a$; the first player receives a high or a low card, which the second
player does not see, and may bet $b$ more; the second player may then call or fold. How often
should the first player bluff with the low card, how often should the second player call, and
what is the game worth to the first player?

* `bluffingGame`: the game as a tree of chance, decision and terminal nodes, an `ExtensiveFormGame`.
* `firstStrategy`: for $a, b \ge 0$, bet with the high card, and bluff with the low card with
  probability $b/(2a + b)$.
* `secondStrategy`: for $a, b \ge 0$, call with probability $2a/(2a + b)$.
* `bluffingGame_guarantees`: for $a, b > 0$, the first strategy earns exactly $ab/(2a + b)$ against
  every behavior strategy of the second player, and the second strategy holds every behavior
  strategy of the first player to at most $ab/(2a + b)$.
* `expectedPayoff_bluffingGame_one`: for all real $a$ and $b$ the game is zero-sum.
* `isBehavioralNash_bluffingGame_iff`: for $a, b > 0$ a profile of behavior strategies is a Nash
  equilibrium exactly when it plays these probabilities.
* `isBehavioralNash_bluffingGame`: for $a, b > 0$ the two strategies form a Nash equilibrium, with
  payoff $ab/(2a + b)$ for the first player.

**Reading.** For $a, b > 0$ the value of the game for the first player is $ab/(2a + b)$: it can
secure this amount and cannot secure more. It bluffs with the low card just often enough, with
probability $b/(2a + b)$, that calling and folding give the second player the same payoff, and the
second player calls with probability $2a/(2a + b)$. With a bet of the size of the pot, $b = 2a$, the
first player bluffs half of the time with the low card, the second player calls half of the time,
and the first player expects to win $a/2$.

Nothing is claimed about games with more cards or more rounds of betting.

## References

* J. von Neumann and O. Morgenstern, *Theory of Games and Economic Behavior*, Princeton University
  Press (1944).
* R. Bellman and D. Blackwell, *Some two-person games involving bluffing*, Proceedings of the
  National Academy of Sciences 35 (1949).
* B. Chen and J. Ankenman, *The Mathematics of Poker*, ConJelCo (2006).
-/

@[expose] public section

namespace MathlibExt.GameTheory.BluffingGame

open Finset
open MathlibExt.GameTheory.ExtensiveFormGame (BehaviorStrategy IsBehavioralNash reach
  behaviorDistribution_apply)

/-- **The bluffing game with stake $a$ and bet $b$: chance deals the first player a high or a low
card, the first player bets or checks, and after a bet the second player, who does not see the card,
calls or folds.** For real numbers $a$ and $b$ this is the game tree with two players. Its root is a
chance node with two children, the high card and the low card, each with probability $1/2$. The
first player then decides at its information set, which is its card (true for the high card); the
action true is a bet and false a check. After a check the leaf gives the first player $a$ with the
high card and $-a$ with the low card. After a bet the second player decides at its one information
set; the action true is a call and false a fold. After a fold the leaf gives the first player $a$;
after a call it gives $a + b$ with the high card and $-(a + b)$ with the low card. At every leaf the
second player gets the opposite. For $a, b > 0$ the tree stands for the game in which each player
stakes $a$ and the bet is $b$.

Source: bluffing in simplified poker is the subject of J. von Neumann and O. Morgenstern, *Theory of
Games and Economic Behavior*, Princeton University Press (1944); this game is written here on the
game tree, with chance, decision and terminal nodes. -/
noncomputable def bluffingGame (a b : ℝ) :
    ExtensiveFormGame (Fin 2) ![Bool, Unit] (fun _ _ => Bool) :=
  .chance (PMF.ofFintype (fun _ : Fin 2 => 2⁻¹) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))) fun d =>
    let s : ℝ := if d = 0 then 1 else -1
    .decision 0 (decide (d = 0)) fun bet =>
      if bet then
        .decision 1 () fun call =>
          if call then .terminal ![s * (a + b), -(s * (a + b))] else .terminal ![a, -a]
      else .terminal ![s * a, -(s * a)]

/-- **The first player's behavior strategy in the bluffing game, for $a, b \ge 0$: bet with the high
card, and bluff with the low card with probability $b/(2a + b)$.** At its information set of the
high card the action true (bet) has probability $1$; at that of the low card it has probability
$b/(2a + b)$, which is $0$ for $a = b = 0$, and the action false (check) has the rest.

Source: in substance the bluffing frequency of B. Chen and J. Ankenman, *The Mathematics of Poker*,
ConJelCo (2006); written here as a behavior strategy. -/
noncomputable def firstStrategy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Bool → PMF Bool := fun high =>
  let p : ℝ := if high then 1 else b / (2 * a + b)
  PMF.ofFintype (fun c => if c then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      cases high
      · simp only [p, Bool.false_eq_true, ite_false]
        rcases eq_or_lt_of_le (add_nonneg (mul_nonneg zero_le_two ha) hb) with h | h
        · rw [← h, div_zero]; norm_num
        · exact ⟨div_nonneg hb h.le, (div_le_one h).2 (by linarith)⟩
      · simp [p]
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

/-- **The second player's behavior strategy in the bluffing game, for $a, b \ge 0$: after a bet,
call with probability $2a/(2a + b)$.** At its one information set the action true (call) has
probability $2a/(2a + b)$, which is $0$ for $a = b = 0$, and the action false (fold) has the rest.

Source: in substance the calling frequency of B. Chen and J. Ankenman, *The Mathematics of Poker*,
ConJelCo (2006); written here as a behavior strategy. -/
noncomputable def secondStrategy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Unit → PMF Bool := fun _ =>
  let p : ℝ := 2 * a / (2 * a + b)
  PMF.ofFintype (fun c => if c then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    have hp : 0 ≤ p ∧ p ≤ 1 := by
      simp only [p]
      rcases eq_or_lt_of_le (add_nonneg (mul_nonneg zero_le_two ha) hb) with h | h
      · rw [← h, div_zero]; norm_num
      · exact ⟨div_nonneg (by linarith) h.le, (div_le_one h).2 (by linarith)⟩
    rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true,
      ← ENNReal.ofReal_add hp.1 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

-- The expected payoff of the first player: with $x$ and $z$ its probabilities of betting with
-- the high and the low card and $y$ the second player's probability of calling, it is
-- $(x y b + z (2 a - y (2 a + b))) / 2$.
private lemma expectedPayoff_eq (a b : ℝ)
    (σ : ∀ k : Fin 2, BehaviorStrategy (fun (j : Fin 2) (_ : ![Bool, Unit] j) => Bool) k) :
    (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution σ) 0 =
      ((σ 0 true true).toReal * (σ 1 () true).toReal * b +
        (σ 0 false true).toReal * (2 * a - (σ 1 () true).toReal * (2 * a + b))) / 2 := by
  have hf : ∀ p : PMF Bool, (p false).toReal = 1 - (p true).toReal := fun p => by
    have h := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
    linarith
  simp only [ExtensiveFormGame.expectedPayoff, behaviorDistribution_apply]
  erw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_two]
  erw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  erw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  erw [Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit),
    Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit),
    Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit)]
  have e0 : σ 0 (decide ((0 : Fin 2) = 0)) = σ 0 true := rfl
  have e1 : σ 0 (decide ((1 : Fin 2) = 0)) = σ 0 false := rfl
  simp [reach, ExtensiveFormGame.leafPayoff, bluffingGame, PMF.ofFintype_apply, ENNReal.toReal_mul,
    e0, e1, hf]
  ring

-- The expected payoff of the second player is the opposite.
private lemma expectedPayoff_one_eq (a b : ℝ)
    (σ : ∀ k : Fin 2, BehaviorStrategy (fun (j : Fin 2) (_ : ![Bool, Unit] j) => Bool) k) :
    (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution σ) 1 =
      -(((σ 0 true true).toReal * (σ 1 () true).toReal * b +
        (σ 0 false true).toReal * (2 * a - (σ 1 () true).toReal * (2 * a + b))) / 2) := by
  have hf : ∀ p : PMF Bool, (p false).toReal = 1 - (p true).toReal := fun p => by
    have h := p.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool] at h
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h'
    linarith
  simp only [ExtensiveFormGame.expectedPayoff, behaviorDistribution_apply]
  erw [Fintype.sum_sigma]
  simp only [Fin.sum_univ_two]
  erw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  erw [Fintype.sum_sigma, Fintype.sum_sigma]
  simp only [Fintype.sum_bool]
  erw [Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit),
    Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit),
    Fintype.sum_unique (ι := PUnit), Fintype.sum_unique (ι := PUnit)]
  have e0 : σ 0 (decide ((0 : Fin 2) = 0)) = σ 0 true := rfl
  have e1 : σ 0 (decide ((1 : Fin 2) = 0)) = σ 0 false := rfl
  simp [reach, ExtensiveFormGame.leafPayoff, bluffingGame, PMF.ofFintype_apply, ENNReal.toReal_mul,
    e0, e1, hf]
  ring

-- The same for the profile of two strategies.
private lemma expectedPayoff_cons (a b : ℝ) (σ₀ : Bool → PMF Bool) (σ₁ : Unit → PMF Bool) :
    (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Fin.cons σ₀ (Fin.cons σ₁ finZeroElim))) 0 =
      ((σ₀ true true).toReal * (σ₁ () true).toReal * b +
        (σ₀ false true).toReal * (2 * a - (σ₁ () true).toReal * (2 * a + b))) / 2 :=
  expectedPayoff_eq a b _

/-! ### Documented results -/

/-- **In the bluffing game with stake $a > 0$ and bet $b > 0$, the first player's strategy that bets
with the high card and bluffs with probability $b/(2a + b)$ earns exactly $ab/(2a + b)$ against
every behavior strategy of the second player, and the second player's strategy that calls with
probability $2a/(2a + b)$ holds every behavior strategy of the first player to at most
$ab/(2a + b)$.** Let $a > 0$ be the stake of each of two players and $b > 0$ the bet. Chance deals
the first player a high or a low card, each with probability $1/2$; the first player sees its card,
the second player does not. The first player bets $b$ or checks. After a check the card is shown,
and the first player wins $a$ with the high card and loses $a$ with the low card. After a bet the
second player, who sees the bet but not the card, calls or folds; after a fold the first player wins
$a$, and after a call it wins $a + b$ with the high card and loses $a + b$ with the low card. The
second player wins what the first loses. A behavior strategy of the first player gives, for each
card, a probability of betting; one of the second player gives a probability of calling. The first
player's strategy bets with the high card, and with the low card with probability $b/(2a + b)$. The
second player's strategy calls with probability $2a/(2a + b)$. Then the expected payoff of the first
player is $ab/(2a + b)$ when it plays its strategy, whatever the second player plays, and at most
$ab/(2a + b)$ when the second player plays its strategy, whatever the first player plays.

Source: in substance, the two frequencies and the value $ab/(2a + b)$ are those of B. Chen and J.
Ankenman, *The Mathematics of Poker*, ConJelCo (2006). Derived here: the two statements on the game
tree, with their proofs. -/
theorem bluffingGame_guarantees {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∀ σ₁ : Unit → PMF Bool,
      (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Fin.cons (firstStrategy a b ha.le hb.le) (Fin.cons σ₁ finZeroElim))) 0 =
        a * b / (2 * a + b)) ∧
    ∀ σ₀ : Bool → PMF Bool,
      (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Fin.cons σ₀ (Fin.cons (secondStrategy a b ha.le hb.le) finZeroElim))) 0 ≤
        a * b / (2 * a + b) := by
  have hd : 0 < 2 * a + b := by linarith
  refine ⟨fun σ₁ => ?_, fun σ₀ => ?_⟩
  · rw [expectedPayoff_cons]
    have h1 : (firstStrategy a b ha.le hb.le true true).toReal = 1 := by
      simp [firstStrategy, PMF.ofFintype_apply]
    have h2 : (firstStrategy a b ha.le hb.le false true).toReal = b / (2 * a + b) := by
      simp [firstStrategy, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg hb.le hd.le)]
    rw [h1, h2]
    field_simp
    ring
  · rw [expectedPayoff_cons]
    have h3 : (secondStrategy a b ha.le hb.le () true).toReal = 2 * a / (2 * a + b) := by
      simp [secondStrategy, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) hd.le)]
    rw [h3]
    have hx : (σ₀ true true).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (σ₀ true).coe_le_one true)
    have hK : 2 * a - 2 * a / (2 * a + b) * (2 * a + b) = 0 := by field_simp; ring
    rw [hK, mul_zero, add_zero]
    have hab : 0 ≤ a * b / (2 * a + b) := div_nonneg (mul_nonneg ha.le hb.le) hd.le
    have : (σ₀ true true).toReal * (2 * a / (2 * a + b)) * b / 2 =
        (σ₀ true true).toReal * (a * b / (2 * a + b)) := by ring
    rw [this]
    nlinarith

/-- **The bluffing game is zero-sum: for all real stake and bet and every profile of behavior
strategies, the expected payoff of the second player is the opposite of that of the first.** For
real numbers $a$ and $b$, consider the game tree of the bluffing game with stake $a$ and bet $b$,
whose leaves give the second player the opposite of the first player's payoff. Then for every pair
of behavior strategies the two expected payoffs add up to $0$.

Source: derived here. -/
theorem expectedPayoff_bluffingGame_one (a b : ℝ)
    (σ : ∀ k : Fin 2, BehaviorStrategy (fun (j : Fin 2) (_ : ![Bool, Unit] j) => Bool) k) :
    (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution σ) 1 =
      -(bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution σ) 0 := by
  rw [expectedPayoff_one_eq, expectedPayoff_eq]

/-- **In the bluffing game with stake $a > 0$ and bet $b > 0$, a profile of behavior strategies is a
Nash equilibrium exactly when the first player bets with the high card, bluffs with the low card
with probability $b/(2a + b)$, and the second player calls with probability $2a/(2a + b)$.** Let
$a > 0$ be the stake of each of two players and $b > 0$ the bet. Chance deals the first player a
high or a low card, each with probability $1/2$; the first player sees its card, the second player
does not. The first player bets $b$ or checks. After a check the card is shown, and the first player
wins $a$ with the high card and loses $a$ with the low card. After a bet the second player, who sees
the bet but not the card, calls or folds; after a fold the first player wins $a$, and after a call
it wins $a + b$ with the high card and loses $a + b$ with the low card. The second player wins what
the first loses. A behavior strategy of the first player gives, for each card, a probability of
betting; one of the second player gives a probability of calling. A profile is a Nash equilibrium in
behavior strategies when neither player raises its expected payoff by replacing its strategy alone
by another behavior strategy. Then a profile is a Nash equilibrium exactly when the first player
bets with probability $1$ with the high card and $b/(2a + b)$ with the low card, and the second
player calls with probability $2a/(2a + b)$.

Source: in substance the two frequencies are those of B. Chen and J. Ankenman, *The Mathematics of
Poker*, ConJelCo (2006). Derived here: that they give the only equilibrium, with its proof. -/
theorem isBehavioralNash_bluffingGame_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (σ : ∀ k : Fin 2, BehaviorStrategy (fun (j : Fin 2) (_ : ![Bool, Unit] j) => Bool) k) :
    IsBehavioralNash (bluffingGame a b) σ ↔
      (σ 0 true true).toReal = 1 ∧ (σ 0 false true).toReal = b / (2 * a + b) ∧
        (σ 1 () true).toReal = 2 * a / (2 * a + b) := by
  have hd : 0 < 2 * a + b := by linarith
  have hle : ∀ p : PMF Bool, 0 ≤ (p true).toReal ∧ (p true).toReal ≤ 1 := fun p =>
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one true)⟩
  -- the payoffs after a deviation of the first player and of the second player
  have dev0 : ∀ δ : Bool → PMF Bool,
      (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Function.update σ 0 δ)) 0 =
      ((δ true true).toReal * (σ 1 () true).toReal * b +
        (δ false true).toReal * (2 * a - (σ 1 () true).toReal * (2 * a + b))) / 2 := fun δ => by
    rw [expectedPayoff_eq]
    rfl
  have dev1 : ∀ δ : Unit → PMF Bool,
      (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Function.update σ 1 δ)) 1 =
      -(((σ 0 true true).toReal * (δ () true).toReal * b +
        (σ 0 false true).toReal * (2 * a - (δ () true).toReal * (2 * a + b))) / 2) := fun δ => by
    rw [expectedPayoff_one_eq]
    rfl
  have hx := hle (σ 0 true)
  have hz := hle (σ 0 false)
  have hy := hle (σ 1 ())
  have pure_t : ((PMF.pure true : PMF Bool) true).toReal = 1 := by simp
  have pure_f : ((PMF.pure false : PMF Bool) true).toReal = 0 := by simp
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [expectedPayoff_eq] at h0
    rw [expectedPayoff_one_eq] at h1
    have i1 := h0 fun c => PMF.pure c
    have i2 := h0 fun _ => PMF.pure true
    have i4 := h1 fun _ => PMF.pure true
    have i5 := h1 fun _ => PMF.pure false
    erw [dev0] at i1 i2
    erw [dev1] at i4 i5
    simp only [pure_t, pure_f] at i1 i2 i4 i5
    generalize (σ 0 true true).toReal = x at *
    generalize (σ 0 false true).toReal = z at *
    generalize (σ 1 () true).toReal = y at *
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hz0, hz1⟩ := hz
    obtain ⟨hy0, hy1⟩ := hy
    rcases lt_trichotomy (2 * a - y * (2 * a + b)) 0 with hK | hK | hK
    · exfalso
      have hyp : 0 < y := by nlinarith
      have A : y * b * (1 - x) ≤ z * (2 * a - y * (2 * a + b)) := by linarith
      have B : 0 ≤ y * b * (1 - x) := mul_nonneg (mul_nonneg hyp.le hb.le) (by linarith)
      have C : z * (2 * a - y * (2 * a + b)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz0 hK.le
      have hz' : z = 0 := by
        rcases mul_eq_zero.1 (show z * (2 * a - y * (2 * a + b)) = 0 by linarith) with e | e
        · exact e
        · linarith
      have hx' : x = 1 := by
        have : y * b * (1 - x) = 0 := by linarith
        rcases mul_eq_zero.1 this with e | e
        · exact absurd e (mul_pos hyp hb).ne'
        · linarith
      subst hz' hx'
      nlinarith [mul_pos hyp hb]
    · have hyv : y = 2 * a / (2 * a + b) := by
        field_simp
        linarith
      have hyp : 0 < y := by rw [hyv]; positivity
      have hx' : x = 1 := by
        have A : y * b * (1 - x) ≤ 0 := by nlinarith
        have B : 0 ≤ y * b * (1 - x) := mul_nonneg (mul_nonneg hyp.le hb.le) (by linarith)
        rcases mul_eq_zero.1 (show y * b * (1 - x) = 0 by linarith) with e | e
        · exact absurd e (mul_pos hyp hb).ne'
        · linarith
      subst hx'
      refine ⟨rfl, ?_, hyv⟩
      have u1 : z * b ≤ b - y * b := by nlinarith
      have u2 : y * b ≤ 2 * a * z := by nlinarith
      rw [hyv] at u1 u2
      have hb' : b / (2 * a + b) * (2 * a + b) = b := by field_simp
      apply le_antisymm
      · rw [le_div_iff₀ hd]
        have : z * b * (2 * a + b) ≤ (b - 2 * a / (2 * a + b) * b) * (2 * a + b) :=
          mul_le_mul_of_nonneg_right u1 hd.le
        have e : (b - 2 * a / (2 * a + b) * b) * (2 * a + b) = b * b := by field_simp; ring
        nlinarith
      · rw [div_le_iff₀ hd]
        have : 2 * a / (2 * a + b) * b * (2 * a + b) ≤ 2 * a * z * (2 * a + b) :=
          mul_le_mul_of_nonneg_right u2 hd.le
        have e : 2 * a / (2 * a + b) * b * (2 * a + b) = 2 * a * b := by field_simp
        nlinarith
    · exfalso
      have hz' : z = 1 := by
        have A : y * b * (1 - x) + (2 * a - y * (2 * a + b)) * (1 - z) ≤ 0 := by linarith
        have B : 0 ≤ y * b * (1 - x) := mul_nonneg (mul_nonneg hy0 hb.le) (by linarith)
        have C : 0 ≤ (2 * a - y * (2 * a + b)) * (1 - z) := mul_nonneg hK.le (by linarith)
        rcases mul_eq_zero.1 (show (2 * a - y * (2 * a + b)) * (1 - z) = 0 by linarith) with e | e
        · linarith
        · linarith
      subst hz'
      nlinarith [mul_nonneg (mul_nonneg hx0 hy0) hb.le]
  · rintro ⟨e1, e2, e3⟩
    intro i δ
    fin_cases i
    · erw [dev0, expectedPayoff_eq]
      rw [e1, e3]
      have hK : 2 * a - 2 * a / (2 * a + b) * (2 * a + b) = 0 := by field_simp; ring
      rw [hK, mul_zero, mul_zero, add_zero, add_zero]
      have hδ := (hle (δ true)).2
      have hp : 0 ≤ 2 * a / (2 * a + b) * b := by positivity
      nlinarith
    · erw [dev1, expectedPayoff_one_eq]
      rw [e1, e2, e3]
      apply le_of_eq
      field_simp
      ring

/-- **In the bluffing game with stake $a > 0$ and bet $b > 0$, the first player's strategy that bets
with the high card and bluffs with probability $b/(2a + b)$ and the second player's strategy that
calls with probability $2a/(2a + b)$ form a Nash equilibrium in behavior strategies, with expected
payoff $ab/(2a + b)$ for the first player.** Let $a > 0$ be the stake of each of two players and
$b > 0$ the bet. Chance deals the first player a high or a low card, each with probability $1/2$;
the first player sees its card, the second player does not. The first player bets $b$ or checks.
After a check the card is shown, and the first player wins $a$ with the high card and loses $a$ with
the low card. After a bet the second player, who sees the bet but not the card, calls or folds;
after a fold the first player wins $a$, and after a call it wins $a + b$ with the high card and
loses $a + b$ with the low card. The second player wins what the first loses. A behavior strategy of
the first player gives, for each card, a probability of betting; one of the second player gives a
probability of calling. The first player's strategy bets with the high card, and with the low card
with probability $b/(2a + b)$. The second player's strategy calls with probability $2a/(2a + b)$.
Then neither player raises its expected payoff by replacing its strategy alone by another behavior
strategy, and the expected payoff of the first player is $ab/(2a + b)$.

Source: in substance, the two frequencies and the value $ab/(2a + b)$ are those of B. Chen and J.
Ankenman, *The Mathematics of Poker*, ConJelCo (2006). Derived here: the proof. -/
theorem isBehavioralNash_bluffingGame {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsBehavioralNash (bluffingGame a b)
        (Fin.cons (firstStrategy a b ha.le hb.le) (Fin.cons (secondStrategy a b ha.le hb.le)
          finZeroElim)) ∧
      (bluffingGame a b).expectedPayoff ((bluffingGame a b).behaviorDistribution
        (Fin.cons (firstStrategy a b ha.le hb.le) (Fin.cons (secondStrategy a b ha.le hb.le)
          finZeroElim))) 0 = a * b / (2 * a + b) := by
  have hd : 0 < 2 * a + b := by linarith
  have h1 : (firstStrategy a b ha.le hb.le true true).toReal = 1 := by
    simp [firstStrategy, PMF.ofFintype_apply]
  have h2 : (firstStrategy a b ha.le hb.le false true).toReal = b / (2 * a + b) := by
    simp [firstStrategy, PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg hb.le hd.le)]
  have h3 : (secondStrategy a b ha.le hb.le () true).toReal = 2 * a / (2 * a + b) := by
    simp [secondStrategy, PMF.ofFintype_apply,
      ENNReal.toReal_ofReal (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * a) hd.le)]
  refine ⟨(isBehavioralNash_bluffingGame_iff ha hb _).2 ⟨h1, h2, h3⟩, ?_⟩
  rw [expectedPayoff_cons, h1, h2, h3]
  field_simp
  ring

end MathlibExt.GameTheory.BluffingGame

end
