/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.StrategicGame
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# The guessing game: Nash equilibrium and levels of reasoning

$N$ players each pick a number in $[0, 100]$, and whoever is closest to $p$ times the average of
all the numbers wins. If every player reasons about the others' reasoning, where does it lead, and
what does a player choose who looks only a few steps ahead?

* `target`, `winners`, `guessingGame`: the target $p (x_1 + \dots + x_N) / N$, the players
  closest to it, and the game in which they share a prize of $1$.
* `isNash_zero`: for $N \ge 2$ players and $p < 1$, every player choosing $0$ is a Nash
  equilibrium.
* `eq_zero_of_isNash`: for $N \ge 2$ players and $0 \le p < 1$, it is the only Nash equilibrium.
* `payoff_eq_one_of_others_eq`: for $0 \le p < 1$, against other players who all choose $y > 0$,
  the number $r y$ with $r = p (N - 1) / (N - p) \le p$ wins the whole prize.
* `levels`: for $N \ge 2$ players and $0 < p < 1$, the levels $y_k = 50 r^k$ each win the whole
  prize against other players at the previous level, and tend to $0$.
* `payoff_two`: for two players and $p < 1$, the smaller number wins the whole prize.

**Reading.** With $N \ge 2$ players and $0 \le p < 1$ the only equilibrium is that every player
chooses $0$. For $0 \le p < 1$, a player who expects all the others to choose $y > 0$ does best by
choosing $r y$, which hits the target. For $N \ge 2$ and $0 < p < 1$, a player who reasons $k$
steps from others choosing $50$ thus chooses $50 r^k$, and these numbers tend to $0$. The factor
$r = p (N - 1) / (N - p)$ differs from $p$ because the player's own number is part of the average:
for $N = 10$ and $p = 2/3$ it is $9/14$, and the first level chooses $450/14 \approx 32.1$, not
$100/3$. With two players and $p < 1$, the smaller of two different numbers wins.

Nothing is claimed for $p \ge 1$, for the uniqueness of the equilibrium when $p < 0$, for mixed
strategies, or for the iterated deletion of dominated numbers.

## References

* R. Nagel, *Unraveling in guessing games: an experimental study*, American Economic Review 85
  (1995).
* D. O. Stahl and P. W. Wilson, *On players' models of other players: theory and experimental
  evidence*, Games and Economic Behavior 10 (1995).
* S. Grosskopf and R. Nagel, *The two-person beauty contest*, Games and Economic Behavior 62
  (2008).
-/

@[expose] public section

namespace MathlibExt.GameTheory.GuessingGame

open Finset Filter Topology

variable {N : ℕ} {p : ℝ}

/-- **The target of the guessing game: $p$ times the average of the numbers.** For numbers
$x_1, \dots, x_N$ and a real $p$, the value is $p (x_1 + \dots + x_N) / N$; for $N = 0$ it is $0$,
by the convention $x / 0 = 0$.

Source: in substance, the guessing game is that of R. Nagel, *Unraveling in guessing games: an
experimental study*, American Economic Review 85 (1995). Written here as notation for the game. -/
noncomputable def target (N : ℕ) (p : ℝ) (x : Fin N → ℝ) : ℝ := p * (∑ j, x j) / N

/-- **The players of the guessing game whose numbers are closest to the target.** For numbers
$x_1, \dots, x_N$ and a real $p$, the set of the players $k$ with $|x_k - t| \le |x_j - t|$ for
every player $j$, where $t = p (x_1 + \dots + x_N) / N$ is the target.

Source: in substance, the guessing game is that of R. Nagel, *Unraveling in guessing games: an
experimental study*, American Economic Review 85 (1995). Written here as notation for the game. -/
noncomputable def winners (N : ℕ) (p : ℝ) (x : Fin N → ℝ) : Finset (Fin N) :=
  univ.filter fun k => ∀ j, |x k - target N p x| ≤ |x j - target N p x|

/-- **The guessing game with $N$ players and factor $p$: each player chooses a number in $[0, 100]$,
and the players closest to $p$ times the average of the numbers share a prize of $1$ equally.** At
numbers $x_1, \dots, x_N$, player $k$ receives $1/m$ when it is one of the $m$ players closest to
the target $p (x_1 + \dots + x_N) / N$, and $0$ otherwise.

Source: in substance, the guessing game is that of R. Nagel, *Unraveling in guessing games: an
experimental study*, American Economic Review 85 (1995). Written here for $N$ players, numbers in
$[0, 100]$ and a prize shared equally among the closest players. -/
noncomputable def guessingGame (N : ℕ) (p : ℝ) :
    StrategicGame (Fin N) (fun _ => Set.Icc (0 : ℝ) 100) where
  payoff k σ := if k ∈ winners N p (fun j => (σ j : ℝ)) then
    1 / ((winners N p fun j => (σ j : ℝ)).card : ℝ) else 0
  strategy_nonempty _ := ⟨⟨0, by norm_num⟩⟩

/-! ### Winners and payoffs -/

-- The payoff of a player in terms of the real choices.
private lemma payoff_eq (σ : Fin N → Set.Icc (0 : ℝ) 100) (k : Fin N) :
    (guessingGame N p).payoff k σ = if k ∈ winners N p (fun j => (σ j : ℝ)) then
      1 / ((winners N p fun j => (σ j : ℝ)).card : ℝ) else 0 := rfl

-- A player that some other player beats gets nothing.
private lemma payoff_eq_zero_of_lt (σ : Fin N → Set.Icc (0 : ℝ) 100) {k j : Fin N}
    (h : |(σ j : ℝ) - target N p (fun l => (σ l : ℝ))| <
      |(σ k : ℝ) - target N p (fun l => (σ l : ℝ))|) :
    (guessingGame N p).payoff k σ = 0 := by
  rw [payoff_eq, ite_eq_right]
  simp only [winners, mem_filter, mem_univ, true_and, not_forall, not_le]
  exact ⟨j, h⟩

-- A player strictly closer than every other player gets the whole prize.
private lemma payoff_eq_one_of_lt (σ : Fin N → Set.Icc (0 : ℝ) 100) {k : Fin N}
    (h : ∀ j, j ≠ k → |(σ k : ℝ) - target N p (fun l => (σ l : ℝ))| <
      |(σ j : ℝ) - target N p (fun l => (σ l : ℝ))|) :
    (guessingGame N p).payoff k σ = 1 := by
  have hw : winners N p (fun j => (σ j : ℝ)) = {k} := by
    ext j
    simp only [winners, mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hj
      by_contra hne
      exact absurd (hj k) (not_le.2 (h j hne))
    · rintro rfl l
      by_cases hl : l = j
      · rw [hl]
      · exact (h l hl).le
  rw [payoff_eq, hw, ite_eq_left (mem_singleton_self k)]
  simp

-- A player that hits the target shares the prize with the players that hit it too.
private lemma payoff_of_eq_target (σ : Fin N → Set.Icc (0 : ℝ) 100) {k : Fin N}
    (h : (σ k : ℝ) = target N p (fun l => (σ l : ℝ))) :
    (guessingGame N p).payoff k σ =
      1 / ((univ.filter fun j => (σ j : ℝ) = target N p (fun l => (σ l : ℝ))).card : ℝ) := by
  have hw : winners N p (fun j => (σ j : ℝ)) =
      univ.filter fun j => (σ j : ℝ) = target N p (fun l => (σ l : ℝ)) := by
    ext j
    simp only [winners, mem_filter, mem_univ, true_and]
    constructor
    · intro hj
      have := hj k
      rw [h, sub_self, abs_zero] at this
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    · intro hj l
      rw [hj, sub_self, abs_zero]
      exact abs_nonneg _
  have hk : k ∈ winners N p (fun j => (σ j : ℝ)) := by
    rw [hw]
    simp [h]
  rw [payoff_eq, ite_eq_left hk, hw]

-- The target after one player's change.
private lemma target_update (σ : Fin N → Set.Icc (0 : ℝ) 100) (k : Fin N)
    (v : Set.Icc (0 : ℝ) 100) :
    target N p (fun l => (Function.update σ k v l : ℝ)) =
      p * ((∑ j, (σ j : ℝ)) - σ k + v) / N := by
  simp only [target]
  congr 2
  have : (fun l => (Function.update σ k v l : ℝ)) =
      Function.update (fun l => (σ l : ℝ)) k v := by
    ext l
    by_cases hl : l = k
    · subst hl; simp
    · simp [Function.update_of_ne hl]
  rw [this, Finset.sum_update_of_mem (mem_univ k),
    ← Finset.add_sum_erase univ _ (mem_univ k)]
  simp only [sdiff_singleton_eq_erase]
  ring

-- The real choices after one player's change.
private lemma val_update (σ : Fin N → Set.Icc (0 : ℝ) 100) (k : Fin N) (v : Set.Icc (0 : ℝ) 100)
    (j : Fin N) : (Function.update σ k v j : ℝ) = if j = k then (v : ℝ) else σ j := by
  by_cases hj : j = k
  · subst hj; simp
  · simp [hj]

-- The sum of the other players' choices.
private lemma sum_sub_eq (x : Fin N → ℝ) (k : Fin N) :
    (∑ j, x j) - x k = ∑ j ∈ univ.erase k, x j := by
  rw [← Finset.add_sum_erase univ _ (mem_univ k)]
  ring

/-! ### Documented results -/

/-- **In the guessing game with $N \ge 2$ players and factor $p < 1$, every player choosing $0$ is a
Nash equilibrium.** In the guessing game $N$ players each choose a number in $[0, 100]$; the target
is $p$ times the average of the $N$ numbers, and the players whose numbers are closest to the target
share a prize of $1$ equally. Let $N \ge 2$ and $p < 1$. If every player chooses $0$, no player can
raise its payoff by changing its number alone.

Source: in substance, that every player choosing $0$ is the equilibrium of this game is in R. Nagel,
*Unraveling in guessing games: an experimental study*, American Economic Review 85 (1995). Derived
here: the proof for $N \ge 2$ players and every $p < 1$. -/
theorem isNash_zero (hN : 2 ≤ N) (hp : p < 1) :
    (guessingGame N p).IsNash fun _ => ⟨0, by norm_num⟩ := by
  set z : Fin N → Set.Icc (0 : ℝ) 100 := fun _ => ⟨0, by norm_num⟩ with hz
  have hT : target N p (fun l => (z l : ℝ)) = 0 := by simp [target, z]
  have hpay : ∀ k, (guessingGame N p).payoff k z = 1 / N := by
    intro k
    rw [payoff_of_eq_target z (by rw [hT])]
    simp [hT, z]
  rw [StrategicGame.isNash_iff_update_le]
  intro k t
  rw [hpay k]
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos
  · have : Function.update z k t = z := by
      ext j
      rw [val_update]
      split_ifs with hj
      · rw [← h0]
      · rfl
    rw [this, hpay k]
  · have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
    obtain ⟨j, hj⟩ := exists_ne k
    have hNpos : (2 : ℝ) ≤ N := by exact_mod_cast hN
    rw [payoff_eq_zero_of_lt (j := j)]
    · positivity
    · rw [target_update, val_update, val_update, ite_eq_right hj, ite_eq_left rfl]
      simp only [z, Finset.sum_const_zero, sub_zero, zero_add]
      have ht : (0 : ℝ) < t := hpos
      have hN0 : (0 : ℝ) < N := by linarith
      rw [← sq_lt_sq]
      have e : ((t : ℝ) - p * t / N) ^ 2 - (0 - p * t / N) ^ 2 = t ^ 2 * (N - 2 * p) / N := by
        field_simp
        ring
      have : 0 < (t : ℝ) ^ 2 * (N - 2 * p) / N := by
        apply div_pos (mul_pos (by positivity) (by linarith)) hN0
      linarith

/-- **In the guessing game with $N \ge 2$ players and factor $0 \le p < 1$, every Nash equilibrium
has every player choosing $0$.** In the guessing game $N$ players each choose a number in
$[0, 100]$; the target is $p$ times the average of the $N$ numbers, and the players whose numbers
are closest to the target share a prize of $1$ equally. Let $N \ge 2$ and $0 \le p < 1$. If no
player can raise its payoff by changing its number alone, then every player chooses $0$.

Source: in substance, that every player choosing $0$ is the equilibrium of this game is in R. Nagel,
*Unraveling in guessing games: an experimental study*, American Economic Review 85 (1995). Derived
here: the uniqueness for $N \ge 2$ players and every $0 \le p < 1$, with its proof. -/
theorem eq_zero_of_isNash (hN : 2 ≤ N) (hp0 : 0 ≤ p) (hp1 : p < 1)
    {σ : Fin N → Set.Icc (0 : ℝ) 100} (h : (guessingGame N p).IsNash σ) :
    ∀ k, (σ k : ℝ) = 0 := by
  rw [StrategicGame.isNash_iff_update_le] at h
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  set x : Fin N → ℝ := fun l => (σ l : ℝ) with hx
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNp : 0 < (N : ℝ) - p := by linarith
  have hcard : ∀ k : Fin N, (((univ : Finset (Fin N)).erase k).card : ℝ) = N - 1 := by
    intro k
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  -- the choice of player `k` that hits the target it makes
  set xhat : Fin N → ℝ := fun k => p * ((∑ j, x j) - x k) / (N - p) with hxhat
  have hrest : ∀ k, 0 ≤ (∑ j, x j) - x k ∧ (∑ j, x j) - x k ≤ (N - 1) * 100 := by
    intro k
    rw [sum_sub_eq]
    refine ⟨sum_nonneg fun j _ => (σ j).2.1, ?_⟩
    calc ∑ j ∈ univ.erase k, x j ≤ ((univ.erase k).card : ℝ) * 100 := by
          rw [← nsmul_eq_mul]
          exact sum_le_card_nsmul _ _ _ fun j _ => (σ j).2.2
      _ = (N - 1) * 100 := by rw [hcard]
  have hmem : ∀ k, xhat k ∈ Set.Icc (0 : ℝ) 100 := by
    intro k
    obtain ⟨h1, h2⟩ := hrest k
    refine ⟨div_nonneg (mul_nonneg hp0 h1) hNp.le, ?_⟩
    rw [div_le_iff₀ hNp]
    nlinarith
  set σ' : Fin N → Fin N → Set.Icc (0 : ℝ) 100 :=
    fun k => Function.update σ k ⟨xhat k, hmem k⟩ with hσ'
  have hT : ∀ k, target N p (fun l => (σ' k l : ℝ)) = xhat k := by
    intro k
    rw [hσ', target_update]
    simp only [hxhat]
    field_simp
    ring
  have hself : ∀ k, (σ' k k : ℝ) = xhat k := by intro k; simp [hσ']
  -- the deviation pays at least `1 / N`
  have hdev : ∀ k, (guessingGame N p).payoff k (σ' k) =
      1 / ((univ.filter fun j => (σ' k j : ℝ) = xhat k).card : ℝ) := by
    intro k
    rw [payoff_of_eq_target (σ' k) (by rw [hself, hT]), hT]
  have hcardpos : ∀ k, 0 < ((univ.filter fun j => (σ' k j : ℝ) = xhat k).card : ℝ) := by
    intro k
    exact_mod_cast card_pos.2 ⟨k, by simp [hself]⟩
  have hcardle : ∀ k, ((univ.filter fun j => (σ' k j : ℝ) = xhat k).card : ℝ) ≤ N := by
    intro k
    have := card_le_univ (univ.filter fun j => (σ' k j : ℝ) = xhat k)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  -- every player wins
  have hwin : ∀ k, k ∈ winners N p x := by
    intro k
    by_contra hk
    have h0 : (guessingGame N p).payoff k σ = 0 := by rw [payoff_eq, ite_eq_right hk]
    have := h k ⟨xhat k, hmem k⟩
    rw [show Function.update σ k ⟨xhat k, hmem k⟩ = σ' k from rfl, hdev k, h0] at this
    exact absurd this (not_le.2 (one_div_pos.2 (hcardpos k)))
  have hall : winners N p x = univ := eq_univ_of_forall hwin
  have hpay : ∀ k, (guessingGame N p).payoff k σ = 1 / N := by
    intro k
    rw [payoff_eq, ite_eq_left (hwin k), hall, card_univ, Fintype.card_fin]
  -- so every other player already chooses the deviation
  have heq : ∀ k j, j ≠ k → x j = xhat k := by
    intro k j hjk
    by_contra hne
    have hsub : (univ.filter fun l => (σ' k l : ℝ) = xhat k) ⊆ univ.erase j := by
      intro l hl
      simp only [mem_filter, mem_univ, true_and] at hl
      refine mem_erase.2 ⟨?_, mem_univ l⟩
      rintro rfl
      apply hne
      rw [← hl]
      simp [hσ', Function.update_of_ne hjk, hx]
    have hle : ((univ.filter fun l => (σ' k l : ℝ) = xhat k).card : ℝ) ≤ N - 1 := by
      rw [← hcard j]
      exact_mod_cast card_le_card hsub
    have := h k ⟨xhat k, hmem k⟩
    rw [show Function.update σ k ⟨xhat k, hmem k⟩ = σ' k from rfl, hdev k, hpay k] at this
    rw [div_le_div_iff₀ (hcardpos k) (by linarith)] at this
    linarith
  -- the largest choice is then at most a fraction `< 1` of itself
  obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ x univ_nonempty
  obtain ⟨k, hk⟩ := exists_ne j₀
  have hxj := heq k j₀ hk.symm
  have hsum : (∑ j, x j) - x k ≤ (N - 1) * x j₀ := by
    rw [sum_sub_eq, ← hcard k, ← nsmul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun j _ => hj₀ j (mem_univ j)
  have hpos : 0 ≤ x j₀ := (σ j₀).2.1
  have hzero : x j₀ ≤ 0 := by
    have e : x j₀ * (N - p) = p * ((∑ j, x j) - x k) := by
      rw [hxj]
      simp only [hxhat]
      field_simp
    have h1 : x j₀ * (N - p) ≤ p * ((N - 1) * x j₀) :=
      e ▸ mul_le_mul_of_nonneg_left hsum hp0
    have hN0 : (0 : ℝ) < N := by linarith
    nlinarith [mul_pos hN0 (by linarith : (0 : ℝ) < 1 - p)]
  intro l
  have := hj₀ l (mem_univ l)
  have := (σ l).2.1
  change x l = 0
  linarith

/-- **In the guessing game with factor $0 \le p < 1$, against other players who all choose a number
$y > 0$, the number $r y$ with $r = p (N - 1) / (N - p)$ wins the whole prize, and $r \le p$.** In
the guessing game $N$ players each choose a number in $[0, 100]$; the target is $p$ times the
average of the $N$ numbers, and the players whose numbers are closest to the target share a prize of
$1$ equally. Let $0 \le p < 1$ and $y > 0$, let every player other than $k$ choose $y$ and let
player $k$ choose $r y$ with $r = p (N - 1) / (N - p)$. Then $r \le p$ and player $k$ receives the
whole prize $1$.

Source: in substance, the levels of reasoning of this game, a player who expects the others to
choose $y$ choosing $p y$, are in R. Nagel, *Unraveling in guessing games: an experimental study*,
American Economic Review 85 (1995); related: D. O. Stahl and P. W. Wilson, *On players' models of
other players: theory and experimental evidence*, Games and Economic Behavior 10 (1995). Derived
here: the factor $r$, which takes the player's own number in the average into account, with its
proof. -/
theorem payoff_eq_one_of_others_eq (hp0 : 0 ≤ p) (hp1 : p < 1)
    (σ : Fin N → Set.Icc (0 : ℝ) 100) (k : Fin N) {y : ℝ} (hy : 0 < y)
    (hothers : ∀ j, j ≠ k → (σ j : ℝ) = y) (hk : (σ k : ℝ) = p * (N - 1) * y / (N - p)) :
    p * (N - 1) / (N - p) ≤ p ∧ (guessingGame N p).payoff k σ = 1 := by
  have hN0 : 0 < N := Fin.pos k
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hNp : 0 < (N : ℝ) - p := by linarith
  have hcard : (((univ : Finset (Fin N)).erase k).card : ℝ) = N - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hNp]
    nlinarith
  · have hS : (∑ j, (σ j : ℝ)) = σ k + (N - 1) * y := by
      rw [← Finset.add_sum_erase univ _ (mem_univ k),
        sum_congr rfl fun j hj => hothers j (ne_of_mem_erase hj), sum_const, nsmul_eq_mul,
        hcard]
    have hT : target N p (fun l => (σ l : ℝ)) = σ k := by
      rw [target, hS, hk]
      field_simp
      ring
    apply payoff_eq_one_of_lt
    intro j hj
    rw [hT, sub_self, abs_zero, hothers j hj, hk, abs_pos]
    intro h0
    rw [sub_eq_zero, eq_div_iff hNp.ne'] at h0
    nlinarith [mul_pos hy (mul_pos (by linarith : (0 : ℝ) < N) (by linarith : (0 : ℝ) < 1 - p))]

/-- **In the guessing game with $N \ge 2$ players and factor $0 < p < 1$, the levels of reasoning
$y_k = 50 r^k$ with $r = p (N - 1) / (N - p)$ each win the whole prize against other players at the
previous level, and they tend to $0$.** In the guessing game $N$ players each choose a number in
$[0, 100]$; the target is $p$ times the average of the $N$ numbers, and the players whose numbers
are closest to the target share a prize of $1$ equally. Let $N \ge 2$ and $0 < p < 1$, and let
$y_k = 50 r^k$ with $r = p (N - 1) / (N - p)$. If every player other than $j$ chooses $y_k$ and
player $j$ chooses $y_{k+1}$, then player $j$ receives the whole prize $1$; and $y_k$ tends to $0$
as $k \to \infty$.

Source: in substance, the levels of reasoning of this game, starting from $50$, are in R. Nagel,
*Unraveling in guessing games: an experimental study*, American Economic Review 85 (1995); related:
D. O. Stahl and P. W. Wilson, *On players' models of other players: theory and experimental
evidence*, Games and Economic Behavior 10 (1995). Derived here: the factor $r$, which takes the
player's own number in the average into account, with its proof. -/
theorem levels (hN : 2 ≤ N) (hp0 : 0 < p) (hp1 : p < 1) :
    (∀ (k : ℕ) (σ : Fin N → Set.Icc (0 : ℝ) 100) (j : Fin N),
      (∀ l, l ≠ j → (σ l : ℝ) = 50 * (p * (N - 1) / (N - p)) ^ k) →
      (σ j : ℝ) = 50 * (p * (N - 1) / (N - p)) ^ (k + 1) →
      (guessingGame N p).payoff j σ = 1) ∧
    Tendsto (fun k : ℕ => 50 * (p * (N - 1) / (N - p)) ^ k) atTop (𝓝 0) := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N : ℝ) - p := by linarith
  have hr0 : 0 < p * (N - 1) / (N - p) := div_pos (mul_pos hp0 (by linarith)) hNp
  have hr1 : p * (N - 1) / (N - p) < 1 := by
    rw [div_lt_one hNp]
    nlinarith
  refine ⟨fun k σ j hothers hj => ?_, ?_⟩
  · refine (payoff_eq_one_of_others_eq hp0.le hp1 σ j (y := 50 * (p * (N - 1) / (N - p)) ^ k)
      (by positivity) hothers ?_).2
    rw [hj, pow_succ]
    field_simp
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul 50

/-- **In the guessing game with two players and factor $p < 1$, the smaller number wins the whole
prize.** In the guessing game two players each choose a number in $[0, 100]$; the target is $p$
times the average of the two numbers, and the players whose numbers are closest to the target share
a prize of $1$ equally. Let $p < 1$. If the first player chooses a smaller number than the second,
the first receives $1$ and the second $0$.

Source: in substance, the guessing game is that of R. Nagel, *Unraveling in guessing games: an
experimental study*, American Economic Review 85 (1995), and that with two players the smaller
number wins is in S. Grosskopf and R. Nagel, *The two-person beauty contest*, Games and Economic
Behavior 62 (2008). Derived here: the proof. -/
theorem payoff_two (hp : p < 1) (σ : Fin 2 → Set.Icc (0 : ℝ) 100) (h : (σ 0 : ℝ) < σ 1) :
    (guessingGame 2 p).payoff 0 σ = 1 ∧ (guessingGame 2 p).payoff 1 σ = 0 := by
  have h0 := (σ 0).2.1
  have hlt : |(σ 0 : ℝ) - target 2 p (fun l => (σ l : ℝ))| <
      |(σ 1 : ℝ) - target 2 p (fun l => (σ l : ℝ))| := by
    rw [← sq_lt_sq, target, Fin.sum_univ_two]
    push_cast
    have e : ((σ 1 : ℝ) - p * ((σ 0 : ℝ) + σ 1) / 2) ^ 2 -
        ((σ 0 : ℝ) - p * ((σ 0 : ℝ) + σ 1) / 2) ^ 2 =
          ((σ 1 : ℝ) - σ 0) * (((σ 0 : ℝ) + σ 1) * (1 - p)) := by ring
    have : 0 < ((σ 1 : ℝ) - σ 0) * (((σ 0 : ℝ) + σ 1) * (1 - p)) :=
      mul_pos (by linarith) (mul_pos (by linarith) (by linarith))
    linarith
  refine ⟨payoff_eq_one_of_lt σ fun j hj => ?_, payoff_eq_zero_of_lt σ hlt⟩
  fin_cases j
  · exact absurd rfl hj
  · exact hlt

end MathlibExt.GameTheory.GuessingGame

end
