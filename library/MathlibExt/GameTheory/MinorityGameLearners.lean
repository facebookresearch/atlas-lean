/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.InformationTheory.RandomFlatOutputError
import Mathlib.Tactic

/-!
# No-regret learners in the minority game

In the minority game an odd number $N = 2m + 1$ of players each choose one of two sides, and the
players on the side chosen by fewer players win, so at most $m$ players win. When every player
learns from the past so that its regret stays small, how many winners are guaranteed?

* `Wins`, `loss`: who wins at a profile of choices, and the loss $0$ for winning and $1$ for
  losing.
* `isGreatest_card_wins`: the largest number of winners at a profile is $m$.
* `le_sum_mul_card_wins`: in every coarse correlated $\varepsilon$-equilibrium the mean number of
  winners is at least $(2m + 1)m(1 - 2\varepsilon)/(3m + 1)$.
* `le_average_card_wins`: over $T \ge 1$ rounds in which every player's regret against each fixed
  side is at most $\varepsilon T$, the average number of winners per round is at least
  $(2m + 1)m(1 - 2\varepsilon)/(3m + 1)$.
* `exists_isCorrelatedEq_average_card_wins`: some history of $3m + 1$ rounds without positive
  conditional regret, whose empirical distribution is a correlated equilibrium, has exactly
  $(2m + 1)m/(3m + 1)$ winners on average.
* `expect_card_wins`: players who flip independent fair coins have
  $\frac{2m + 1}{2}\bigl(1 - \binom{2m}{m}/4^m\bigr)$ winners on average, more than
  $(2m + 1)m/(3m + 1)$ when $m \ge 2$.

**Reading.** For $m \ge 1$, players without positive regret against the fixed sides are guaranteed
the share $(2m + 1)/(3m + 1)$ of the largest possible number $m$ of winners, and no more: keeping
the conditional regrets at most zero as well does not raise the guarantee. With $5$ players at most
$2$ win; the guarantee is $10/7$ winners on average, while independent fair coins give $25/16$. With
$3$ players both give $3/4$, and a single player never wins.

## References

* D. Challet and Y.-C. Zhang, *Emergence of cooperation and organization in an evolutionary
game*, Physica A 246 (1997).
-/

@[expose] public section

open Finset MathlibExt.GameTheory.NoRegretDynamics MathlibExt.GameTheory.CorrelatedEquilibrium
open MathlibExt.InformationTheory.RandomFlatOutputError
open scoped BigOperators

namespace MathlibExt.GameTheory.MinorityGame

/-- **Winning in the minority game.** For $N$ players who each choose one of two sides, a profile
$a$ giving the side $a_k$ of player $k$, player $j$ wins when fewer than half of the $N$ players,
$j$ included, are on its side: $2 \cdot \#\{k : a_k = a_j\} < N$. For odd $N$ the winners are the
players on the smaller side; for even $N$ a tie makes nobody win.

Source: in substance the minority game of D. Challet and Y.-C. Zhang, *Emergence of cooperation and
organization in an evolutionary game*, Physica A 246 (1997); written here for a single round. -/
def Wins {N : ℕ} (a : Fin N → Bool) (j : Fin N) : Prop := 2 * #{k | a k = a j} < N

/-- **Whether a player wins is decidable.** For a profile $a$ of $N$ choices and a player $j$, the
inequality that says that $j$ wins compares two natural numbers.

Source: introduced here. -/
instance {N : ℕ} (a : Fin N → Bool) (j : Fin N) : Decidable (Wins a j) :=
  inferInstanceAs (Decidable (2 * #{k | a k = a j} < N))

/-- **Loss in the minority game.** The loss of player $j$ at the profile $a$ is $0$ if $j$ wins and
$1$ if it does not.

Source: introduced here as notation. -/
noncomputable def loss {N : ℕ} (j : Fin N) (a : Fin N → Bool) : ℝ := if Wins a j then 0 else 1

/-! ### Counting winners -/

-- A sum over the players of a function of their side, grouped by side.
private theorem sum_comp_side {N : ℕ} (a : Fin N → Bool) (f : Bool → ℝ) :
    ∑ j, f (a j) = #{k | a k = true} * f true + #{k | a k = false} * f false := by
  rw [← sum_fiberwise univ a (fun j => f (a j)), Fintype.sum_bool]
  congr 1
  · rw [sum_congr rfl fun j (hj : j ∈ univ.filter (fun j => a j = true)) => by
      rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]
  · rw [sum_congr rfl fun j (hj : j ∈ univ.filter (fun j => a j = false)) => by
      rw [(mem_filter.1 hj).2], sum_const, nsmul_eq_mul]

private theorem card_true_add_card_false {N : ℕ} (a : Fin N → Bool) :
    #{k | a k = true} + #{k | a k = false} = N := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
    (fun k => a k = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at h
  exact h

-- The number of winners, from the number of players on each side.
private theorem card_wins {N : ℕ} (a : Fin N → Bool) :
    (#{j | Wins a j} : ℝ) =
      (if 2 * #{k | a k = true} < N then (#{k | a k = true} : ℝ) else 0) +
        (if 2 * #{k | a k = false} < N then (#{k | a k = false} : ℝ) else 0) := by
  rw [natCast_card_filter]
  have := sum_comp_side a (fun b => if 2 * #{k | a k = b} < N then 1 else 0)
  rw [show (∑ j, if Wins a j then (1 : ℝ) else 0) =
    ∑ j, if 2 * #{k | a k = a j} < N then (1 : ℝ) else 0 from rfl, this]
  split_ifs <;> ring

-- Moving player `q` to side `b` adds one player to that side unless `q` was there already.
private theorem card_update {N : ℕ} (a : Fin N → Bool) (q : Fin N) (b : Bool) :
    #{k | Function.update a q b k = b} = #{k | a k = b} + if a q = b then 0 else 1 := by
  have hset : (univ.filter fun k => Function.update a q b k = b) =
      insert q (univ.filter fun k => a k = b) := by
    ext k
    by_cases hk : k = q
    · subst hk; simp
    · simp [hk]
  rw [hset]
  split_ifs with h
  · rw [insert_eq_of_mem (by simp [h]), add_zero]
  · rw [card_insert_of_notMem (by simp [h])]

-- The number of players who would win by moving to side `b`, from the sizes of the sides.
private theorem card_wins_update {N : ℕ} (a : Fin N → Bool) (b : Bool) :
    (#{q | Wins (Function.update a q b) q} : ℝ) =
      (if 2 * #{k | a k = b} < N then (#{k | a k = b} : ℝ) else 0) +
        (if 2 * (#{k | a k = b} + 1) < N then (#{k | a k = !b} : ℝ) else 0) := by
  rw [natCast_card_filter]
  have hw : ∀ q, Wins (Function.update a q b) q ↔
      2 * (#{k | a k = b} + if a q = b then 0 else 1) < N := by
    intro q
    unfold Wins
    rw [Function.update_self, card_update]
  rw [sum_congr rfl fun q _ => if_congr (hw q) rfl rfl]
  have := sum_comp_side a
    (fun c => if 2 * (#{k | a k = b} + if c = b then 0 else 1) < N then (1 : ℝ) else 0)
  rw [this]
  cases b
  · simp only [Bool.not_false, reduceCtorEq, ↓reduceIte, add_zero]
    split_ifs <;> ring
  · simp only [Bool.not_true, reduceCtorEq, ↓reduceIte, add_zero]
    split_ifs <;> ring

/-! ### The worst coarse correlated equilibrium -/

-- The pointwise inequality behind the bound.
private theorem pointwise {m : ℕ} (a : Fin (2 * m + 1) → Bool) :
    (m : ℝ) * (2 * m + 1) ≤ (m + 1) * #{j | Wins a j} +
      m * (#{q | Wins (Function.update a q true) q} +
        #{q | Wins (Function.update a q false) q}) := by
  rw [card_wins, card_wins_update, card_wins_update]
  have hN := card_true_add_card_false a
  simp only [Bool.not_true, Bool.not_false]
  set x := #{k | a k = true}
  set y := #{k | a k = false}
  have hx : (x : ℝ) + y = 2 * m + 1 := by exact_mod_cast hN
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  split_ifs <;> first
    | (exfalso; omega)
    | nlinarith
    | (have : x = m ∨ x = m + 1 := by omega
       rcases this with h | h <;> simp only [h] at * <;> push_cast at * <;> nlinarith)

-- A sum of losses counts the players who do not win.
private theorem sum_ite_zero_one {N : ℕ} (P : Fin N → Prop) [DecidablePred P] :
    ∑ j, (if P j then (0 : ℝ) else 1) = N - #{j | P j} := by
  rw [natCast_card_filter]
  have : ∀ j, (if P j then (0 : ℝ) else 1) = 1 - if P j then 1 else 0 := fun j => by
    split_ifs <;> ring
  simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

-- Mean of `N − X` under weights of total one.
private theorem sum_mul_sub {N : ℕ} {μ : (Fin N → Bool) → ℝ} (hsum : ∑ a, μ a = 1)
    (X : (Fin N → Bool) → ℝ) : ∑ a, μ a * (N - X a) = N - ∑ a, μ a * X a := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul]

/-- **In every coarse correlated $\varepsilon$-equilibrium of the minority game with $2m + 1$
players, the mean number of winners is at least $(2m + 1)m(1 - 2\varepsilon)/(3m + 1)$.** Let
$m \ge 0$ and $\varepsilon$ be real, and let $\mu$ be weights on the profiles of $2m + 1$ players
that form a coarse correlated $\varepsilon$-equilibrium for the loss $0$ for winning and $1$ for
losing: they are nonnegative with total one, and no player lowers its mean loss by more than
$\varepsilon$ by choosing one fixed side whatever the profile. Then, with $W(a)$ the number of
winners at the profile $a$,
$$\sum_a \mu(a)\, W(a) \ge \frac{(2m + 1)\, m\, (1 - 2\varepsilon)}{3m + 1}.$$

Source: derived here. -/
theorem le_sum_mul_card_wins {m : ℕ} {μ : (Fin (2 * m + 1) → Bool) → ℝ} {ε : ℝ}
    (hμ : IsCoarseCorrelatedEq loss μ ε) :
    (2 * m + 1) * m * (1 - 2 * ε) / (3 * m + 1) ≤ ∑ a, μ a * #{j | Wins a j} := by
  obtain ⟨⟨hpos, hsum⟩, hdev⟩ := hμ
  set EW := ∑ a, μ a * (#{j | Wins a j} : ℝ)
  set ED : Bool → ℝ := fun b => ∑ a, μ a * (#{q | Wins (Function.update a q b) q} : ℝ)
  -- moving every player in turn to side `b` cannot gain more than `ε` each
  have hD : ∀ b : Bool, ED b ≤ EW + (2 * m + 1) * ε := by
    intro b
    have h := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin (2 * m + 1)))) => hdev j b
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_comm,
      sum_comm (f := fun j a => μ a * loss j (Function.update a j b))] at h
    simp only [← mul_sum] at h
    have h1 : ∀ a : Fin (2 * m + 1) → Bool, ∑ j, loss j a = ((2 * m + 1 : ℕ) : ℝ) -
        #{j | Wins a j} := fun a => sum_ite_zero_one _
    have h2 : ∀ a : Fin (2 * m + 1) → Bool, ∑ j, loss j (Function.update a j b) =
        ((2 * m + 1 : ℕ) : ℝ) - #{j | Wins (Function.update a j b) j} :=
      fun a => sum_ite_zero_one (fun j => Wins (Function.update a j b) j)
    simp only [h1, h2, sum_mul_sub hsum] at h
    push_cast at h
    simp only [ED, EW]
    linarith
  -- the pointwise inequality, averaged
  have hp : (m : ℝ) * (2 * m + 1) ≤ (m + 1) * EW + m * (ED true + ED false) := by
    have h := sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin (2 * m + 1) → Bool))) =>
      mul_le_mul_of_nonneg_left (pointwise a) (hpos a)
    rw [← sum_mul, hsum, one_mul] at h
    calc (m : ℝ) * (2 * m + 1) ≤ _ := h
      _ = (m + 1) * EW + m * (ED true + ED false) := by
        simp only [EW, ED, mul_add, sum_add_distrib, mul_sum]
        refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine sum_congr rfl fun a _ => ?_ <;> ring
  have h3 : (0 : ℝ) < 3 * m + 1 := by positivity
  rw [div_le_iff₀ h3]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [hD true, hD false]

/-- **Learners whose regret against each fixed side is at most $\varepsilon T$ have at least
$(2m + 1)m(1 - 2\varepsilon)/(3m + 1)$ winners per round on average.** Let $T \ge 1$ rounds of the
minority game with $2m + 1$ players be played, and suppose that for every player and every side
the regret, its total loss minus the total loss it would have had by choosing that side in every
round with the choices of the others unchanged, is at most $\varepsilon T$. Then the average over
the rounds of the number of winners is at least $(2m + 1)m(1 - 2\varepsilon)/(3m + 1)$.

Source: derived here, with the reduction from regrets to coarse correlated equilibria of the
empirical distribution of play. -/
theorem le_average_card_wins {m T : ℕ} [NeZero T] {play : Fin T → Fin (2 * m + 1) → Bool}
    {ε : ℝ} (hreg : ∀ j b, regret loss play j b ≤ T * ε) :
    (2 * m + 1) * m * (1 - 2 * ε) / (3 * m + 1) ≤ (∑ t, (#{j | Wins (play t) j} : ℝ)) / T := by
  have h := le_sum_mul_card_wins (isCoarseCorrelatedEq_empirical hreg)
  rwa [sum_empirical_mul play (fun a => (#{j | Wins a j} : ℝ))] at h

/-! ### A history without conditional regret that reaches the bound -/

-- The gain of switching from side `b` to side `c`, from the sizes of the sides.
private theorem switchGain_loss {N : ℕ} (j : Fin N) (b c : Bool) (a : Fin N → Bool) :
    switchGain loss j b c a = if a j = b then
      ((if 2 * #{k | a k = b} < N then (0 : ℝ) else 1) -
        if 2 * (#{k | a k = c} + if b = c then 0 else 1) < N then 0 else 1) else 0 := by
  have hu : loss j (Function.update a j c) =
      if 2 * (#{k | a k = c} + if a j = c then 0 else 1) < N then 0 else 1 := by
    have h : Wins (Function.update a j c) j ↔
        2 * (#{k | a k = c} + if a j = c then 0 else 1) < N := by
      unfold Wins
      rw [Function.update_self, card_update]
    exact if_congr h rfl rfl
  unfold switchGain
  by_cases h : a j = b
  · have hl : loss j a = if 2 * #{k | a k = b} < N then 0 else 1 := by
      rw [← h]
      rfl
    rw [hu, hl, h]
  · simp only [h, ↓reduceIte]

-- Players `r, r + 1, …, r + m` (mod `2m + 1`) on side true, the others on side false.
private def block (m : ℕ) (r j : Fin (2 * m + 1)) : Bool :=
  decide (((j - r : Fin (2 * m + 1)) : ℕ) < m + 1)

private theorem card_block_true (m : ℕ) (r : Fin (2 * m + 1)) :
    #{k | block m r k = true} = m + 1 := by
  have h : #{k | block m r k = true} = #{x : Fin (2 * m + 1) | (x : ℕ) < m + 1} := by
    rw [card_filter, card_filter]
    simp only [block, decide_eq_true_eq]
    exact (Equiv.subRight r).sum_comp (fun x => if (x : ℕ) < m + 1 then 1 else 0)
  rw [h, Fin.card_filter_val_lt]
  omega

private theorem card_block_false (m : ℕ) (r : Fin (2 * m + 1)) :
    #{k | block m r k = false} = m := by
  have := card_true_add_card_false (block m r)
  rw [card_block_true] at this
  omega

private theorem card_block_apply_true (m : ℕ) (j : Fin (2 * m + 1)) :
    #{r | block m r j = true} = m + 1 := by
  have h : #{r | block m r j = true} = #{x : Fin (2 * m + 1) | (x : ℕ) < m + 1} := by
    rw [card_filter, card_filter]
    simp only [block, decide_eq_true_eq]
    exact (Equiv.subLeft j).sum_comp (fun x => if (x : ℕ) < m + 1 then 1 else 0)
  rw [h, Fin.card_filter_val_lt]
  omega

private theorem card_block_apply_false (m : ℕ) (j : Fin (2 * m + 1)) :
    #{r | block m r j = false} = m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * m + 1))))
    (fun r => block m r j = true)
  simp only [Bool.not_eq_true, card_univ, Fintype.card_fin, card_block_apply_true] at h
  omega

/-- **At most $m$ of $2m + 1$ players win, and exactly $m$ win at some profile.** For every
$m \ge 0$, the largest number of winners at a profile of $2m + 1$ players is $m$.

Source: derived here. -/
theorem isGreatest_card_wins (m : ℕ) :
    IsGreatest (Set.range fun a : Fin (2 * m + 1) → Bool => #{j | Wins a j}) m := by
  refine ⟨⟨block m 0, ?_⟩, ?_⟩
  · have h := card_wins (block m 0)
    rw [card_block_true, card_block_false] at h
    have : (#{j | Wins (block m 0) j} : ℝ) = m := by
      rw [h]
      split_ifs <;> first | omega | ring
    exact_mod_cast this
  · rintro _ ⟨a, rfl⟩
    have h := card_wins a
    have hN := card_true_add_card_false a
    have : (#{j | Wins a j} : ℝ) ≤ m := by
      rw [h]
      split_ifs with h1 h2 h2
      · omega
      · simp only [add_zero]; exact_mod_cast (show #{k | a k = true} ≤ m by omega)
      · simp only [zero_add]; exact_mod_cast (show #{k | a k = false} ≤ m by omega)
      · simp
    exact_mod_cast this

-- The history: `m` rounds with everybody on side false, then the `2m + 1` blocks.
private def history (m : ℕ) (t : Fin (3 * m + 1)) : Fin (2 * m + 1) → Bool :=
  Fin.append (fun _ : Fin m => fun _ => false) (block m) (Fin.cast (by omega) t)

private theorem sum_history (m : ℕ) (g : (Fin (2 * m + 1) → Bool) → ℝ) :
    ∑ t, g (history m t) = m * g (fun _ => false) + ∑ r, g (block m r) := by
  rw [← (finCongr (by omega : 3 * m + 1 = m + (2 * m + 1))).symm.sum_comp]
  simp only [history, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Fin.sum_univ_add, Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **A history of $3m + 1$ rounds without positive conditional regret has exactly
$(2m + 1)m/(3m + 1)$ winners per round on average.** For every $m \ge 0$ there is a history of
$3m + 1$ rounds of the minority game with $2m + 1$ players such that:

1. no player has positive conditional regret: for all sides $b$ and $c$, choosing $c$ in the rounds
   in which it chose $b$, the others unchanged, would not have lowered its total loss;
2. the empirical distribution of the rounds is a correlated equilibrium;
3. the average number of winners per round is $(2m + 1)m/(3m + 1)$.

Source: derived here. -/
theorem exists_isCorrelatedEq_average_card_wins (m : ℕ) :
    ∃ play : Fin (3 * m + 1) → Fin (2 * m + 1) → Bool,
      (∀ j (b c : Bool), condRegret loss play j b c ≤ 0) ∧
      IsCorrelatedEq loss (empirical play) 0 ∧
      (∑ t, (#{j | Wins (play t) j} : ℝ)) / (3 * m + 1) = (2 * m + 1) * m / (3 * m + 1) := by
  have hcr : ∀ j (b c : Bool), condRegret loss (history m) j b c ≤ 0 := by
    intro j b c
    unfold condRegret
    rw [sum_history]
    simp only [switchGain_loss]
    have hf : ∀ d : Bool, #{k | (fun _ : Fin (2 * m + 1) => false) k = d} =
        if d then 0 else 2 * m + 1 := by
      intro d; cases d <;> simp
    have hb : ∀ r (d : Bool), #{k | block m r k = d} = if d then m + 1 else m := by
      intro r d; cases d <;> simp [card_block_true, card_block_false]
    simp only [hb, hf]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    cases b <;> cases c <;>
      simp only [card_block_apply_true, card_block_apply_false, Bool.false_eq_true,
        ↓reduceIte, add_zero, sub_self, mul_zero, zero_add, reduceCtorEq] <;>
      (try split_ifs) <;> first
        | exact le_rfl
        | (exfalso; omega)
        | nlinarith
  refine ⟨history m, hcr, ?_, ?_⟩
  · rw [isCorrelatedEq_empirical_iff]
    intro j b c
    simpa using hcr j b c
  · rw [sum_history m (fun a => (#{j | Wins a j} : ℝ))]
    have hw0 : (#{j | Wins (fun _ : Fin (2 * m + 1) => false) j} : ℝ) = 0 := by
      have : ∀ j, ¬ Wins (fun _ : Fin (2 * m + 1) => false) j := by
        intro j
        unfold Wins
        rw [filter_true_of_mem (fun k _ => rfl), card_univ, Fintype.card_fin]
        omega
      simp [this]
    have hw : ∀ r, (#{j | Wins (block m r) j} : ℝ) = m := by
      intro r
      rw [card_wins, card_block_true, card_block_false]
      split_ifs <;> first | omega | ring
    simp only [hw0, hw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-! ### Players who flip fair coins -/

-- The number of winners is `N/2` minus the distance of the number on side true to `N/2`.
private theorem card_wins_eq_abs {m : ℕ} (a : Fin (2 * m + 1) → Bool) :
    (#{j | Wins a j} : ℝ) =
      ((2 * m + 1 : ℕ) : ℝ) * 2⁻¹ - |(#{k | a k = true} : ℝ) - ((2 * m + 1 : ℕ) : ℝ) * 2⁻¹| := by
  rw [card_wins]
  have hN := card_true_add_card_false a
  set x := #{k | a k = true}
  set y := #{k | a k = false}
  have hxy : (y : ℝ) = 2 * m + 1 - x := by
    have : ((x + y : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by rw [hN]
    push_cast at this; linarith
  push_cast
  split_ifs with h1 h2 h2
  · omega
  · have hx : (x : ℝ) ≤ m := by exact_mod_cast (show x ≤ m by omega)
    rw [abs_of_nonpos (by linarith)]
    ring
  · have hx : (m : ℝ) + 1 ≤ x := by exact_mod_cast (show m + 1 ≤ x by omega)
    rw [abs_of_nonneg (by linarith), hxy]
    ring
  · omega

-- The squared central binomial coefficient is at most `16 ^ m / (3m + 1)`.
private theorem centralBinom_sq_le (m : ℕ) : (m.centralBinom) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have key : (2 * m + 1) ^ 2 * (3 * m + 4) ≤ 4 * (m + 1) ^ 2 * (3 * m + 1) := by nlinarith
    have h2 : (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1))
          = 4 * (2 * m + 1) ^ 2 * (3 * m + 4) * m.centralBinom ^ 2 := by
            rw [show (m + 1) ^ 2 * ((m + 1).centralBinom ^ 2 * (3 * (m + 1) + 1)) =
              ((m + 1) * (m + 1).centralBinom) ^ 2 * (3 * m + 4) by ring, h]
            ring
        _ ≤ 4 * (4 * (m + 1) ^ 2 * (3 * m + 1)) * m.centralBinom ^ 2 :=
            Nat.mul_le_mul_right _ (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 key)
        _ = 16 * (m + 1) ^ 2 * (m.centralBinom ^ 2 * (3 * m + 1)) := by ring
        _ ≤ 16 * (m + 1) ^ 2 * 16 ^ m := by gcongr
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- **Players who flip fair coins have $\frac{2m + 1}{2}\bigl(1 - \binom{2m}{m}/4^m\bigr)$
winners on average, more than $(2m + 1)m/(3m + 1)$ for $m \ge 2$.** The mean of the number of
winners over all $2^{2m + 1}$ profiles of $2m + 1$ players, which is its mean when every player
chooses its side by an independent fair coin, is
$\frac{2m + 1}{2}\bigl(1 - \binom{2m}{m}/4^m\bigr)$. For $m \ge 2$ it is strictly larger than
$(2m + 1)m/(3m + 1)$.

Source: derived here, with De Moivre's formula for the mean absolute deviation of a binomial law, as
given in D. Berend and A. Kontorovich, *A sharp estimate of the binomial mean absolute deviation
with applications*, Statistics and Probability Letters 83 (2013), 1254–1259. -/
theorem expect_card_wins (m : ℕ) :
    𝔼 a : Fin (2 * m + 1) → Bool, (#{j | Wins a j} : ℝ) =
        (2 * m + 1) / 2 * (1 - (2 * m).choose m / 4 ^ m) ∧
      (2 ≤ m → (2 * m + 1) * m / (3 * m + 1) <
        𝔼 a : Fin (2 * m + 1) → Bool, (#{j | Wins a j} : ℝ)) := by
  have hE : 𝔼 a : Fin (2 * m + 1) → Bool, (#{j | Wins a j} : ℝ) =
      (2 * m + 1) / 2 * (1 - (2 * m).choose m / 4 ^ m) := by
    simp only [card_wins_eq_abs]
    rw [Finset.expect_sub_distrib, Finset.expect_const univ_nonempty,
      bucket_mean (Y := Bool) (2 * m + 1) true
        (fun j => |(j : ℝ) - ((2 * m + 1 : ℕ) : ℝ) * 2⁻¹|)]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    rw [binomial_deviation 2⁻¹ (2 * m) m (by push_cast; linarith) (by push_cast; linarith)]
    simp only [atom, show 2 * m - m = m by omega, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num]
    have h2 : (2⁻¹ : ℝ) ^ m * 2⁻¹ ^ m = (4 ^ m)⁻¹ := by
      rw [← mul_pow, ← inv_pow]
      norm_num
    push_cast
    linear_combination (-(2 * (m : ℝ) + 1) / 2 * ((2 * m).choose m : ℝ)) * h2
  refine ⟨hE, fun hm => ?_⟩
  rw [hE]
  have hc := centralBinom_sq_le m
  rw [Nat.centralBinom_eq_two_mul_choose] at hc
  have hc' : ((2 * m).choose m : ℝ) ^ 2 * (3 * m + 1) ≤ 16 ^ m := by exact_mod_cast hc
  set r : ℝ := (2 * m).choose m / 4 ^ m
  have h4 : (0 : ℝ) < 4 ^ m := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr : r ^ 2 * (3 * m + 1) ≤ 1 := by
    have h16 : (16 : ℝ) ^ m = (4 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have : r ^ 2 = ((2 * m).choose m : ℝ) ^ 2 / 16 ^ m := by
      simp only [r, div_pow, h16]
    rw [this, div_mul_eq_mul_div, div_le_one (by positivity)]
    exact hc'
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlt : r * (3 * m + 1) < m + 1 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

end MathlibExt.GameTheory.MinorityGame
