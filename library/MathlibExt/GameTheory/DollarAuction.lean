/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInduction
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Backward induction in the dollar auction

Two bidders with the same budget $b$ bid in whole units for a prize worth $s$. They move in turn;
the bidder to move passes or raises the high bid to any whole number up to $b$. When a bidder
passes, the auction ends: the other bidder wins the prize at the high bid, and both bidders pay
their own last bid. If the first bidder passes at once, nobody pays. Does backward induction predict
an escalation of the bids? For $s > 1$ and $b \ge 1$, let $m = \lceil s \rceil - 1$ be the largest
whole number below $s$ and $x^* = ((b - 1) \bmod m) + 1$. For non-integer $s$ every
backward-induction profile, and for every $s > 1$ some backward-induction profile, ends with the
payoffs $(s - x^*, 0)$ of a first bid $x^*$ that the rival does not answer.

The game is a tree of the perfect-information games of `MathlibExt.GameTheory.BackwardInduction`,
with players `0` (the first bidder) and `1`.

* `auctionFrom`, `dollarAuction`, `passPayoff`: the position where a bidder with standing bid $l$
  faces the high bid $h$ with $r$ raises left, the whole auction, and the payoffs after a pass.
* `margin`, `raiseBy`, `dollarOutcome`: the strategy, for $s > 1$. The bidder to move raises by
  $k = ((r - 1) \bmod m) + 1$, the least raise after which the budget left above the new bid is a
  multiple of $m$, when $r \ge 1$ and the new bid exceeds the bidder's own bid by at most $m$;
  otherwise the bidder passes. `dollarOutcome` is the payoff vector of a raise that is not answered,
  or of the pass.
* `outcome_eq_of_isBackwardInduction`: for $s > 1$ not an integer and $l \le h$, every
  backward-induction profile of a position ends with the payoff vector of the strategy.
* `exists_isBackwardInduction_outcome_eq`: for $s > 1$ and $l \le h$, some backward-induction
  profile of a position ends with the payoff vector of the strategy.
* `dollarOutcome_start`, `dollarAuction_outcome`: for $s > 1$ and $b \ge 1$, the payoff vector of
  the strategy at the start is $(s - x^*, 0)$; for non-integer $s$ every backward-induction profile
  of the auction ends with it, and for every $s > 1$ some backward-induction profile, which is
  subgame perfect, does.

**Reading.** For $s > 1$ and $b \ge 1$ the payoffs are those of a single bid that the rival does not
answer: with these profiles the auction does not escalate. With a prize of 1 dollar, budgets of 2.50
dollars and bids in steps of 5 cents ($s = 20$, $b = 50$), the first bid is 60 cents. For integer
$s$ the statement is about some backward-induction profile, not about every one.

## References

* M. Shubik, *The dollar auction game: a paradox in noncooperative behavior and escalation*, Journal
  of Conflict Resolution 15 (1971).
* B. O'Neill, *International escalation and the dollar auction*, Journal of Conflict Resolution 30
  (1986).
-/

@[expose] public section

namespace MathlibExt.GameTheory.DollarAuction

open PerfectInfoGame Profile

/-- **The payoffs after a pass.** Let $s$ be the prize, $l$ the standing bid of the bidder who
passes and $h$ the high bid, held by the other bidder. The bidder who passes gets $-l$; the other
bidder wins the prize at the price $h$ and gets $s - h$, or $0$ when $h = 0$, that is, when nobody
has bid.

Source: in substance M. Shubik, *The dollar auction game: a paradox in noncooperative behavior and
escalation*, Journal of Conflict Resolution 15 (1971). -/
noncomputable def passPayoff (s : ℝ) (mover : Fin 2) (l h : ℕ) (i : Fin 2) : ℝ :=
  if i = mover then -(l : ℝ) else if h = 0 then 0 else s - h

/-- **A position of the dollar auction.** The bidder to move has the standing bid $l$ and faces the
high bid $h$ of the other bidder; $r$ units of the budget are left above $h$. The action $0$ passes
and ends the auction; an action $k$ with $1 \le k \le r$ raises the high bid to $h + k$, and the
other bidder, whose standing bid is $h$, moves next with $r - k$ units left.

Source: in substance M. Shubik, *The dollar auction game: a paradox in noncooperative behavior and
escalation*, Journal of Conflict Resolution 15 (1971). -/
noncomputable def auctionFrom (s : ℝ) (r : ℕ) (mover : Fin 2) (l h : ℕ) :
    PerfectInfoGame (Fin 2) :=
  .node mover (n := r) fun k =>
    if _hk : (k : ℕ) = 0 then .leaf (passPayoff s mover l h)
    else auctionFrom s (r - k) (mover + 1) h (h + k)
termination_by r
decreasing_by have := k.isLt; omega

/-- **The dollar auction.** For the prize $s$ and the budget $b$ of both bidders, the position in
which nobody has bid and the first bidder, player $0$, moves with $b$ units left.

Source: in substance M. Shubik, *The dollar auction game: a paradox in noncooperative behavior and
escalation*, Journal of Conflict Resolution 15 (1971). -/
noncomputable def dollarAuction (s : ℝ) (b : ℕ) : PerfectInfoGame (Fin 2) :=
  auctionFrom s b 0 0 0

/-- **The margin** $\lceil s \rceil - 1$: for $s > 1$, the largest natural number below $s$.

Source: introduced here as notation. -/
noncomputable def margin (s : ℝ) : ℕ := ⌈s⌉₊ - 1

/-- **The raise of the strategy.** For $s > 1$, $m = \lceil s \rceil - 1$ and $r \ge 1$ units left
above the high bid, the raise is $((r - 1) \bmod m) + 1$, the least raise after which the number of
units left is a multiple of $m$.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986). -/
noncomputable def raiseBy (s : ℝ) (r : ℕ) : ℕ := (r - 1) % margin s + 1

/-- **The payoff vector of the strategy at a position.** Let $s$ be the prize,
$m = \lceil s \rceil - 1$, $l$ the standing bid of the bidder to move, $h$ the high bid of the other
bidder, $r$ the number of units left above it, and $k = ((r - 1) \bmod m) + 1$. If $r \ge 1$ and
$h + k \le l + m$, the bidder to move gets $s - (h + k)$ and the other bidder $-h$, the payoffs of a
raise to $h + k$ that is not answered; otherwise the payoffs are those of a pass.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986). -/
noncomputable def dollarOutcome (s : ℝ) (r : ℕ) (mover : Fin 2) (l h : ℕ) (i : Fin 2) : ℝ :=
  if 1 ≤ r ∧ h + raiseBy s r ≤ l + margin s then
    (if i = mover then s - (h + raiseBy s r : ℕ) else -(h : ℝ))
  else passPayoff s mover l h i

/-! ### Unfolding the tree -/

/-- **One step of the dollar auction.** For every prize $s$, every number $r$ of units left, every
bidder to move and all bids $l$ and $h$, the position is a node of that bidder with $r + 1$ actions:
the action $0$ ends the auction with the payoffs of a pass, and an action $k \ge 1$ leads to the
position of the other bidder with standing bid $h$, high bid $h + k$ and $r - k$ units left.

Source: derived here. -/
theorem auctionFrom_eq (s : ℝ) (r : ℕ) (mover : Fin 2) (l h : ℕ) :
    auctionFrom s r mover l h = .node mover fun k : Fin (r + 1) =>
      if _hk : (k : ℕ) = 0 then .leaf (passPayoff s mover l h)
      else auctionFrom s (r - k) (mover + 1) h (h + k) := by
  rw [auctionFrom]

-- Every profile of a leaf reaches that leaf.
private theorem outcome_of_eq_leaf {t : PerfectInfoGame (Fin 2)} {p : Fin 2 → ℝ}
    (ht : t = .leaf p) (τ : Profile t) : τ.outcome = p := by
  subst ht
  cases τ
  rfl

-- The leaf profile is a backward-induction profile reaching the leaf.
private theorem exists_of_eq_leaf {t : PerfectInfoGame (Fin 2)} {p : Fin 2 → ℝ}
    (ht : t = .leaf p) : ∃ τ : Profile t, IsBackwardInduction τ ∧ τ.outcome = p := by
  subst ht
  exact ⟨.leaf p, .leaf p, rfl⟩

/-! ### Arithmetic of the strategy -/

-- The margin is positive and below `s`, and every larger natural number is at least `s`.
private theorem margin_facts {s : ℝ} (hs : 1 < s) :
    1 ≤ margin s ∧ (margin s : ℝ) < s ∧ ∀ n : ℕ, margin s < n → s ≤ n := by
  have h1 : 1 < ⌈s⌉₊ := Nat.lt_ceil.2 (by exact_mod_cast hs)
  have h2 : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨by unfold margin; omega, ?_, fun n hn => ?_⟩
  · unfold margin
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  · have : ⌈s⌉₊ ≤ n := by unfold margin at hn; omega
    exact (Nat.le_ceil s).trans (by exact_mod_cast this)

-- After the raise `raiseBy`, the next mover passes; after a smaller raise, the next mover raises.
private theorem raiseBy_facts {s : ℝ} {r : ℕ} (hm : 1 ≤ margin s) (hr : 1 ≤ r) :
    raiseBy s r ≤ r ∧ raiseBy s r ≤ margin s ∧
    ¬ (1 ≤ r - raiseBy s r ∧ raiseBy s r + raiseBy s (r - raiseBy s r) ≤ margin s) ∧
    ∀ k, 1 ≤ k → k < raiseBy s r → 1 ≤ r - k ∧ k + raiseBy s (r - k) ≤ margin s := by
  unfold raiseBy
  generalize margin s = m at *
  have hdiv := Nat.mod_add_div (r - 1) m
  have hlt := Nat.mod_lt (r - 1) (by omega : 0 < m)
  set ρ := (r - 1) % m
  set q := (r - 1) / m
  refine ⟨by omega, by omega, ?_, fun k hk1 hk => ?_⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, q = Q + 1 := ⟨q - 1, by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h] at hdiv; omega
      · omega⟩
    rw [hQ, mul_add, mul_one] at hdiv
    have hsplit : r - (ρ + 1) - 1 = (m - 1) + m * Q := by omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h2
    omega
  · have hsplit : r - k - 1 = (ρ - k) + m * q := by omega
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### The mover's choice -/

-- The mover's payoff after a raise by `k ≥ 1`, when the next position ends as `dollarOutcome`.
private theorem dollarOutcome_child {s : ℝ} {r k : ℕ} (hk : k ≠ 0) (mover : Fin 2) (h : ℕ) :
    dollarOutcome s (r - k) (mover + 1) h (h + k) mover =
      if 1 ≤ r - k ∧ h + k + raiseBy s (r - k) ≤ h + margin s then -((h + k : ℕ) : ℝ)
      else s - ((h + k : ℕ) : ℝ) := by
  have hne : mover ≠ mover + 1 := by fin_cases mover <;> decide
  unfold dollarOutcome passPayoff
  split_ifs <;> simp_all

-- The position after the raise `raiseBy` ends as the outcome of that raise.
private theorem dollarOutcome_after_raise {s : ℝ} {r : ℕ} (mover : Fin 2) (l h : ℕ)
    (hpass : ¬ (1 ≤ r - raiseBy s r ∧ h + raiseBy s r + raiseBy s (r - raiseBy s r) ≤
      h + margin s))
    (hraise : 1 ≤ r ∧ h + raiseBy s r ≤ l + margin s) :
    dollarOutcome s (r - raiseBy s r) (mover + 1) h (h + raiseBy s r) =
      dollarOutcome s r mover l h := by
  have hne : mover ≠ mover + 1 := by fin_cases mover <;> decide
  funext i
  have hk : h + raiseBy s r ≠ 0 := by unfold raiseBy; omega
  unfold dollarOutcome passPayoff
  rw [ite_eq_right hpass, ite_eq_left hraise]
  fin_cases mover <;> fin_cases i <;> simp_all

-- The choice of the strategy as an action: raise by `raiseBy s r` or pass.
private noncomputable def choice (s : ℝ) (r l h : ℕ) : Fin (r + 1) :=
  if hc : 1 ≤ r ∧ h + raiseBy s r ≤ l + margin s then
    ⟨raiseBy s r, by unfold raiseBy; have := Nat.mod_le (r - 1) (margin s); omega⟩
  else 0

-- The mover's values: passing is worth `-l`, a raise by `k ≥ 1` is worth `V k`. The choice is
-- at least as good as every action, and strictly better when `s` is not an integer.
private theorem choice_best {s : ℝ} (hs : 1 < s) {r l h : ℕ} (hlh : l ≤ h)
    (V : Fin (r + 1) → ℝ) (hV0 : V 0 = -(l : ℝ))
    (hV : ∀ k : Fin (r + 1), (k : ℕ) ≠ 0 → V k =
      if 1 ≤ r - k ∧ h + k + raiseBy s (r - k) ≤ h + margin s then -((h + k : ℕ) : ℝ)
      else s - ((h + k : ℕ) : ℝ)) :
    (∀ k, V k ≤ V (choice s r l h)) ∧
      ((∀ n : ℕ, (n : ℝ) ≠ s) → ∀ k, k ≠ choice s r l h → V k < V (choice s r l h)) := by
  obtain ⟨hm1, -, hmge⟩ := margin_facts hs
  -- a raise to a bid that the next mover answers is worse than passing
  have hlose : ∀ k : ℕ, k ≠ 0 → -((h + k : ℕ) : ℝ) < -(l : ℝ) := by
    intro k hk
    have : (l : ℝ) < ((h + k : ℕ) : ℝ) := by exact_mod_cast (by omega : l < h + k)
    linarith
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · -- no raise is possible
    subst hr0
    have hk : ∀ k : Fin (0 + 1), k = 0 := fun k => Fin.ext (by omega)
    have hc : choice s 0 l h = 0 := hk _
    refine ⟨fun k => by rw [hk k, hc], fun _ k hk' => absurd (hk k) (by rwa [hc] at hk')⟩
  obtain ⟨hkr, hkm, hpass, hraise⟩ := raiseBy_facts (s := s) hm1 hr0
  have hks0 : raiseBy s r ≠ 0 := by unfold raiseBy; omega
  -- the value of the raise `raiseBy s r`
  have hVks : ∀ k : Fin (r + 1), (k : ℕ) = raiseBy s r →
      V k = s - ((h + raiseBy s r : ℕ) : ℝ) := by
    intro k hk
    rw [hV k (by omega), hk, ite_eq_right]
    intro h'
    exact hpass ⟨h'.1, by omega⟩
  -- every other raise is worse than passing or than the raise `raiseBy s r`
  have hother : ∀ k : Fin (r + 1), (k : ℕ) ≠ 0 → (k : ℕ) ≠ raiseBy s r →
      V k < -(l : ℝ) ∨ V k < s - ((h + raiseBy s r : ℕ) : ℝ) := by
    intro k hk0 hkks
    rw [hV k hk0]
    by_cases hlt : (k : ℕ) < raiseBy s r
    · have := hraise k (by omega) hlt
      rw [ite_eq_left ⟨this.1, by omega⟩]
      exact Or.inl (hlose k hk0)
    · split_ifs
      · exact Or.inl (hlose k hk0)
      · right
        have : ((h + raiseBy s r : ℕ) : ℝ) < ((h + k : ℕ) : ℝ) := by exact_mod_cast (by omega)
        linarith
  have hlt1 : raiseBy s r < r + 1 := by omega
  by_cases hc : 1 ≤ r ∧ h + raiseBy s r ≤ l + margin s
  · -- the raise is strictly better than passing
    have hch : choice s r l h = ⟨raiseBy s r, hlt1⟩ := by
      unfold choice; rw [dite_eq_left hc]
    have hgain : -(l : ℝ) < s - ((h + raiseBy s r : ℕ) : ℝ) := by
      have h1 : ((h + raiseBy s r : ℕ) : ℝ) ≤ l + margin s := by exact_mod_cast hc.2
      have h2 := (margin_facts hs).2.1
      linarith
    rw [hch, hVks ⟨raiseBy s r, hlt1⟩ rfl]
    have hall : ∀ k : Fin (r + 1), k ≠ ⟨raiseBy s r, hlt1⟩ →
        V k < s - ((h + raiseBy s r : ℕ) : ℝ) := by
      intro k hk
      have hkks : (k : ℕ) ≠ raiseBy s r := fun h' => hk (Fin.ext h')
      by_cases hk0 : (k : ℕ) = 0
      · rw [show k = 0 from Fin.ext hk0, hV0]; exact hgain
      · rcases hother k hk0 hkks with h' | h' <;> linarith
    refine ⟨fun k => ?_, fun _ k hk => hall k hk⟩
    by_cases hk : k = ⟨raiseBy s r, hlt1⟩
    · rw [hk, hVks ⟨raiseBy s r, hlt1⟩ rfl]
    · exact (hall k hk).le
  · -- passing is at least as good as the raise, strictly when `s` is not an integer
    have hch : choice s r l h = 0 := by
      unfold choice; rw [dite_eq_right hc]
    have hge : margin s < h + raiseBy s r - l := by omega
    have hcast : ((h + raiseBy s r : ℕ) : ℝ) = l + ((h + raiseBy s r - l : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hle : s - ((h + raiseBy s r : ℕ) : ℝ) ≤ -(l : ℝ) := by
      have := hmge _ hge; rw [hcast]; linarith
    rw [hch, hV0]
    have hstrict : (∀ n : ℕ, (n : ℝ) ≠ s) → s - ((h + raiseBy s r : ℕ) : ℝ) < -(l : ℝ) := by
      intro hint
      have h1 := hmge _ hge
      have h2 : s < ((h + raiseBy s r - l : ℕ) : ℝ) :=
        lt_of_le_of_ne h1 (fun h' => hint _ h'.symm)
      rw [hcast]; linarith
    refine ⟨fun k => ?_, fun hint k hk => ?_⟩
    · by_cases hk0 : (k : ℕ) = 0
      · rw [show k = 0 from Fin.ext hk0, hV0]
      · by_cases hkks : (k : ℕ) = raiseBy s r
        · rw [hVks k hkks]; exact hle
        · rcases hother k hk0 hkks with h' | h' <;> linarith
    · have hk0 : (k : ℕ) ≠ 0 := fun h' => hk (Fin.ext h')
      by_cases hkks : (k : ℕ) = raiseBy s r
      · rw [hVks k hkks]; exact hstrict hint
      · rcases hother k hk0 hkks with h' | h'
        · exact h'
        · linarith [hstrict hint]

-- The outcome of the chosen action is `dollarOutcome`.
private theorem outcome_choice {s : ℝ} (hs : 1 < s) {r : ℕ} (mover : Fin 2) (l h : ℕ)
    (W : Fin (r + 1) → Fin 2 → ℝ) (hW0 : W 0 = passPayoff s mover l h)
    (hW : ∀ k : Fin (r + 1), (k : ℕ) ≠ 0 →
      W k = dollarOutcome s (r - k) (mover + 1) h (h + k)) :
    W (choice s r l h) = dollarOutcome s r mover l h := by
  by_cases hc : 1 ≤ r ∧ h + raiseBy s r ≤ l + margin s
  · obtain ⟨hm1, -, -⟩ := margin_facts hs
    obtain ⟨hkr, -, hpass, -⟩ := raiseBy_facts (s := s) hm1 hc.1
    have hch : choice s r l h = ⟨raiseBy s r, by omega⟩ := by
      unfold choice; rw [dite_eq_left hc]
    rw [hch, hW _ (by unfold raiseBy; simp)]
    exact dollarOutcome_after_raise mover l h (fun h' => hpass ⟨h'.1, by omega⟩) hc
  · have hch : choice s r l h = 0 := by unfold choice; rw [dite_eq_right hc]
    rw [hch, hW0]
    funext i
    unfold dollarOutcome
    rw [ite_eq_right hc]

/-! ### Backward induction -/

-- Every backward-induction profile of a position reached with `l ≤ h` ends as `dollarOutcome`
-- when `s` is not an integer.
private theorem outcome_eq_aux {s : ℝ} (hs : 1 < s) (hint : ∀ n : ℕ, (n : ℝ) ≠ s) :
    ∀ (r : ℕ) (mover : Fin 2) (l h : ℕ), l ≤ h → ∀ t : PerfectInfoGame (Fin 2),
      t = auctionFrom s r mover l h → ∀ τ : Profile t, IsBackwardInduction τ →
        τ.outcome = dollarOutcome s r mover l h := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro mover l h hlh t ht τ hτ
  rw [auctionFrom_eq] at ht
  subst ht
  cases hτ with
  | node hopt hsub =>
  rename_i a sub
  have hW0 : (sub 0).outcome = passPayoff s mover l h := outcome_of_eq_leaf (by simp) _
  have hW : ∀ k : Fin (r + 1), (k : ℕ) ≠ 0 →
      (sub k).outcome = dollarOutcome s (r - k) (mover + 1) h (h + k) := fun k hk =>
    ih (r - k) (by have := k.isLt; omega) (mover + 1) h (h + k) (by omega) _
      (by simp [hk]) (sub k) (hsub k)
  have hbest := choice_best hs hlh (fun k => (sub k).outcome mover)
    (by rw [hW0]; simp [passPayoff])
    (fun k hk => by rw [hW k hk, dollarOutcome_child hk])
  have ha : a = choice s r l h := by
    by_contra hne
    exact absurd (hopt (choice s r l h)) (not_le.2 (hbest.2 hint a hne))
  change (sub a).outcome = _
  rw [ha]
  exact outcome_choice hs mover l h (fun k => (sub k).outcome) hW0 hW

-- A backward-induction profile that follows the strategy, passing when indifferent.
private theorem exists_aux {s : ℝ} (hs : 1 < s) :
    ∀ (r : ℕ) (mover : Fin 2) (l h : ℕ), l ≤ h → ∀ t : PerfectInfoGame (Fin 2),
      t = auctionFrom s r mover l h → ∃ τ : Profile t, IsBackwardInduction τ ∧
        τ.outcome = dollarOutcome s r mover l h := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro mover l h hlh t ht
  rw [auctionFrom_eq] at ht
  subst ht
  set child : Fin (r + 1) → PerfectInfoGame (Fin 2) := fun k =>
    if hk : (k : ℕ) = 0 then .leaf (passPayoff s mover l h)
    else auctionFrom s (r - k) (mover + 1) h (h + k) with hchild
  have hex : ∀ k : Fin (r + 1), ∃ τ : Profile (child k), IsBackwardInduction τ ∧
      τ.outcome = if (k : ℕ) = 0 then passPayoff s mover l h
        else dollarOutcome s (r - k) (mover + 1) h (h + k) := by
    intro k
    by_cases hk : (k : ℕ) = 0
    · rw [ite_eq_left hk]
      exact exists_of_eq_leaf (dite_eq_left hk)
    · rw [ite_eq_right hk]
      exact ih (r - k) (by have := k.isLt; omega) (mover + 1) h (h + k) (by omega) _
        (dite_eq_right hk)
  choose sub hsub hout using hex
  have hW0 : (sub 0).outcome = passPayoff s mover l h := by
    rw [hout]; exact ite_eq_left rfl
  have hW : ∀ k : Fin (r + 1), (k : ℕ) ≠ 0 →
      (sub k).outcome = dollarOutcome s (r - k) (mover + 1) h (h + k) := fun k hk => by
    rw [hout, ite_eq_right hk]
  have hbest := choice_best hs hlh (fun k => (sub k).outcome mover)
    (by rw [hW0]; simp [passPayoff])
    (fun k hk => by rw [hW k hk, dollarOutcome_child hk])
  refine ⟨.node mover child (choice s r l h) sub, .node hbest.1 hsub, ?_⟩
  exact outcome_choice hs mover l h (fun k => (sub k).outcome) hW0 hW

/-- **For a prize $s > 1$ that is not an integer, every backward-induction profile of a position of
the dollar auction with $l \le h$ ends with the payoffs of the strategy.** Let $s > 1$ not be an
integer, $m = \lceil s \rceil - 1$, and consider the position in which the bidder to move has the
standing bid $l$ and faces the high bid $h \ge l$ with $r$ units left. Let
$k = ((r - 1) \bmod m) + 1$. Then every backward-induction profile ends with $s - (h + k)$ for the
bidder to move and $-h$ for the other bidder when $r \ge 1$ and $h + k \le l + m$, and with the
payoffs of a pass otherwise.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986). Derived here: the statement at every position, with its proof. -/
theorem outcome_eq_of_isBackwardInduction {s : ℝ} (hs : 1 < s) (hint : ∀ n : ℕ, (n : ℝ) ≠ s)
    {r : ℕ} {mover : Fin 2} {l h : ℕ} (hlh : l ≤ h) (τ : Profile (auctionFrom s r mover l h))
    (hτ : IsBackwardInduction τ) : τ.outcome = dollarOutcome s r mover l h :=
  outcome_eq_aux hs hint r mover l h hlh _ rfl τ hτ

/-- **For every prize $s > 1$, some backward-induction profile of a position of the dollar auction
with $l \le h$ ends with the payoffs of the strategy.** Let $s > 1$, $m = \lceil s \rceil - 1$, and
consider the position in which the bidder to move has the standing bid $l$ and faces the high bid
$h \ge l$ with $r$ units left. Let $k = ((r - 1) \bmod m) + 1$. Then some backward-induction profile
ends with $s - (h + k)$ for the bidder to move and $-h$ for the other bidder when $r \ge 1$ and
$h + k \le l + m$, and with the payoffs of a pass otherwise. The proof takes the profile in which a
bidder who is indifferent passes.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986). Derived here: the statement at every position, with its proof. -/
theorem exists_isBackwardInduction_outcome_eq {s : ℝ} (hs : 1 < s) (r : ℕ) (mover : Fin 2)
    {l h : ℕ} (hlh : l ≤ h) : ∃ τ : Profile (auctionFrom s r mover l h),
      IsBackwardInduction τ ∧ τ.outcome = dollarOutcome s r mover l h :=
  exists_aux hs r mover l h hlh _ rfl

/-- **For $s > 1$ and $b \ge 1$, the payoffs of the strategy at the start are $(s - x^*, 0)$ with
$x^* = ((b - 1) \bmod (\lceil s \rceil - 1)) + 1$.** At the start both standing bids are $0$ and $b$
units are left, so the raise is $x^* \le \lceil s \rceil - 1$, and the other bidder pays nothing.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986), for the first bid. Derived here: this form and its proof. -/
theorem dollarOutcome_start {s : ℝ} (hs : 1 < s) {b : ℕ} (hb : 1 ≤ b) :
    dollarOutcome s b 0 0 0 = fun i => if i = 0 then s - ((b - 1) % margin s + 1 : ℕ) else 0 := by
  obtain ⟨hm1, -, -⟩ := margin_facts hs
  have hle : raiseBy s b ≤ margin s := (raiseBy_facts (s := s) hm1 hb).2.1
  funext i
  unfold dollarOutcome
  rw [ite_eq_left ⟨hb, by omega⟩]
  fin_cases i <;> simp [raiseBy]

/-- **For $s > 1$ and $b \ge 1$, the dollar auction ends with the payoffs $(s - x^*, 0)$ of a first
bid $x^* = ((b - 1) \bmod (\lceil s \rceil - 1)) + 1$ that is not answered: in every
backward-induction profile when $s$ is not an integer, and in some subgame-perfect one for every
$s$.** Let $s > 1$ be the prize and $b \ge 1$ the budget of both bidders. Then:

1. if $s$ is not an integer, every backward-induction profile ends with the payoffs $(s - x^*, 0)$;
2. for every $s > 1$, some backward-induction profile, which is subgame perfect, ends with these
   payoffs.

Source: in substance B. O'Neill, *International escalation and the dollar auction*, Journal of
Conflict Resolution 30 (1986), for the first bid. Derived here: the separation of the two cases, and
the proofs. -/
theorem dollarAuction_outcome {s : ℝ} (hs : 1 < s) {b : ℕ} (hb : 1 ≤ b) :
    ((∀ n : ℕ, (n : ℝ) ≠ s) → ∀ τ : Profile (dollarAuction s b), IsBackwardInduction τ →
      τ.outcome = fun i => if i = 0 then s - ((b - 1) % margin s + 1 : ℕ) else 0) ∧
    ∃ τ : Profile (dollarAuction s b), IsBackwardInduction τ ∧ IsSubgamePerfect τ ∧
      τ.outcome = fun i => if i = 0 then s - ((b - 1) % margin s + 1 : ℕ) else 0 := by
  refine ⟨fun hint τ hτ => ?_, ?_⟩
  · rw [← dollarOutcome_start hs hb]
    exact outcome_eq_of_isBackwardInduction hs hint le_rfl τ hτ
  · obtain ⟨τ, hτ, hout⟩ : ∃ τ : Profile (dollarAuction s b), IsBackwardInduction τ ∧
        τ.outcome = dollarOutcome s b 0 0 0 :=
      exists_isBackwardInduction_outcome_eq hs b 0 (l := 0) (h := 0) le_rfl
    exact ⟨τ, hτ, hτ.isSubgamePerfect, by rw [hout, dollarOutcome_start hs hb]⟩

end MathlibExt.GameTheory.DollarAuction
