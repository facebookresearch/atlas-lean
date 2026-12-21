/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Team selection with a shuffled quota deck

A red card awards the pick to the maximizing captain and a blue card to the minimizing captain.
Drawing without replacement changes the odds for the next turn. The payoff can depend on the
entire first team, not just a sum of individual scores.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of
Theorem 9.2.1
to be extended to a balanced roster, with one card per player and equal initial color counts.
It does not state a fixed-cardinality mean formula. The value and optimal-pick results below
are proved here. -/

@[expose] public section

namespace MathlibExt.GameTheory.BalancedCaptains

open Finset

variable {α : Type*} [DecidableEq α]

/-- **Value of selection with a shuffled deck.**
From finite first-team holdings $A$ and finite available roster $R$ of a common item type,
draw from $r$ red and $b$ blue cards without replacement. The counts are natural numbers.
The captain whose color is drawn chooses one available item after seeing the color; red maximizes
and blue minimizes the real terminal payoff $f$ of red's holdings. The chosen item and the
drawn card are both removed. If $r+b>0$, the
probabilities of the two colors are $r/(r+b)$ and $b/(r+b)$; an absent color gives no turn.
A red pick is added to $A$. Play stops if either the deck or roster is exhausted. The captains
know the past draws and choices but not the unexposed cards' order. In the team game
$A$ and $R$ are disjoint; the recursion also permits overlaps and never removes items from $A$.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of
Theorem 9.2.1
to be extended to a balanced roster, with one card per player and equal initial color counts.
The recursive game for arbitrary holdings and card counts, including the convention for
exhaustion, is defined here; the value results are proved here. -/
noncomputable def value (f : Finset α → ℝ) (A R : Finset α) (r b : ℕ) : ℝ :=
  if hn : R.Nonempty then
    if r + b = 0 then f A else
      ((r : ℝ) * R.attach.sup' (attach_nonempty_iff.mpr hn) (fun i =>
        value f (insert i.val A) (R.erase i.val) (r - 1) b) +
       (b : ℝ) * R.attach.inf' (attach_nonempty_iff.mpr hn) (fun j =>
        value f A (R.erase j.val) r (b - 1))) / (r + b)
  else f A
termination_by R.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.prop _)

private def mass (f : Finset α → ℝ) (A R : Finset α) (r : ℕ) : ℝ :=
  ∑ S ∈ R.powersetCard r, f (A ∪ S)

private theorem mass_split (f : Finset α → ℝ) (A R : Finset α) (i : R) (r : ℕ) :
    mass f A R (r + 1) = mass f (insert i.val A) (R.erase i.val) r +
      mass f A (R.erase i.val) (r + 1) := by
  let D := R.erase i.val
  have hx : i.val ∉ D := notMem_erase _ _
  have avoid {s : Finset α} {k : ℕ} (hs : s ∈ D.powersetCard k) : i.val ∉ s :=
    fun h => hx ((mem_powersetCard.mp hs).1 h)
  have hd : Disjoint (D.powersetCard (r + 1)) ((D.powersetCard r).image (insert i.val)) := by
    apply disjoint_left.mpr
    intro s hs hi; obtain ⟨t, _, rfl⟩ := mem_image.mp hi
    exact avoid hs (mem_insert_self ..)
  have hinj : Set.InjOn (insert i.val) (D.powersetCard r : Set (Finset α)) := by
    intro s hs t ht he
    simpa only [erase_insert (avoid hs), erase_insert (avoid ht)] using
      congrArg (fun z : Finset α => z.erase i.val) he
  change (∑ S ∈ R.powersetCard (r + 1), f (A ∪ S)) = _
  conv_lhs => rw [← insert_erase i.prop]
  change (∑ S ∈ (insert i.val D).powersetCard (r + 1), f (A ∪ S)) = _
  rw [powersetCard_succ_insert hx, sum_union hd, sum_image hinj]
  simp only [mass, D, union_insert, insert_union, add_comm]

private theorem weighted_extremes {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u d : ι → ℝ) {r b v : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, r * u i + b * d i = v) : r * s.sup' hs u + b * s.inf' hs d = v := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hs u
  obtain ⟨j, hj, hf⟩ := exists_mem_eq_inf' hs d
  refine le_antisymm ?_ ?_
  · rw [he, ← h i hi]; gcongr; exact inf'_le d hi
  · rw [hf, ← h j hj]; gcongr; exact le_sup' u hj

private theorem succ_weights (n k b : ℕ) (hn : n = k + b + 1) :
    ((n.choose k : ℕ) : ℝ) * (n + 1) = ((n + 1).choose (k + 1) : ℝ) * (k + 1) ∧
    ((n.choose (k + 1) : ℕ) : ℝ) * (n + 1) = ((n + 1).choose (k + 1) : ℝ) * (b + 1) := by
  constructor
  · exact_mod_cast (mul_comm _ _).trans (Nat.add_one_mul_choose_eq n k)
  · have hh := Nat.choose_mul_succ_eq n (k + 1)
    rw [show n + 1 - (k + 1) = b + 1 by omega] at hh
    exact_mod_cast hh

private theorem weighted_div {r k c t : ℝ} (hc : c ≠ 0) (ht : t ≠ 0) (h : c * k = t * r)
    (x : ℝ) : r * (x / c) = k * (x / t) := by
  field_simp; linear_combination -x * h

private theorem mean_eq (f : Finset α → ℝ) (A R : Finset α) (r b : ℕ) (hc : r + b = R.card) :
    value f A R r b = mass f A R r / R.card.choose r := by
  by_cases hR : R.Nonempty
  · let u (i : R) := value f (insert i.val A) (R.erase i.val) (r - 1) b
    let d (i : R) := value f A (R.erase i.val) r (b - 1)
    have hpos := card_pos.mpr hR
    have hsum : r + b ≠ 0 := by omega
    have hreal : (r : ℝ) + b ≠ 0 := by exact_mod_cast hsum
    have pair (i : R) : (r : ℝ) * u i + b * d i =
        ((r : ℝ) + b) * (mass f A R r / R.card.choose r) := by
      let D := R.erase i.val
      have hD : D.card + 1 = R.card := card_erase_add_one i.prop
      cases r with
      | zero =>
        have hh := mean_eq f A D 0 (b - 1) (by omega)
        dsimp only [d, u]; change _ * _ + _ * value f A D 0 (b - 1) = _
        simp [hh, mass]
      | succ k =>
        cases b with
        | zero =>
          have hDk : D.card = k := by omega
          have hk : R.card = k + 1 := by omega
          have hh := mean_eq f (insert i.val A) D k 0 (by omega)
          dsimp only [u, d]; simp only [Nat.add_one_sub_one, Nat.cast_zero, zero_mul, add_zero]
          change _ * value f (insert i.val A) D k 0 = _
          have one (B E : Finset α) : mass f B E E.card / E.card.choose E.card = f (B ∪ E) := by
            simp [mass, powersetCard_self]
          have h₁ := one (insert i.val A) D; rw [hDk] at h₁
          have h₂ := one A R; rw [hk] at h₂
          have sets : insert i.val A ∪ D = A ∪ R := by
            rw [insert_union, ← union_insert, insert_erase i.prop]
          rw [hh, hDk, hk, h₁, h₂, sets]
        | succ b =>
          have hu := mean_eq f (insert i.val A) D k (b + 1) (by omega)
          have hd := mean_eq f A D (k + 1) b (by omega)
          have hw := succ_weights D.card k b (by omega)
          have c₁ : (D.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
          have c₂ : (D.card.choose (k + 1) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega)).ne'
          have c : (R.card.choose (k + 1) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.choose_pos (by omega)).ne'
          have he : ((k + 1 : ℕ) : ℝ) + (b + 1 : ℕ) = (D.card : ℝ) + 1 := by
            exact_mod_cast (by omega : k + 1 + (b + 1) = D.card + 1)
          simp only [u, d, Nat.add_one_sub_one]
          change _ * value f _ D k (b + 1) + _ * value f A D (k + 1) b = _
          rw [hu, hd, he, mass_split f A R i k]
          rw [hD] at hw
          rw [Nat.cast_succ, Nat.cast_succ, weighted_div c₁ c hw.1, weighted_div c₂ c hw.2]
          ring
    rw [value, dite_eq_left hR, ite_eq_right hsum]
    change ((r : ℝ) * R.attach.sup' _ u + b * R.attach.inf' _ d) / _ = _
    rw [weighted_extremes _ _ _ _ (Nat.cast_nonneg r) (Nat.cast_nonneg b) (fun i _ => pair i)]
    field_simp
  · have h := not_nonempty_iff_eq_empty.mp hR; subst R
    simp only [card_empty] at hc
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hc
    simp [value, mass]
termination_by R.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.prop _)

/-- **Value at any feasible quota position.**
Let $A$ be the finite red holdings and $R$ a finite set of available items, and let the red
captain receive an arbitrary real score $f$ of the final red holdings, with the opposite
payoff for blue. Draw without replacement from $r$ red and $b$ blue cards with $r+b=|R|$.
Each revealed card lets its captain choose any remaining item. The game's value is the mean
of $f(A\cup T)$ over all $r$-element subsets $T$ of $R$. Holdings and available items may
overlap in this formula; a legal team-selection position has them disjoint. Empty rosters
and exhausted colors are included.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of
Theorem 9.2.1
to be extended to a balanced roster, with one card per player and equal initial color counts.
It does not give the displayed value at an intermediate position. The uniform subset formula
with general remaining quotas, boundary cases and the overlap convention is proved here. -/
theorem value_eq_slice (f : Finset α → ℝ) (A R : Finset α) (r b : ℕ) (hc : r + b = R.card) :
    value f A R r b = (∑ T ∈ R.powersetCard r, f (A ∪ T)) / R.card.choose r :=
  mean_eq f A R r b hc

/-- **Balanced captains receive the uniform half-roster value.**
For a natural $n$, take a finite roster $S$ of $2n$ distinct items and shuffle a deck with
$n$ cards of each color uniformly. After each reveal the designated captain selects a remaining
item. Red maximizes the real payoff $f$ of red's final team and blue minimizes it. The opening
value is the equal-weight average of $f(T)$ over the $n$-element subsets $T$ of $S$, including
the empty team for $n=0$. This is a value statement, not a claim that every optimal pair of
policies produces uniformly distributed teams.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of
Theorem 9.2.1
to be extended to a balanced roster, with one card per player and equal initial color counts.
It does not state the half-roster average as a formula. That value for arbitrary real scores,
including the empty roster convention, is proved here. -/
theorem balanced_value (f : Finset α → ℝ) (S : Finset α) (n : ℕ) (hS : S.card = 2 * n) :
    value f ∅ S n n = (∑ T ∈ S.powersetCard n, f T) / (2 * n).choose n := by
  simpa [hS] using value_eq_slice f ∅ S n n (by omega)

/-- **The two captains agree on optimal available picks.**
Let $A$ be red's finite holdings and $R$ the finite remaining roster of the same item type.
Suppose the deck contains $r+1$ red and $b+1$ blue cards, with one card per remaining item.
For arbitrary real payoff $f$ on the final red team and any available $i$, choosing $i$ after a
red draw maximizes continuation value exactly when choosing it after a blue draw minimizes
continuation value. The comparison is with every available item and includes all ties. The
removed card is not replaced. In legal positions $A$ is disjoint from $R$; the formula also
holds when existing holdings are retained despite overlap.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors’ version of 13 December 2016, Exercise 9.1(b), pp. 176–177, asks for the proof of
Theorem 9.2.1
to be extended to a balanced roster, with one card per player and equal initial color counts.
It does not state the equivalence for arbitrary remaining quotas and all ties. The result for
both possible next colors at a feasible position is proved here. -/
theorem common_optimal_picks (f : Finset α → ℝ) (A R : Finset α) (r b : ℕ)
    (hc : (r + 1) + (b + 1) = R.card) (i : R) :
    (∀ j : R, value f (insert j.val A) (R.erase j.val) r (b + 1) ≤
      value f (insert i.val A) (R.erase i.val) r (b + 1)) ↔
    ∀ j : R, value f A (R.erase i.val) (r + 1) b ≤ value f A (R.erase j.val) (r + 1) b := by
  have card (s : R) : (R.erase s.val).card = r + b + 1 := by
    have := card_erase_add_one s.prop; omega
  have red (s : R) := mean_eq f (insert s.val A) (R.erase s.val) r (b + 1) (by rw [card]; omega)
  have blue (s : R) := mean_eq f A (R.erase s.val) (r + 1) b (by rw [card]; omega)
  have h₁ : (0 : ℝ) < (r + b + 1).choose r := by exact_mod_cast Nat.choose_pos (by omega)
  have h₂ : (0 : ℝ) < (r + b + 1).choose (r + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  simp only [red, blue, card, div_le_div_iff_of_pos_right h₁, div_le_div_iff_of_pos_right h₂]
  constructor <;> intro h j <;> linarith only [h j, mass_split f A R i r, mass_split f A R j r]

end MathlibExt.GameTheory.BalancedCaptains
