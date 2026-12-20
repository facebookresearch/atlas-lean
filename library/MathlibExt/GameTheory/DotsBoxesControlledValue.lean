/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# The controlled value of a Dots and Boxes component endgame

Only unopened components and as-yet unclaimed boxes are represented. A complete play records
which component is opened, how its boxes are shared, and who opens next. The initial controller
is committed to a policy; the opponent has no such commitment, even after obtaining control.

Source: Daniel Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), arXiv v2, July 16, 2019, §2, Theorem 2.1; [published offprint](https://web.ma.utexas.edu/users/allcock/research/dots.pdf), *International Journal of Game Theory*, same theorem number.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DotsBoxesControlledValue

open Multiset

/-- **Unopened chains and loops.**
A component is a three-box chain, a chain of $4+k$ boxes, or a loop of $4+2k$ boxes, with
$k$ any natural number. Thus repetitions in a finite multiset represent distinct components.

Source: Daniel Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §2, pp. 7–9 (component lengths). -/
inductive Component
  | three
  | chain (extra : ℕ)
  | loop (extraPairs : ℕ)
  deriving DecidableEq

open Component

/-- **Number of unclaimed boxes in a component.**
A three-chain contains three, a longer chain with parameter $k\in\mathbb N$ contains $4+k$,
and a loop with parameter $k\in\mathbb N$ contains $4+2k$.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §2 (size). -/
def boxes : Component → ℕ
  | three => 3
  | chain k => 4 + k
  | loop k => 4 + 2 * k

/-- **Boxes left for the opener by a control-preserving handout.**
On any chain of length at least three the opener gets two boxes; on any even loop of length at
least four the opener gets four. All remaining boxes in that opened component go to the controller.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §2, pp. 6–9 (handout). -/
def gift : Component → ℕ
  | loop _ => 4
  | _ => 2

/-- **Three component classes for counting the terminal bonus.**
The three classes distinguish a three-chain, any chain of length at least four, and any even
loop of length at least four. These labels do not count individual boxes.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §1, equation (1.2); the classification labels are used here. -/
inductive Kind | short | longer | ring deriving DecidableEq

/-- **Classify an unopened component for the score calculation.**
For a chain of at least three boxes or an even loop of at least four, distinguish length-three
chains from longer chains and from loops of any allowed length.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §1, equations (1.1)–(1.2); the classification map is used here. -/
def tag : Component → Kind
  | three => .short
  | chain _ => .longer
  | loop _ => .ring

/-- **Count components of a specified class with multiplicity.**
For a finite multiset of unopened long chains and even loops, and one of the three component
classes, count all occurrences with that class, including repeated lengths.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §1, equations (1.1)–(1.2) (component counts). -/
def num (g : Multiset Component) (i : Kind) := (g.map tag).count i

private lemma num_cons (c : Component) (g : Multiset Component) (i : Kind) :
    num (c ::ₘ g) i = num g i + if i = tag c then 1 else 0 := by simp [num, count_cons]

/-- **The terminal adjustment distinguishes four kinds of endgame.**
For a finite multiset of unopened long chains and even loops, the bonus is zero when empty,
eight for loops alone, six for a mixture of loops and three-chains with no longer chain,
and four in all other cases. Chains have at least three boxes and loops at least four.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §1, equation (1.2). -/
def terminalBonus (g : Multiset Component) : ℤ :=
  if num g .longer ≠ 0 then 4
  else if num g .ring = 0 then (if num g .short = 0 then 0 else 4)
  else if num g .short = 0 then 8 else 6

/-- **Controller's committed score formula.**
For any finite multiset of unopened chains of length at least three and even loops of length at
least four, take the total box count, subtract four per chain and eight per loop, and add the
terminal bonus. The result is a signed integer; it may be negative.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §1, equation (1.1). -/
def controlled (g : Multiset Component) : ℤ :=
  ((g.map boxes).sum : ℤ) - 4 * (num g .short + num g .longer : ℕ) -
    8 * (num g .ring : ℕ) + terminalBonus g

/-- **Decision to keep control after a component has been opened.**
For an opened component $C$ and a finite multiset $R$ of unopened components, retain control
exactly when the terminal bonus does not fall on removing $C$. All chains have length at least
three and all loops have even length at least four.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://web.ma.utexas.edu/users/allcock/research/dots.pdf), journal offprint, 2021, §2, control policy preceding Theorem 2.1; compared below with the [arXiv v2 rule](https://arxiv.org/abs/1811.10747v2), July 16, 2019. -/
def Keeps (c : Component) (r : Multiset Component) : Prop :=
  terminalBonus (c ::ₘ r) ≤ terminalBonus r

private lemma counts (g : Multiset Component) :
    num g .short + num g .longer + num g .ring = g.card := by
  induction g using Multiset.induction_on with
  | empty => rfl
  | cons c g ih => cases c <;> simp [num_cons, tag] <;> omega

private lemma only_threes (g : Multiset Component) :
    (∀ c ∈ g, c = three) ↔ num g .longer = 0 ∧ num g .ring = 0 := by
  induction g using Multiset.induction_on with
  | empty => simp [num]
  | cons c g ih => cases c <;> simp [ih, num_cons, tag]

/-- **The bonus test is exactly the last-component and last-loop rule.**
In a finite component endgame with chains of length at least three and even loops of length at
least four, the controller keeps control after opening $C$ iff some unopened component remains
and it is not the case that $C$ is a loop and every remaining component is a three-chain.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §2, p. 11 (policy preceding Theorem 2.1); equivalence to the [published rule](https://web.ma.utexas.edu/users/allcock/research/dots.pdf) is proved here. -/
theorem keeps_iff (c : Component) (r : Multiset Component) : Keeps c r ↔
    r ≠ 0 ∧ ¬ ((∃ k, c = loop k) ∧ ∀ x ∈ r, x = three) := by
  have hne : r ≠ 0 ↔ num r .short + num r .longer + num r .ring ≠ 0 := by
    rw [counts]; exact Multiset.card_eq_zero.not.symm
  rw [hne, only_threes]
  cases c <;> simp [Keeps, terminalBonus, num_cons, tag] <;> split_ifs <;> omega

private abbrev gain (c : Component) : ℤ := ((boxes c : ℤ) - gift c) - gift c

/-- **Attainable signed margins in complete component plays.**
For a finite multiset of three-or-longer chains and even four-or-longer loops, the Boolean is
true when the initial controller currently controls. The integer counts that player's new boxes
minus the opponent's. The opener chooses one multiset occurrence. A handout preserves roles;
taking every box reverses them. Only the initial controller follows the stated control policy;
the opponent may make either reply. When the initial controller must open, only identical
three-chains remain. No earlier scores enter the margin.

Source: Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), July 16, 2019, §2, Theorem 2.1 and proof (component plays and role changes); the attainable-score relation is defined here. -/
inductive Margin : Bool → Multiset Component → ℤ → Prop
  | done (b) : Margin b 0 0
  | retain {c r z} : Keeps c r → Margin true r z →
      Margin true (c ::ₘ r) ((((boxes c : ℤ) - gift c) - gift c) + z)
  | surrender {c r z} : ¬ Keeps c r → Margin false r z → Margin true (c ::ₘ r) (boxes c + z)
  | oppRetain {r z} : Margin false r z →
      Margin false (three ::ₘ r) (z - (((boxes three : ℤ) - gift three) - gift three))
  | oppTake {r z} : (∀ x ∈ r, x = three) → Margin true r z →
      Margin false (three ::ₘ r) (z - boxes three)

private lemma accounting (c : Component) (r : Multiset Component) :
    controlled (c ::ₘ r) = gain c + controlled r +
      terminalBonus (c ::ₘ r) - terminalBonus r := by
  cases c <;> simp [controlled, num_cons, tag, gift, gain] <;> ring

private lemma singleton_value (c : Component) : controlled (c ::ₘ 0) = boxes c := by
  cases c <;> simp [controlled, terminalBonus, num, tag, boxes, add_comm]

private lemma three_value (n : ℕ) : controlled (replicate n three) =
    if n = 0 then 0 else 4 - (n : ℤ) := by
  simp [controlled, terminalBonus, num, boxes, tag, count_replicate]; split_ifs <;> omega

private lemma special_value (k n : ℕ) (hn : n ≠ 0) :
    controlled (loop k ::ₘ replicate n three) = boxes (loop k) - (n : ℤ) - 2 := by
  simp [controlled, terminalBonus, num, boxes, tag, count_replicate, hn]; omega

-- When roles reverse on n positive three-chains, the original controller needs only the
-- lower bound -n-2. At n=1 the opponent can attain it by taking the three boxes.
private lemma attainable_lower {b g z} (p : Margin b g z) :
    (b = true → controlled g ≤ z) ∧ (b = false →
      (if g = 0 then 0 else -(g.card : ℤ) - 2) ≤ z) := by
  induction p with
  | done b => simp [controlled, terminalBonus, num]
  | @retain c r z hk _ ih =>
    refine ⟨fun _ => ?_, by simp⟩
    rw [accounting]; have h := ih.1 rfl; unfold Keeps at hk; dsimp [gain]; omega
  | @surrender c r z hk _ ih =>
    refine ⟨fun _ => ?_, by simp⟩
    by_cases hr : r = 0
    · subst r; rw [singleton_value]; have := ih.2 rfl; simp only [ite_true] at this; omega
    · obtain ⟨⟨k, rfl⟩, hall⟩ := Classical.not_not.mp (fun h => hk ((keeps_iff c r).mpr ⟨hr, h⟩))
      have h := ih.2 rfl
      rw [ite_eq_right hr] at h
      have eq := eq_replicate_of_mem hall
      have hv := special_value k r.card (by simpa using hr)
      rw [← eq] at hv
      rw [hv]; omega
  | @oppRetain r z _ ih =>
    refine ⟨by simp, fun _ => ?_⟩
    have h := ih.2 rfl
    simp [boxes, gift]; split_ifs at h <;> omega
  | @oppTake r z hr _ ih =>
    refine ⟨by simp, fun _ => ?_⟩
    have h := ih.1 rfl
    have hh := three_value r.card
    rw [← eq_replicate_of_mem hr] at hh
    rw [hh] at h
    simp [boxes]; split_ifs at h <;> omega

private lemma attain_keep (c : Component) (r : Multiset Component)
    (hb : terminalBonus (c ::ₘ r) = terminalBonus r) (p : Margin true r (controlled r)) :
    Margin true (c ::ₘ r) (controlled (c ::ₘ r)) := by
  rw [accounting, hb, add_sub_cancel_right]
  exact .retain hb.le p

private lemma attain_one (c : Component) : Margin true (c ::ₘ 0) (controlled (c ::ₘ 0)) := by
  rw [singleton_value, ← add_zero (boxes c : ℤ)]
  exact .surrender (by simp [keeps_iff]) (.done false)

private lemma attain (g : Multiset Component) : Margin true g (controlled g) := by
  induction g using Multiset.strongInductionOn with
  | _ g ih =>
    by_cases empty : g = 0
    · subst g; simpa [controlled, terminalBonus, num] using Margin.done true
    by_cases hl : ∃ k, loop k ∈ g
    · obtain ⟨k, h⟩ := hl
      obtain ⟨r, rfl⟩ := exists_cons_of_mem h
      by_cases hr : r = 0
      · subst r; exact attain_one _
      by_cases bonus : terminalBonus (loop k ::ₘ r) = terminalBonus r
      · exact attain_keep _ _ bonus (ih _ (lt_cons_self ..))
      have hall : ∀ x ∈ r, x = three := by
        apply (only_threes _).mpr
        simp [terminalBonus, num_cons, tag] at bonus
        split_ifs at bonus <;> omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show r.card ≠ 0 by simpa using hr)
      have eq : r = replicate (n + 1) three := (eq_replicate_of_mem hall).trans (by rw [hn])
      subst r
      -- One loop with one three-chain: open the loop. With at least two three-chains,
      -- open a chain instead and preserve the six-box terminal bonus.
      cases n with
      | zero =>
        rw [special_value _ _ (by decide)]
        have p : Margin false (replicate 1 three) (-3) := by
          simpa [replicate_succ, boxes] using (Margin.oppTake (by simp) (Margin.done true))
        have hk : ¬ Keeps (loop k) (replicate 1 three) := by simp [keeps_iff]
        convert Margin.surrender hk p using 1; push_cast; ring
      | succ n =>
        rw [replicate_succ, cons_swap] at ih ⊢
        apply attain_keep _ _ _ (ih _ (lt_cons_self ..))
        simp [terminalBonus, num, count_replicate, tag]
    · obtain ⟨c, hc⟩ := exists_mem_of_ne_zero empty
      obtain ⟨r, rfl⟩ := exists_cons_of_mem hc
      by_cases hr : r = 0
      · subst r; exact attain_one _
      have hnl : num r .ring = 0 := by
        apply count_eq_zero.mpr
        rintro hmem
        obtain ⟨x, hx, he⟩ := mem_map.mp hmem
        cases x with
        | loop k => exact hl ⟨k, mem_cons_of_mem hx⟩
        | _ => simp [tag] at he
      have hne := (card_pos.mpr hr)
      have hcount := counts r
      have hc : tag c ≠ .ring := by cases c <;> simp_all [tag]
      apply attain_keep _ _ _ (ih _ (lt_cons_self ..))
      cases c <;> simp_all [terminalBonus, num_cons, tag] <;> omega

/-- **The controlled value is the attained worst-case score margin.**
Let $G$ be any finite multiset of unopened chains of integer length at least three and loops of
even integer length at least four, starting level on score. If the initial controller uses the
control policy whenever in control, the minimum of that player's attainable signed margins is
$\mathrm{size}(G)-4\,\#\mathrm{chains}-8\,\#\mathrm{loops}+\mathrm{tb}(G)$. The informed opponent
chooses openings and, when roles reverse, may take all boxes or give a handout. The formula
does not assert optimality for an uncommitted controller or apply to arbitrary grid positions.

Source: Daniel Allcock, [*Best play in Dots and Boxes endgames*](https://arxiv.org/abs/1811.10747v2), v2, July 16, 2019, §2, Theorem 2.1, using (1.1)–(1.2); [journal offprint](https://web.ma.utexas.edu/users/allcock/research/dots.pdf), §2, Theorem 2.1. -/
theorem controlled_value (g : Multiset Component) : IsLeast {z | Margin true g z} (controlled g) :=
  ⟨attain g, fun _ hp => (attainable_lower hp).1 rfl⟩

end MathlibExt.GameTheory.DotsBoxesControlledValue
