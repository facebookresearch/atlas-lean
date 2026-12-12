/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Reversal by common top grades under median deletion -/

@[expose] public section
namespace MathlibExt.GameTheory.CommonPraiseReversal

/-- **Grade examined at one stage of lower-median deletion.** Use grades zero, one and
two from worst to best. Among $2h+1$ ballots, $b$ are bottom grades and $a$ are top
grades. Repeatedly read and delete the lower median of the sorted list. Starting at
stage zero this visits the middle, its left neighbor, its right neighbor, and then the
next pair in that order. The function reads the resulting original position at stages
$t<2h+1$. Index subtraction on natural numbers takes the nonnegative difference.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes a voting
rule as an outcome from reports. The three-grade tie-breaking readout is defined here. -/
def grade (h b a t : ℕ) :=
  let j := if t % 2=0 then h + t / 2 else h - (t + 1) / 2
  if j<b then 0 else if j<2 * h + 1 - a then 1 else 2

/-- **Identical praise for both candidates can reverse a middle-median comparison.** In
an odd electorate of size $2h+1$, candidate A has fewer bottom grades and fewer top
grades than B; B has $b$ bottom and $a$ top grades, each at most $h$. Add $k$ pairs of
voters grading both candidates top, with $a+k≤h$ so the initial medians stay middle.
The earliest differing deletion index is the smaller of $2(h+k)+1-2b$ and
$2(h+k)+2-2(a+2k)$. The first index is odd and decides for A when $a+2k≤b$; otherwise
the second is earlier and decides for B. If A initially wins, the first reversing
number of pairs is $\lfloor(b-a)/2\rfloor+1$, provided the median-preserving allowance
reaches it. All differences of natural counts are truncated at zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns choosing
an outcome from preferences. The shared-top reversal threshold is derived here. -/
theorem reversal (h b a l u : ℕ) (lessBad : l < b) (lessGood : u < a)
    (low : b ≤ h) (high : a ≤ h) :
    let first := fun k => min (2 * (h + k) + 1 - 2 * b) (2 * (h + k) + 2 - 2 * (a + 2 * k))
    let A := fun k => grade (h + k) l (u + 2 * k); let B := fun k => grade (h + k) b (a + 2 * k)
    let win := fun k => B k (first k) < A k (first k)
    (∀ k, a + k ≤ h → IsLeast {t | t < 2 * (h + k) + 1 ∧ A k t ≠ B k t} (first k) ∧
      (win k ↔ a + 2 * k ≤ b) ∧ (A k (first k) < B k (first k) ↔ b < a + 2 * k)) ∧
      (a ≤ b → let K := (b - a) / 2 + 1
        ((∃ k, a + k ≤ h ∧ ¬win k) ↔ a + K ≤ h) ∧
        (a + K ≤ h → IsLeast {k | a + k ≤ h ∧ ¬win k} K)) := by
  intro first A B win
  have localLaw k (hk : a + k ≤ h) :
      IsLeast {t | t < 2 * (h + k) + 1 ∧ A k t ≠ B k t} (first k) ∧
        (win k ↔ a + 2 * k ≤ b) ∧ (A k (first k) < B k (first k) ↔ b < a + 2 * k) := by
    let L := 2 * (h + k) + 1 - 2 * b; let U := 2 * (h + k) + 2 - 2 * (a + 2 * k)
    have e : first k=min L U := rfl
    have prior t (lt : t < first k) : A k t=B k t := by
      have tl := lt_of_lt_of_le lt (e ▸ min_le_left ..)
      have tu := lt_of_lt_of_le lt (e ▸ min_le_right ..)
      dsimp [A, B, grade]; dsimp [L, U] at tl tu; split_ifs <;> omega
    have limit : first k < 2 * (h + k) + 1 := by
      rw [e]; apply lt_of_le_of_lt (min_le_left ..); dsimp [L]; omega
    by_cases favors : a + 2 * k ≤ b
    · have Lfirst : first k=L := by rw [e]; apply min_eq_left; dsimp [L, U]; omega
      have av : A k (first k)=1 := by rw [Lfirst]; dsimp [A, grade, L]; split_ifs <;> omega
      have bv : B k (first k)=0 := by rw [Lfirst]; dsimp [B, grade, L]; split_ifs <;> omega
      refine ⟨⟨⟨limit, by rw [av, bv]; decide⟩, ?_⟩, ?_, ?_⟩
      · intro t ht; exact le_of_not_gt (fun z => ht.2 (prior t z))
      · dsimp only [win]; rw [av, bv]; omega
      · rw [av, bv]; omega
    · have Ufirst : first k=U := by rw [e]; apply min_eq_right; dsimp [L, U]; omega
      have av : A k (first k)=1 := by rw [Ufirst]; dsimp [A, grade, U]; split_ifs <;> omega
      have bv : B k (first k)=2 := by rw [Ufirst]; dsimp [B, grade, U]; split_ifs <;> omega
      refine ⟨⟨⟨limit, by rw [av, bv]; decide⟩, ?_⟩, ?_, ?_⟩
      · intro t ht; exact le_of_not_gt (fun z => ht.2 (prior t z))
      · dsimp only [win]; rw [av, bv]; omega
      · rw [av, bv]; omega
  refine ⟨localLaw, ?_⟩; intro start K
  have law k (hk : a + k ≤ h) : ¬win k ↔ K ≤ k := by rw [(localLaw k hk).2.1]; dsimp [K]; omega
  constructor
  · constructor
    · rintro ⟨k, hk, no⟩; have := (law k hk).1 no; omega
    · intro hk; exact ⟨K, hk, (law K hk).2 le_rfl⟩
  · intro hk; refine ⟨⟨hk, (law K hk).2 le_rfl⟩, ?_⟩; rintro k ⟨ok, no⟩; exact (law k ok).1 no

end MathlibExt.GameTheory.CommonPraiseReversal
