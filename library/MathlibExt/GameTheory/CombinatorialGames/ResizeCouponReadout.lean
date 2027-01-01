/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Recovering a shared resizing menu from losing heap sizes -/

@[expose] public section
namespace MathlibExt.GameTheory.ResizeCouponReadout
open Finset

/-- **No move to a losing reply with the coupon still available.** For $K, q, r \in \mathbb N$,
a finite set $D$ of naturals and a relation $P$ on pairs of naturals, `noReply K D P q r` holds
exactly when all three conditions hold:
- $P(q, s)$ fails for every $s < r$;
- either $q = 0$, or $P(q-1, s)$ fails for every $s$ with $r < s < K$;
- either $q+r=0$, or no $d\in D$ gives a natural-number quotient $(qK+r)/d$ divisible by
  $K$. Here $n/0=0$, so a zero divisor in the menu makes this test fail when $q+r>0$.

When $r<K$ and all menu divisors are positive, read the heap $qK+r$ as row $q$, column $r$,
and $P$ as a proposed classification of losing positions with the shared coupon still available.
Ordinary moves remove 1 to $\min(K-1,qK+r)$ counters, reaching the smaller columns of row $q$
and, only if $q>0$, the larger columns of row $q-1$; on a nonempty heap one may instead spend
the coupon and divide the heap by some $d \in D$, rounding down, and such a move counts as reaching
a losing reply when the quotient is a multiple of $K$. The three conditions then say that no move
leaves a losing reply.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, gives bounded normal-play
subtraction. The shared resize action and row notation are defined here. -/
def noReply (K : ℕ) (D : Finset ℕ) (P : ℕ → ℕ → Prop) (q r : ℕ) :=
  (∀ s<r,¬P q s) ∧ (q=0 ∨ ∀ s<K, r<s → ¬P (q - 1) s) ∧
  (q + r=0 ∨ ∀ d ∈ D, ((q * K + r) / d) % K≠0)

/-- **A row's unique losing column reveals each newly available divisor.** Let
$K≥2$ and let the finite coupon menu contain only integers strictly between one
and $K$. Starting with column zero, in row $q$ replace the previous column by $q$
if $q$ belongs to the menu, and otherwise retain it. These and only these entries
satisfy the losing-position recursion: every other live heap has a move leaving
a losing reply. Consequently comparing consecutive losing columns identifies
exactly which divisors were offered, including on an empty menu.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, motivates the analysis of
losing heaps. The menu reconstruction and losing columns are derived here. -/
theorem rows (K : ℕ) (k : 2 ≤ K) (D : Finset ℕ) (menu : ∀ d ∈ D, 1 < d ∧ d < K) :
    let col := fun q : ℕ => Nat.rec 0 (fun i v => if i + 1 ∈ D then i + 1 else v) q
    (∀ q, col q<K) ∧ (∀ q, col q≠col (q + 1) ↔ q + 1 ∈ D) ∧
      ∀ P : ℕ → ℕ → Prop, (∀ q r, r<K → (P q r ↔ noReply K D P q r)) ↔
        ∀ q r, r<K → (P q r ↔ r=col q) := by
  intro col
  have step q : col (q + 1)=if q + 1 ∈ D then q + 1 else col q := rfl
  have bounds q : col q≤q ∧ col q<K := by
    induction q with
    | zero => change 0≤0 ∧ 0<K; omega
    | succ q ih => rw [step]; split_ifs with h <;> grind
  have above q d (hd : d ∈ D) (dq : d≤q) : d≤col q := by
    induction q with
    | zero => have v := (menu d hd).1; omega
    | succ q ih => rw [step]; split_ifs with h <;> grind
  have cut q r d (hr : r<K) (dd : d ∈ D) (zero : ((q * K + r) / d) % K=0) :
      ∃ t, q=t * d ∧ r<d := by
    let h := q * K + r; let t := (h / d) / K
    have dp := (menu d dd).1; have dl := (menu d dd).2
    have a := Nat.mod_add_div (h / d) K; change (h / d) % K=0 at zero; rw [zero, zero_add] at a
    change K * t=h / d at a
    have b := Nat.mod_add_div h d; rw [← a] at b
    have b' : h % d + (t * d) * K=q * K + r := by dsimp [h] at b ⊢; nlinarith only [b]
    have rem := Nat.mod_lt h (show 0<d by omega)
    refine ⟨t, ?_, ?_⟩
    · by_contra ne; rcases lt_or_gt_of_ne ne with lt|gt
      · have u := Nat.mul_le_mul_right K lt; rw [Nat.succ_mul] at u; omega
      · have u := Nat.mul_le_mul_right K gt; rw [Nat.succ_mul] at u; omega
    · by_contra! bad
      by_cases lt : q<t * d
      · have u := Nat.mul_le_mul_right K lt; rw [Nat.succ_mul] at u; omega
      by_cases gt : t * d<q
      · have u := Nat.mul_le_mul_right K gt; rw [Nat.succ_mul] at u; omega
      have eq : q=t * d := by omega
      rw [eq] at b'; omega
  let P0 := fun q r : ℕ => r=col q
  have rec0 q r (hr : r<K) : P0 q r ↔ noReply K D P0 q r := by
    dsimp only [P0, noReply]; constructor
    · rintro rfl; refine ⟨fun s lt => lt.ne, ?_, ?_⟩
      · cases q with
        | zero => exact Or.inl rfl
        | succ q => right; intro s _ lt; simp only [Nat.add_sub_cancel]; rw [step] at lt
                    split_ifs at lt <;> have b := (bounds q).1 <;> omega
      · by_cases z : q=0; · subst q; exact Or.inl rfl
        right; intro d hd bad; obtain ⟨t, qt, rd⟩ := cut _ _ _ (bounds q).2 hd bad
        have ge : d≤q := by rw [qt]; cases t <;> simp_all [Nat.succ_mul]
        exact (not_lt_of_ge (above q d hd ge)) rd
    · rintro ⟨same, prev, div⟩; have top : r≤col q := by by_contra! lt; exact same _ lt rfl
      by_contra ne; have lt : r<col q := lt_of_le_of_ne top ne
      cases q with
      | zero => change r<0 at lt; omega
      | succ q =>
        obtain z|no := prev; · omega
        simp only [Nat.add_sub_cancel] at no
        have prevle : col q≤r := by by_contra! bad; exact no _ (bounds q).2 bad rfl
        rw [step] at lt; split_ifs at lt with inMenu
        · obtain e|all := div; · omega
          have eq : ((q + 1) * K + r) / (q + 1)=K := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt]; omega
          exact all _ inMenu (by rw [eq, Nat.mod_self])
        · omega
  have ext (P Q : ℕ → ℕ → Prop) q r (cur : ∀ s<r, P q s ↔ Q q s)
      (prev : q≠0 → ∀ s<K, P (q - 1) s ↔ Q (q - 1) s) :
      noReply K D P q r ↔ noReply K D Q q r := by
    dsimp only [noReply]; apply and_congr
    · exact forall_congr' fun s => forall_congr' fun lt => not_congr (cur s lt)
    · apply and_congr _ Iff.rfl; by_cases z : q=0
      · simp [z]
      · simp only [z, false_or]; exact forall_congr' fun s => forall_congr' fun lt =>
          forall_congr' fun _ => not_congr (prev z s lt)
  refine ⟨fun q => (bounds q).2, ?_, ?_⟩
  · intro q; rw [step]; split_ifs <;> have v := (bounds q).1 <;> grind
  · intro P; constructor
    · intro valid q; induction q with
      | zero =>
        intro r; induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr; exact (valid 0 r hr).trans ((ext P P0 0 r
            (fun s lt => ih s lt (lt.trans hr)) (fun ne => False.elim (ne rfl))).trans
              (rec0 0 r hr).symm)
      | succ q older =>
        intro r; induction r using Nat.strong_induction_on with
        | ind r ih =>
          intro hr; exact (valid (q + 1) r hr).trans ((ext P P0 (q + 1) r
            (fun s lt => ih s lt (lt.trans hr)) (fun _ s lt => older s lt)).trans
              (rec0 (q + 1) r hr).symm)
    · intro formula q r hr; exact (formula q r hr).trans ((rec0 q r hr).trans
        (ext P0 P q r (fun s lt => (formula q s (lt.trans hr)).symm)
          (fun _ s lt => (formula (q - 1) s lt).symm)))

end MathlibExt.GameTheory.ResizeCouponReadout
