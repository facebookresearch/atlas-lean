/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Sequencing refundable deposits with one possible loss -/

@[expose] public section
namespace MathlibExt.GameTheory.MissedRefundOrder

/-- **Cash sufficiency while posting deposits in order.** A job needs its full
deposit before execution and pays a fixed fee $m$ on completion. Its deposit is
normally returned at once. If protection flag $r$ is true, any one job may instead
lose its entire deposit, still paying the fee. Cash cannot be borrowed and must
remain nonnegative at close. The trader does not learn which refund will fail
when choosing the order. An unused loss allowance need never be exercised.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, compares choices through
their continuations. The accounts and loss rule are specified here. -/
def funds (m : ℝ) : List ℝ → Bool → ℝ → Prop
  | [], _, c => 0≤c
  | x::xs, r, c => x≤c ∧ funds m xs r (c + m) ∧ (r=true → funds m xs false (c + m - x))

/-- **A single fixed order minimizes starting cash with or without a missing refund.**
For every nonnegative fee, starting balance and finite list of nonnegative deposits,
sorting in ascending order is feasible exactly when some fixed permutation can
settle the book. The same order works for either protection flag, without knowing
which refund is lost. With fee two and deposits one, four, four and four, the
increasing order needs four in cash with loss protection, versus two without it;
placing the small deposit last requires six with protection. Thus losing one refund
need not increase the optimal opening reserve by the largest deposit.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Section 6.1, p. 115, uses evaluation through
future decisions. The robust ordering and cash comparisons are derived here. -/
theorem schedule (m : ℝ) (fee : 0 ≤ m) :
    (∀ L : List ℝ,∀ r c, (∃ Q, Q.Perm L ∧ funds m Q r c) ↔ funds m (L.insertionSort (· ≤ ·)) r c) ∧
      ∀ c : ℝ, (funds 2 [1, 4, 4, 4] true c ↔ 4≤c) ∧ (funds 2 [1, 4, 4, 4] false c ↔ 2≤c) ∧
        (funds 2 [4, 4, 4, 1] true c ↔ 6≤c) := by
  classical
  have swap (x y : ℝ) (xy : x≤y) (L : List ℝ) (r : Bool) (c : ℝ)
      (ok : funds m (y::x::L) r c) : funds m (x::y::L) r c := by
    obtain ⟨yc,⟨_, keep, loseX⟩, loseY⟩ := ok
    refine ⟨xy.trans yc,⟨by linarith, keep, ?_⟩, ?_⟩
    · intro live; have v := (loseY live).2.1
      rwa [show c + m - y + m=c + m + m - y by ring] at v
    · intro live; have v := loseY live
      refine ⟨by linarith only [v.1], ?_, by simp⟩
      rw [show c + m - x + m=c + m + m - x by ring]; exact loseX live
  have insert (x : ℝ) (L : List ℝ) : ∀ r c, funds m (x::L) r c →
      funds m (L.orderedInsert (· ≤ ·) x) r c := by
    induction L with
    | nil => intro r c h; simpa only [List.orderedInsert_nil] using h
    | cons y ys ih =>
      intro r c ok; by_cases h : x≤y
      · simpa [List.orderedInsert_cons, h] using ok
      · suffices out : funds m (y::ys.orderedInsert (· ≤ ·) x) r c by
          simpa [List.orderedInsert_cons, h] using out
        obtain ⟨low, keep, lose⟩ := swap y x (le_of_not_ge h) ys r c ok
        exact ⟨low, ih _ _ keep, fun live => ih _ _ (lose live)⟩
  have sort (L : List ℝ) : ∀ r c, funds m L r c → funds m (L.insertionSort (· ≤ ·)) r c := by
    induction L with
    | nil => intro r c h; simpa only [List.insertionSort_nil] using h
    | cons x xs ih =>
      rintro r c ⟨low, keep, lose⟩; rw [List.insertionSort_cons]; apply insert
      exact ⟨low, ih _ _ keep, fun live => ih _ _ (lose live)⟩
  constructor
  · intro L r c; constructor
    · rintro ⟨Q, h, ok⟩; have perm := ((Q.perm_insertionSort (· ≤ ·)).trans h).trans
        (L.perm_insertionSort (· ≤ ·)).symm
      have eq := perm.eq_of_pairwise' (List.pairwise_insertionSort (· ≤ ·) Q)
        (List.pairwise_insertionSort (· ≤ ·) L)
      exact eq ▸ sort Q r c ok
    · exact fun ok => ⟨_, L.perm_insertionSort (· ≤ ·), ok⟩
  · intro c; simp [funds]; grind

end MathlibExt.GameTheory.MissedRefundOrder
