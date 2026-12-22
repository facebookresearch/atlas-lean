/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # The runner-up distribution identified by aggregate reserve replays -/

@[expose] public section
namespace MathlibExt.GameTheory.ReserveReplayHistogram
open Finset

/-- **Sale count and receipts at an integer reserve.** In each recorded sale, $h$ is the
largest bid and $b$ the second largest, with $0≤b≤h$. At reserve $r$ the item sells when
$h≥r$, even at equality. Its price on sale is $\max(r,b)$, including ties for the highest
bid. The two replay readings sum sale indicators and actual receipts over a finite table.
Bidder identities and the tie priority among winning bidders play no role in the readings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, describes a Vickrey
auction with a reserve price. The aggregate replay readings are defined here. -/
def replay {I : Type*} [Fintype I] (h b : I → ℕ) (r : ℕ) : ℤ × ℤ :=
  (∑ i, if r ≤ h i then 1 else 0,∑ i, if r ≤ h i then (max r (b i) : ℤ) else 0)

private def tailCount {I : Type*} [Fintype I] (v : I → ℕ) (r : ℕ) : ℤ :=
  ∑ i, if r ≤ v i then 1 else 0

private theorem strip {I : Type*} [Fintype I] (h b : I → ℕ) (le : ∀ i, b i ≤ h i) (r : ℕ) :
    (replay h b r).2 - r * (replay h b r).1=∑ i, ((b i - r : ℕ) : ℤ) := by
  dsimp [replay]; rw [mul_sum,← sum_sub_distrib]; apply sum_congr rfl; intro i _
  have z := le i; split_ifs <;> omega

/-- **Reserve replays recover exactly the two bid tails.** Subtract the reserve times the
sale count from receipts to obtain the premium $E(r)$. The number of auctions with runner-up
at least $r+1$ is exactly $E(r)-E(r+1)$. At zero both bid tails equal the total sale count.
For bids on a bounded integer grid, two auction tables have identical count and receipt
readings at every reserve exactly when their highest-bid and runner-up tails agree separately
at every threshold. Thus the matching of those two bids across auctions is not needed for
any replay and is not claimed to be identified.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 14.5.1, p. 242, gives the reserve
rule. The finite-difference inverse and replay equivalence are proved here. -/
theorem recover {I J : Type*} [Fintype I] [Fintype J] (h b : I → ℕ) (H B : J → ℕ) (N : ℕ)
    (lo : ∀ i, b i ≤ h i) (hi : ∀ i, h i ≤ N) (lo' : ∀ j, B j ≤ H j) (hi' : ∀ j, H j ≤ N) :
    let E := fun r : ℕ => (replay h b r).2 - r * (replay h b r).1
    (∀ r, E r - E (r + 1)=∑ i, if r + 1 ≤ b i then (1:ℤ) else 0) ∧
      ((∀ r, replay h b r=replay H B r) ↔ ∀ r,
        ((∑ i, if r ≤ h i then (1:ℤ) else 0)=∑ j, if r ≤ H j then 1 else 0) ∧
        ((∑ i, if r ≤ b i then (1:ℤ) else 0)=∑ j, if r ≤ B j then 1 else 0)) := by
  intro E
  let X := fun r => ∑ i, ((b i - r : ℕ) : ℤ)
  let Y := fun r => ∑ j, ((B j - r : ℕ) : ℤ)
  have dx r : X r - X (r + 1)=tailCount b (r + 1) := by
    dsimp [X, tailCount]; rw [← sum_sub_distrib]; apply sum_congr rfl
    intro i _; split_ifs <;> omega
  have dy r : Y r - Y (r + 1)=tailCount B (r + 1) := by
    dsimp [Y, tailCount]; rw [← sum_sub_distrib]; apply sum_congr rfl
    intro i _; split_ifs <;> omega
  constructor
  · intro r; dsimp only [E]; rw [strip h b lo, strip h b lo]; exact dx r
  · constructor
    · intro same r; refine ⟨congrArg Prod.fst (same r), ?_⟩; cases r with
      | zero => simpa [replay] using congrArg Prod.fst (same 0)
      | succ r =>
        have eq k : X k=Y k := by
          change (∑ i, ((b i - k : ℕ) : ℤ))=∑ j, ((B j - k : ℕ) : ℤ)
          rw [← strip h b lo,← strip H B lo', same]
        change tailCount b (r + 1)=tailCount B (r + 1); rw [← dx,← dy, eq, eq]
    · intro same
      have big r (hr : N ≤ r) : X r=0 ∧ Y r=0 := by
        constructor <;> apply sum_eq_zero <;> intro i _
        · simp [Nat.sub_eq_zero_of_le ((lo i).trans ((hi i).trans hr))]
        · simp [Nat.sub_eq_zero_of_le ((lo' i).trans ((hi' i).trans hr))]
      have back k r (endpt : r + k=N) : X r=Y r := by
        induction k generalizing r with
        | zero => have ⟨l, m⟩ := big r (by omega); exact l.trans m.symm
        | succ k ih =>
          have next := ih (r + 1) (by omega)
          have z : tailCount b (r + 1)=tailCount B (r + 1) := (same _).2
          linarith [dx r, dy r]
      intro r; have eq : X r=Y r := by
        rcases le_total r N with h | h
        · exact back (N - r) r (by omega)
        · have ⟨l, m⟩ := big r h; exact l.trans m.symm
      have first : (replay h b r).1=(replay H B r).1 := (same r).1
      apply Prod.ext first; have l := strip h b lo r; have m := strip H B lo' r
      change _=X r at l; change _=Y r at m; rw [first] at l; linarith

end MathlibExt.GameTheory.ReserveReplayHistogram
