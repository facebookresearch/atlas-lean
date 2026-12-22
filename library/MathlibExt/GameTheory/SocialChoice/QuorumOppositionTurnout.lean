/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Abstaining to break a participation quorum -/

@[expose] public section
namespace MathlibExt.GameTheory.QuorumOppositionTurnout
open Finset

/-- **Adoption under a turnout quorum and strict majority.** All $Y$ affirmative voters
turn out. If $k$ opponents also vote, a referendum passes exactly when at least $Q$ votes
are cast and affirmative votes strictly outnumber negative votes. Ties leave the status
quo in place. Opponents may abstain but cannot cast affirmative ballots in this model.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns rules acting
on voting profiles. The majority rule with a participation quorum is defined here. -/
def Pass (Y Q k : ℕ) : Prop := Q ≤ Y + k ∧ k < Y

/-- **All pure opposition turnout equilibria and the price of a quorum boycott.** Take $Y>0$.
Each opponent loses $v_i≥0$ on adoption and pays $c_i>0$ to vote. A turnout is stable when no
opponent strictly lowers its loss by switching alone between voting and abstaining; mixed
strategies are not considered. Empty opposition turnout
is stable unless one affirmative vote already meets the quorum and some opponent strictly
prefers paying to block it. Any nonempty stable negative turnout consists of exactly $Y$
votes, has $Q≤2Y-1$, and every participating opponent values rejection at least as much as
its voting cost. Conversely these conditions suffice. From such a tied defeat, every
withdrawing member of a nonempty bloc strictly gains precisely when the smaller turnout
misses the quorum. A profitable joint abstention is possible exactly when $Y<Q$; its least
size is then $\max(0,2Y-Q)+1$. A voter whose sole withdrawal would be payoff-neutral is
not counted as strictly improving.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, treats electoral
outcomes as functions of profiles. The quorum abstention results are proved here. -/
theorem characterize {I : Type*} (S : Finset I) (Y Q : ℕ) (yes : 0 < Y)
    (v c : I → ℝ) (loss : ∀ i, 0 ≤ v i) (cost : ∀ i, 0 < c i) :
    let k := S.card
    let bill := fun i (j : ℕ) (vote : Bool) =>
      (if Q ≤ Y + j ∧ j < Y then v i else 0) + (if vote then c i else 0)
    let stable := (∀ i ∈ S, bill i k true ≤ bill i (k - 1) false) ∧
      (∀ i ∉ S, bill i k false ≤ bill i (k + 1) true)
    (stable ↔ (k=0 ∧ (Y=1 → Q ≤ Y → ∀ i, v i ≤ c i)) ∨
      (k=Y ∧ Q ≤ 2 * Y - 1 ∧ ∀ i ∈ S, c i ≤ v i)) ∧
      (stable → 0 < k → ∀ T ⊆ S, T.Nonempty →
        ((∀ i ∈ T, bill i (k - T.card) false < bill i k true) ↔ 2 * Y - Q < T.card)) ∧
      (stable → 0 < k → ((∃ T ⊆ S, T.Nonempty ∧
        ∀ i ∈ T, bill i (k - T.card) false < bill i k true) ↔
        Y < Q)) := by
  classical
  intro k bill stable
  have test : stable ↔ (k=0 ∧ (Y=1 → Q ≤ Y → ∀ i, v i ≤ c i)) ∨
      (k=Y ∧ Q ≤ 2 * Y - 1 ∧ ∀ i ∈ S, c i ≤ v i) := by
    by_cases z : k=0
    · have empty : S=∅ := card_eq_zero.mp z
      have outside i : i ∉ S := by simp [empty]
      constructor
      · intro h; left; refine ⟨z, ?_⟩; rintro eq q i; have a := h.2 i (outside i)
        dsimp [bill] at a; split_ifs at a <;> simp_all
      · rintro (⟨_, crit⟩|⟨e, _, _⟩)
        · refine ⟨by simp [empty], ?_⟩; intro i _; dsimp [bill]; split_ifs <;>
            first | linarith [cost i, loss i] | linarith [crit (by omega) (by omega) i]
        · omega
    · obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < k)
      constructor
      · rintro ⟨stay, _⟩; right
        have forced : k=Y ∧ Q ≤ 2 * Y - 1 := by
          have dev := stay a ha; dsimp [bill] at dev
          split_ifs at dev <;> first | omega | linarith [cost a, loss a]
        refine ⟨forced.1, forced.2, ?_⟩; intro i hi; have dev := stay i hi; dsimp [bill] at dev
        rw [ite_eq_right (by omega), ite_eq_left (by omega)] at dev; simpa using dev
      · rintro (⟨e, _⟩|⟨e, limit, covers⟩)
        · contradiction
        · constructor
          · intro i hi; dsimp [bill]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
            simpa using covers i hi
          · intro i _; dsimp [bill]; split_ifs <;> first | omega | linarith [cost i, loss i]
  have group (eq : stable) (pos : 0 < k) (T : Finset I) (sub : T ⊆ S) (non : T.Nonempty) :
      (∀ i ∈ T, bill i (k - T.card) false < bill i k true) ↔ 2 * Y - Q < T.card := by
    rcases test.mp eq with ⟨z, _⟩|⟨y, limit, covers⟩
    · omega
    · have size := card_le_card sub; change T.card ≤ k at size; have p := card_pos.mpr non
      constructor
      · intro all; obtain ⟨i, hi⟩ := non; have win := all i hi; have paid := covers i (sub hi)
        dsimp [bill] at win; split_ifs at win <;> first | omega | linarith
      · intro big i _; dsimp [bill]; split_ifs <;> first | omega | linarith [cost i]
  refine ⟨test, group, ?_⟩; intro eq pos; constructor
  · rintro ⟨T, sub, non, gain⟩; have h := (group eq pos T sub non).1 gain
    have size := card_le_card sub; change T.card ≤ k at size; rcases test.mp eq with a|a <;> omega
  · intro boy
    refine ⟨S, Subset.rfl, card_pos.mp pos, (group eq pos _ Subset.rfl (card_pos.mp pos)).2 ?_⟩
    change 2 * Y - Q < k; rcases test.mp eq with a|a <;> omega

end MathlibExt.GameTheory.QuorumOppositionTurnout
