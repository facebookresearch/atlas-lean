/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# One-round adjacent swaps in binary repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative distance by disagreement of coordinates. The
disjoint-swap repair model and its exact optimum are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.GreedyDisjointSwapRepair

private abbrev Site := Bool × Bool
private def miss (a : Site) := (a.1 != a.2).toNat
private def traded (a b : Site) := 1+(b.1 != a.2).toNat+(a.1 != b.2).toNat
private def good (a b : Site) : Bool := decide (traded a b < miss a+miss b)

/-- **Attainable edit bills for aligned binary site pairs.** Each pair stores the
received and desired bits. A site may be repaired directly, paying one on a mismatch,
or it may trade received bits with the next site at unit cost before both bits are
repaired. A trade consumes both sites, so simultaneous trades cannot overlap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan measures relative coordinate disagreement. Direct bit
charges and the one-round trade rule are defined here. -/
def bill : List (Bool × Bool) → ℕ → Prop
  | [], k => k=0
  | [a], k => k=(a.1 != a.2).toNat
  | a::b::L, k => (∃ c,bill (b::L) c ∧ k=(a.1 != a.2).toNat+c) ∨
      ∃ c,bill L c ∧ k=1+(b.1 != a.2).toNat+(a.1 != b.2).toNat+c

/-- **Greedy saving from nonoverlapping trades.** Take an adjacent pair exactly if
its two mismatches are both repaired by exchanging the received bits. Continue after
both sites when a pair is taken and after the first site otherwise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines discrepancy of words. The greedy saving for
substitution and swap costs is defined here. -/
def saving : List (Bool × Bool) → ℕ
  | [] | [_] => 0
  | a::b::L => if a.1 != a.2 && a.1 == b.2 && b.1 == a.2 then 1+saving L else saving (b::L)

private theorem step (a b : Site) (L : List Site) :
    saving (a::b::L)=if good a b then 1+saving L else saving (b::L) := by
  have h : ∀ a b : Site,(a.1 != a.2 && a.1 == b.2 && b.1 == a.2)=good a b := by decide
  rw [saving,h]

/-- **The first improving swap rule attains the minimum repair bill.** For any two
aligned binary words, encoded by the list of paired bits, the minimum cost among all
disjoint adjacent trades and subsequent substitutions is the mismatch count less the
greedy saving. This difference is ordinary subtraction: the saving never exceeds the
mismatch count. No probabilistic error model is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.2, p. 133. Vadhan defines relative Hamming distance using disagreeing
positions. The exact optimum with an additional disjoint-trade round is proved here. -/
theorem optimum (L : List (Bool × Bool)) :
    let mistakes := (L.map (fun a ↦ (a.1 != a.2).toNat)).sum
    saving L ≤ mistakes ∧ IsLeast {k : ℕ | bill L k} (mistakes-saving L) := by
  have edge : ∀ a b : Site, (good a b=true → miss a+miss b=traded a b+1) ∧
      (good a b=false → miss a+miss b≤traded a b) := by decide
  have bump (M : List Site) : ∀ a, saving M ≤ saving (a::M) ∧ saving (a::M) ≤ 1+saving M := by
    induction M with
    | nil => intro a; simp [saving]
    | cons b M ih => intro a; rw [step]; cases good a b <;> simp only [Bool.false_eq_true,
        ↓reduceIte] <;> have h := ih b <;> omega
  let count := fun M : List Site ↦ (M.map miss).sum
  have best (M : List Site) : ∃ k, bill M k ∧ k+saving M=count M ∧ ∀ j,bill M j → k≤j := by
    induction M using List.twoStepInduction with
    | nil => exact ⟨0,rfl,rfl,by intro j h; exact Nat.zero_le _⟩
    | singleton a => exact ⟨miss a,rfl,rfl,by rintro j h; exact (show j=miss a from h).ge⟩
    | cons_cons a b M ih jh =>
      obtain ⟨k,K,kc,km⟩ := ih; obtain ⟨h,H,hc,hm⟩ := jh b
      have sm : count (b::M)=miss b+count M := rfl
      have sn : count (a::b::M)=miss a+count (b::M) := rfl
      have bound := bump M b; obtain ⟨yes,no⟩ := edge a b; cases eq : good a b with
      | true =>
        have E := yes eq; rw [step,eq]
        refine ⟨traded a b+k,Or.inr ⟨k,K,rfl⟩,by simp only [ite_true]; omega,?_⟩
        intro j J; rcases J with ⟨i,I,ji⟩|⟨i,I,ji⟩
        · have := hm i I; change j=miss a+i at ji; omega
        · have := km i I; change j=traded a b+i at ji; omega
      | false =>
        have E := no eq; rw [step,eq]
        refine ⟨miss a+h,Or.inl ⟨h,H,rfl⟩,by simp; omega,?_⟩
        intro j J; rcases J with ⟨i,I,ji⟩|⟨i,I,ji⟩
        · have := hm i I; change j=miss a+i at ji; omega
        · have := km i I; change j=traded a b+i at ji; omega
  obtain ⟨k,K,h,m⟩ := best L; change saving L ≤ count L ∧ IsLeast _ (count L-saving L)
  rw [show count L-saving L=k by omega]; exact ⟨by omega,K,m⟩

end MathlibExt.InformationTheory.GreedyDisjointSwapRepair
