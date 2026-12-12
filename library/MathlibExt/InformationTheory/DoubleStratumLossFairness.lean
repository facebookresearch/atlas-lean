/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Two omitted strata of a balanced flat ticket pool

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models finite uniform supports. The worst-pair stratified
signing problem and its sharp order-statistic solution are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.DoubleStratumLossFairness
open Finset

/-- **Bound on mass lost in a pair with the same surplus sign.** Strata at positions
$0,\ldots,2m-1$ have sizes $w_i$; the set $C$ receives positive surplus signs. In
an odd-sized stratum the two sign counts differ by one. Dropping opposite surpluses
leaves global balance intact; dropping like surpluses leaves an imbalance of two.
For a fixed population total the bias from a like pair increases with its removed mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses uniform finite supports. This pair mass criterion for
loss of two entire strata is defined here. -/
def safe (m : ℕ) (w : ℕ → ℕ) (C : Finset ℕ) (B : ℕ) :=
  ∀ i j,i<j → j<2*m → (i∈C ↔ j∈C) → w i+w j≤B

/-- **The sharp worst like-sign pair is given by two competing order statistics.**
Take at least two strata of each surplus sign, listed by decreasing size starting
at index zero. Exactly half of the surplus signs must be positive. The least possible
upper bound on lost like-sign mass is the larger of the second-plus-third sizes and
the largest plus the size at index $m+1$. One attaining positive bank consists of
positions one to $m$ inclusive. The combinatorial formula works also for tied sizes
and arbitrary nonnegative weights, even when not used as odd ticket counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes flat finite populations. The exact two-stratum
failure threshold for globally balanced surplus signs is proved here. -/
theorem optimal (m : ℕ) (w : ℕ → ℕ) (rank : Antitone w) (banks : 2 ≤ m) :
    let U := range (2*m); let mid := Ico 1 (m+1)
    let best := max (w 1+w 2) (w 0+w (m+1))
    (mid⊆U ∧ mid.card=m ∧ safe m w mid best) ∧
      IsLeast {B | ∃ C⊆U,C.card=m ∧ safe m w C B} best := by
  intro U mid best
  have feasible : mid⊆U ∧ mid.card=m ∧ safe m w mid best := by
    refine ⟨?_,?_,?_⟩
    · intro i hi; change i∈Ico 1 (m+1) at hi; obtain ⟨_,h⟩ := mem_Ico.mp hi
      exact mem_range.mpr (by omega)
    · simp [mid,Nat.card_Ico]
    · intro i j lt top same
      by_cases p : i∈mid
      · have q := same.mp p; obtain ⟨hi,_⟩ := mem_Ico.mp p
        have r := rank hi; have s := rank (show 2≤j by omega)
        dsimp [best]; omega
      · have q : j∉mid := fun a ↦ p (same.mpr a)
        have bad : m+1≤j := by by_contra! low; exact q (mem_Ico.mpr ⟨by omega,low⟩)
        have r := rank (Nat.zero_le i); have s := rank bad; dsimp [best]; omega
  refine ⟨feasible,⟨⟨mid,feasible⟩,?_⟩⟩
  rintro B ⟨C,part,card,bound⟩
  have small : w 1+w 2≤B := by
    have a := bound 0 1 (by decide) (by omega); have b := bound 0 2 (by decide) (by omega)
    have c := bound 1 2 (by decide) (by omega); have t := rank (show 0≤1 by decide)
    have u := rank (show 0≤2 by decide); have v := rank (show 1≤2 by decide)
    by_cases p : 0∈C <;> by_cases q : 1∈C <;> by_cases r : 2∈C <;> simp_all <;> omega
  let K := Ico 1 (m+2)
  have crowded : ∃ j∈K,(0∈C ↔ j∈C) := by
    by_contra! none; have cnt : K.card=m+1 := by simp [K,Nat.card_Ico]
    by_cases s : 0∈C
    · have sub : K⊆U\C := by
        intro j hj; obtain ⟨_,h⟩ := mem_Ico.mp hj; exact mem_sdiff.mpr ⟨mem_range.mpr (by omega),
          fun q ↦ by have z := none j hj; tauto⟩
      have bad := card_le_card sub; rw [card_sdiff_of_subset part,card] at bad
      dsimp only [U] at bad; rw [card_range] at bad; omega
    · have sub : K⊆C := by
        intro j hj; by_contra nj; have z := none j hj; tauto
      have bad := card_le_card sub; omega
  obtain ⟨j,hj,same⟩ := crowded; obtain ⟨lo,hi⟩ := mem_Ico.mp hj
  have r := bound 0 j (by omega) (by omega) same
  have z := rank (show j≤m+1 by omega); exact max_le small (by omega)

end MathlibExt.InformationTheory.DoubleStratumLossFairness
