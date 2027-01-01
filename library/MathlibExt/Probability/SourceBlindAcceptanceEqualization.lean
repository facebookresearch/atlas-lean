/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Best common filter for hiding the source of an accepted label

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided randomized decisions, pp. 19–21; §6.1.1, finite statistical difference, p. 169.
Vadhan discusses randomized decisions and tests distinguishing finite laws. The source-blind
acceptance constraint and its sharp yield are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.SourceBlindAcceptanceEqualization
open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- **Acceptance yield.** Apply a common label-dependent acceptance probability
to an observation whose input source is not available to the filter. The yield is
the unconditional probability of passing the filter under the given law, the dot product of the
two vectors.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided randomized decisions, pp. 19–21; §6.1.1, finite statistical difference, p. 169.
Vadhan discusses randomized decisions. Here the filter may reject an observation before the
output laws are compared. -/
noncomputable abbrev yieldMass (p a : I → ℝ) := dotProduct p a

/-- **Best common filter for equal accepted laws.** Assume two strictly positive
laws on a finite nonempty alphabet. A common filter with positive yields equalizes the
conditional outputs exactly when its positive acceptance set has constant likelihood
ratio. Among such filters the greatest smaller yield is the largest smaller source mass
of one ratio class; all maximizing filters accept one entire maximizing class and no
other label. If the reject flag is also visible, equality of the full outputs requires
and suffices that all positively accepted labels have equal unconditional mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2, one-sided randomized decisions, pp. 19–21; §6.1.1, finite statistical difference, p. 169.
Vadhan compares finite output laws via tests and considers randomized decisions. The source-blind
rejection protocol and its optimum yield are proved here. -/
theorem best (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) :
    let P := yieldMass p; let Q := yieldMass q; let r := fun i ↦ p i/q i
    let block := fun j i ↦ if r i=r j then (1:ℝ) else 0
    let score := fun a ↦ min (P a) (Q a)
    let fits := fun a ↦ 0<P a ∧ 0<Q a ∧ ∀ i,p i*a i/P a=q i*a i/Q a
    (∀ a : I → ℝ,(∀ i,a i ∈ Set.Icc (0:ℝ) 1) → (fits a ↔
      ∃ j,0<a j ∧ ∀ i,0<a i → r i=r j)) ∧
      (∃ j, fits (block j) ∧ ∀ a : I → ℝ,(∀ i,a i ∈ Set.Icc (0:ℝ) 1) → fits a →
        score a≤score (block j) ∧ (score a=score (block j) ↔
          ∃ k,a=block k ∧ score (block k)=score (block j))) ∧
      ∀ a : I → ℝ,(∀ i,0≤a i) → ((∀ i,p i*a i=q i*a i) ∧ 1-P a=1-Q a ↔
        ∀ i,0<a i → p i=q i) := by
  classical
  intro P Q r block score fits
  have crit (a : I → ℝ) (ha : ∀ i,a i ∈ Set.Icc (0:ℝ) 1) : fits a ↔
      ∃ j,0<a j ∧ ∀ i,0<a i → r i=r j := by
    constructor
    · rintro ⟨l,h,eq⟩; have ex : ∃ j,0<a j := by
        by_contra! no; have z j := le_antisymm (no j) (ha j).1; simp [P,dotProduct,z] at l
      obtain ⟨j,yes⟩ := ex
      have ratio i (live : 0<a i) : r i=P a/Q a := by
        apply (div_eq_div_iff (pq i).ne' h.ne').mpr
        have z := (div_eq_div_iff l.ne' h.ne').mp (eq i)
        apply (mul_left_inj' live.ne').mp; linear_combination z
      exact ⟨j,yes,fun i live ↦ (ratio i live).trans (ratio j yes).symm⟩
    · rintro ⟨j,yes,ok⟩
      have positive (v : I → ℝ) (pv : ∀ i,0<v i) : 0<yieldMass v a :=
        sum_pos' (fun i _ ↦ mul_nonneg (pv i).le (ha i).1) ⟨j,mem_univ _,mul_pos (pv j) yes⟩
      have point i : p i*a i=r j*(q i*a i) := by
        by_cases l : 0<a i
        · have e := (div_eq_iff (pq i).ne').mp (ok i l); rw [e]; ring
        · rw [le_antisymm (le_of_not_gt l) (ha i).1]; ring
      have z : P a=r j*Q a := by
        dsimp [P,Q,yieldMass,dotProduct]; simp_rw [point,← mul_sum]
      refine ⟨positive p pp,positive q pq,?_⟩; intro i
      apply (div_eq_div_iff (positive p pp).ne' (positive q pq).ne').mpr
      change p i*a i*Q a=q i*a i*P a; rw [point,z]; ring
  have box j i : block j i ∈ Set.Icc (0:ℝ) 1 := by dsimp [block]; split_ifs <;> norm_num
  have feasible j : fits (block j) := (crit _ (box j)).mpr
     ⟨j,by simp [block],fun i pos ↦ by by_contra ne; simp [block,ne] at pos⟩
  obtain ⟨j,_,maximal⟩ := exists_max_image univ (fun i ↦ score (block i)) univ_nonempty
  refine ⟨crit,⟨j,feasible j,?_⟩,?_⟩
  · intro a ha fit; obtain ⟨k,_,ok⟩ := (crit a ha).mp fit
    have le i : a i≤block k i := by
      by_cases same : r i=r k; · simpa [block,same] using (ha i).2
      have z := le_of_not_gt (fun live ↦ same (ok i live)); simpa [block,same] using z
    have weak (v : I → ℝ) (pv : ∀ i,0<v i) : yieldMass v a≤yieldMass v (block k) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (le i) (pv i).le
    have A : score a≤score (block k) := min_le_min (weak p pp) (weak q pq)
    have B := maximal k (mem_univ _); refine ⟨A.trans B,⟨?_,?_⟩⟩
    · intro eq; by_cases same : a=block k; · exact ⟨k,same,same ▸ eq⟩
      have ex : ∃ i,a i<block k i := by
        by_contra! no; exact same (funext fun i ↦ le_antisymm (le i) (no i))
      obtain ⟨i,lt⟩ := ex
      have strict (v : I → ℝ) (pv : ∀ i,0<v i) : yieldMass v a<yieldMass v (block k) :=
        sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (le i) (pv i).le)
          ⟨i,mem_univ _,mul_lt_mul_of_pos_left lt (pv i)⟩
      have less : score a<score (block k) := lt_min ((min_le_left ..).trans_lt (strict p pp))
        ((min_le_right ..).trans_lt (strict q pq))
      exact False.elim ((less.trans_le B).ne eq)
    · rintro ⟨i,rfl,e⟩; exact e
  · intro a nn; constructor
    · rintro ⟨h,_⟩ i pos; exact (mul_left_inj' pos.ne').mp (h i)
    · intro ok; have h i : p i*a i=q i*a i := by
        by_cases l : 0<a i; · rw [ok i l]
        rw [le_antisymm (le_of_not_gt l) (nn i),mul_zero,mul_zero]
      exact ⟨h,by dsimp [P,Q,yieldMass,dotProduct]; simp_rw [h]⟩

end MathlibExt.Probability.SourceBlindAcceptanceEqualization
