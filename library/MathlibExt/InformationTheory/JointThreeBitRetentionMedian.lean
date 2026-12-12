/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
import Mathlib.Tactic

/-!
# Common retention for three bit outputs

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers uniform laws on fixed supports. The minimum common
deletion bill and all optimizing counts for three bit columns are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.JointThreeBitRetentionMedian
open Finset

/-- **Fairness of three retained sign columns in antipodal count coordinates.**
The four positive orientations are $+++,+--,-+-,--+$; in each pair subtract the
retained count of its opposite orientation. All three sums of retained signs must
vanish. In particular there is no independence requirement on the three columns.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers flat finite sources. The simultaneous zero-bias
condition for this three-bit thinning experiment is defined here. -/
def fair (d : Fin 4 → ℤ) := d 0+d 1=d 2+d 3 ∧ d 0+d 2=d 1+d 3 ∧ d 0+d 3=d 1+d 2

/-- **A constrained median interval describes every least common deletion mask.**
Give the positive and negative counts in each antipodal pair. Index the pairs in
increasing order of initial signed imbalance; fairness does not depend on the order
of whole pairs. Clamp the two middle imbalances to the common feasible interval.
All four final imbalances must agree, and a mask is optimal exactly when that common
value lies between the clamped middle values and no pair loses both orientations.
The minimum deletion count is stated explicitly and is attained with integer tickets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan describes sources uniform on fixed supports. The sharp
shared retention bill and the complete equality conditions for three columns are derived here. -/
theorem optimum (p n : Fin 4 → ℤ) (cap : ∀ i, 0 ≤ p i ∧ 0 ≤ n i)
    (ord : Monotone (fun i ↦ p i - n i)) :
    let d := fun i ↦ p i-n i; let L := univ.sup' univ_nonempty (fun i ↦ -n i)
    let H := univ.inf' univ_nonempty p; let clamp := fun z ↦ max L (min H z)
    let l := clamp (d 1); let h := clamp (d 2); let cost := fun z ↦ ∑ i,|d i-z|
    let ok := fun (x y : Fin 4 → ℤ) ↦ (∀ i,0≤x i ∧ x i≤p i ∧ 0≤y i ∧ y i≤n i) ∧
      fair (fun i ↦ d i-x i+y i)
    (∃ x y,ok x y ∧ (∑ i,(x i+y i))=cost l) ∧ ∀ x y,ok x y →
      cost l≤∑ i,(x i+y i) ∧ ((∑ i,(x i+y i))=cost l ↔ ∃ z,l≤z ∧ z≤h ∧
        ∀ i,d i-x i+y i=z ∧ (x i=0 ∨ y i=0)) := by
  classical
  intro d L H clamp l h cost ok
  have L0 : L≤0 := sup'_le _ _ (fun i _ ↦ by have := (cap i).2; omega)
  have H0 : 0≤H := le_inf' _ _ (fun i _ ↦ (cap i).1)
  have low i : -n i≤L := le_sup' (fun i ↦ -n i) (mem_univ i)
  have high i : H≤p i := inf'_le p (mem_univ i)
  have sorted : d 0≤d 1 ∧ d 1≤d 2 ∧ d 2≤d 3 := ⟨ord (by decide),ord (by decide),ord (by decide)⟩
  have median z (zl : L≤z) (zh : z≤H) : cost l≤cost z ∧ (cost z=cost l ↔ l≤z ∧ z≤h) := by
    change (∑ i : Fin 4,|d i-l|)≤_ ∧ _
    dsimp only [cost,l,h,clamp]; simp only [Fin.sum_univ_four,abs_eq_max_neg]; omega
  have feasible : L≤l ∧ l≤H := by dsimp only [l,clamp]; omega
  let x := fun i ↦ max (d i-l) 0; let y := fun i ↦ max (l-d i) 0
  have sol i : d i-x i+y i=l ∧ x i+y i=|d i-l| ∧ 0≤x i ∧ x i≤p i ∧ 0≤y i ∧ y i≤n i := by
    have a := low i; have b := high i; have c := cap i
    dsimp only [x,y,d,abs_eq_max_neg] at *; omega
  constructor
  · refine ⟨x,y,⟨fun i ↦ (sol i).2.2,?_⟩,sum_congr rfl (fun i _ ↦ (sol i).2.1)⟩
    dsimp only [fair]; simp only [(sol _).1]; tauto
  · rintro X Y ⟨bounds,balance⟩
    let k := fun i ↦ d i-X i+Y i; change fair k at balance; let z := k 0
    have eq (i : Fin 4) : k i=z := by
      obtain ⟨h₁,h₂,h₃⟩ := balance; change k i=k 0
      have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide +revert
      rcases h with rfl|rfl|rfl|rfl <;> omega
    have limits : L≤z ∧ z≤H := by
      constructor
      · apply sup'_le; intro i _; have e := eq i; have a := bounds i; dsimp only [k,d] at e; omega
      · apply le_inf'; intro i _; have e := eq i; have a := bounds i; dsimp only [k,d] at e; omega
    obtain ⟨m,M⟩ := median z limits.1 limits.2
    have unit i : |d i-z|≤X i+Y i ∧ (|d i-z|=X i+Y i ↔ X i=0 ∨ Y i=0) := by
      have e := eq i; have a := bounds i; dsimp only [k] at e; rw [abs_eq_max_neg]; omega
    have lower : cost z≤∑ i,(X i+Y i) := sum_le_sum (fun i _ ↦ (unit i).1)
    refine ⟨m.trans lower,⟨?_,?_⟩⟩
    · intro best; have flat : cost z=cost l := le_antisymm (lower.trans_eq best) m
      obtain ⟨u,v⟩ := M.mp flat; refine ⟨z,u,v,fun i ↦ ⟨eq i,?_⟩⟩
      have add := sum_eq_zero_iff_of_nonneg (s := (univ : Finset (Fin 4)))
        (f := fun i ↦ (X i+Y i)-|d i-z|) (fun i _ ↦ sub_nonneg.mpr (unit i).1)
      have zeros : ∀ i,(X i+Y i)-|d i-z|=0 := by
        have t := add.mp (by rw [sum_sub_distrib]; change _-cost z=0; omega)
        exact fun i ↦ t i (mem_univ _)
      exact (unit i).2.mp (by have := zeros i; omega)
    · rintro ⟨v,lo,hi,all⟩; have vz : v=z := (all 0).1.symm
      subst v; rw [← M.mpr ⟨lo,hi⟩]; apply sum_congr rfl; intro i _
      exact ((unit i).2.mpr (all i).2).symm

end MathlibExt.InformationTheory.JointThreeBitRetentionMedian
