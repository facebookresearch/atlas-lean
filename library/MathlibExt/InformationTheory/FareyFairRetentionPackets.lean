/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Fair ticket allocations with a disagreement band

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers sources uniform on a fixed support. The bounded
packet decomposition for jointly retained fair outputs is proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.FareyFairRetentionPackets

/-- **Admissibility of four retained ticket counts in a disagreement band.** The
cell order is $++,+-,-+,--$. Balance requires that both sign columns have as many
plus as minus tickets. Between one third and two fifths of the retained tickets must
disagree. The zero table qualifies by the homogenized inequalities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan discusses laws uniform on finite supports. The simultaneous
thinning requirements on two signs are defined here. -/
def fits (p q r s a b c d : ℤ) :=
  (0≤a ∧ a≤p ∧ 0≤b ∧ b≤q ∧ 0≤c ∧ c≤r ∧ 0≤d ∧ d≤s) ∧
  a+b=c+d ∧ a+c=b+d ∧ a+b+c+d≤3*(b+c) ∧ 5*(b+c)≤2*(a+b+c+d)

/-- **Feasible retained tables are unique bounded mixtures of two primitive packets.**
With nonnegative input cell capacities, each admissible table is an integer sum of
packets $(2,1,1,2)$ and $(3,2,2,3)$. Conversely all nonnegative mixtures fitting both
diagonal and off-diagonal capacities qualify. At prescribed nonnegative half-size
$h$ the off-diagonal count indexes exactly one consecutive integer interval, possibly
empty. Its endpoints and cardinality give all retained cell allocations, not the
number of ways to choose distinguishable tickets within a cell.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan models sampling from a finite support. The primitive packet
coordinates and bounded interval count for simultaneous fairness are proved here. -/
theorem census (p q r s h : ℤ) (cap : 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧ 0 ≤ s) (hh : 0 ≤ h) :
    let P := min p s; let Q := min q r
    let packet := fun (a b c d u v : ℤ) ↦ a=2*u+3*v ∧ b=u+2*v ∧ c=b ∧ d=a ∧
      0≤u ∧ 0≤v ∧ 2*u+3*v≤P ∧ u+2*v≤Q
    let lo := max ((h+2)/3) (h-P); let hi := min (2*h/5) Q
    (∀ a b c d,fits p q r s a b c d ↔ ∃! z : ℤ × ℤ,packet a b c d z.1 z.2) ∧
      (∀ a b c d,(fits p q r s a b c d ∧ a+b+c+d=2*h) ↔
        b∈Finset.Icc lo hi ∧ a=h-b ∧ c=b ∧ d=a) ∧
      ((Finset.Icc lo hi).card:ℤ)=max 0 (hi+1-lo) := by
  intro P Q packet lo hi
  constructor
  · intro a b c d; constructor
    · intro good; dsimp only [fits] at good
      refine ⟨(2*a-3*b,2*b-a),?_,?_⟩
      · dsimp only [packet,P,Q]; omega
      · rintro ⟨u,v⟩ ok; dsimp only [packet] at ok; ext <;> dsimp <;> omega
    · rintro ⟨⟨u,v⟩,ok,_⟩; dsimp only [packet,P,Q] at ok; dsimp only [fits]; omega
  constructor
  · intro a b c d; simp only [fits,Finset.mem_Icc,lo,hi,P,Q]; omega
  · rw [Int.card_Icc]; omega

end MathlibExt.InformationTheory.FareyFairRetentionPackets
