/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic

/-!
# Odd moments and retained ticket energy

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers uniform finite sources. The bounded four-score
ticket window with two odd-moment constraints and its energy lattice are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.OddMomentTicketEnergySpectrum

/-- **Bounded four-cell ticket table with prescribed first and third score sums.**
The four counts belong to scores $+1,-1,+2,-2$, respectively. Caps are named and
fixed. A retained table must have the prescribed total $n$, signed sum $m$ and cubic
sum $h$. The eighth argument $e$ is the unnormalized sum of squared scores;
the last argument $d$ counts tickets with score $-2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan considers finite sources with equal atom probabilities. The
bounded ticket table with two odd-moment constraints is defined here. -/
def table (P Q R S n m h e a b c d : ℤ) :=
  (0≤a ∧ a≤P ∧ 0≤b ∧ b≤Q ∧ 0≤c ∧ c≤R ∧ 0≤d ∧ d≤S) ∧
  a+b+c+d=n ∧ a-b+2*(c-d)=m ∧ a-b+8*(c-d)=h ∧ a+b+4*(c+d)=e

/-- **The energy spectrum at prescribed odd moments is a clipped step-six progression.**
Use integer counts, also allowing an empty table. Write the forced differences at
magnitudes two and one as $v=(h-m)/6$ and $u=m-2v$. Once divisibility holds,
put $z=(n-u-v)/2$. The negative count at magnitude two ranges over one explicit
integer interval. Each attainable energy selects exactly one point and hence one table.
A reversed interval or a failed divisibility test means there is no retained table at
that energy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan uses uniform finite supports. The exact energy holes and the
recovery of the four counts from an attained energy are derived here. -/
theorem spectrum (P Q R S n m h e : ℤ) :
    let v := (h-m)/6; let u := m-2*v; let z := (n-u-v)/2
    let L := max (max 0 (-v)) (max (z-Q) (z+u-P))
    let H := min (min S (R-v)) (min z (z+u))
    let base := n+3*v; let k := (e-base)/6
    ((∃ a b c d,table P Q R S n m h e a b c d) ↔
      6*v=h-m ∧ 2*z=n-u-v ∧ L≤k ∧ k≤H ∧ e=base+6*k) ∧
      ∀ a b c d,table P Q R S n m h e a b c d → a=z-k+u ∧ b=z-k ∧ c=k+v ∧ d=k := by
  intro v u z L H base k
  have unique a b c d (ok : table P Q R S n m h e a b c d) :
      6*v=h-m ∧ 2*z=n-u-v ∧ a=z-k+u ∧ b=z-k ∧ c=k+v ∧ d=k := by
    dsimp only [table] at ok; dsimp only [k,base,z,u,v]; omega
  constructor
  · constructor
    · rintro ⟨a,b,c,d,ok⟩; have cert := unique _ _ _ _ ok
      dsimp only [table] at ok; dsimp only [L,H,base] at *; omega
    · rintro ⟨one,two,lo,hi,eq⟩; refine ⟨z-k+u,z-k,k+v,k,?_⟩
      dsimp only [table]; dsimp only [base,L,H,u] at *; omega
  · exact fun a b c d h ↦ (unique a b c d h).2.2

end MathlibExt.InformationTheory.OddMomentTicketEnergySpectrum
