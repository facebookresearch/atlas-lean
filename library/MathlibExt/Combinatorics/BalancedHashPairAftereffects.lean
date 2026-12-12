/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Conditioned collisions in balanced tables

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan discusses
collisions when a hash table is built. The conditional pair counts at fixed equal bucket loads are
proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.BalancedHashPairAftereffects
open Finset
variable {I B : Type*} [Fintype I] [DecidableEq I] [DecidableEq B]

/-- **Ordered collision indicator.** Equal keys are excluded; distinct keys count
one when their table addresses coincide. Summing over both orders counts both orientations.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan considers
collisions of unequal keys. This indicator refers to a fixed address table. -/
noncomputable def edge (h : I → B) (i j : I) : ℝ := if i ≠ j ∧ h i=h j then 1 else 0

/-- **Opposite collision shifts with and without a shared key.** Suppose every
occupied bucket of a finite table has the same size, so each key has exactly $d$ other
colliding keys. After removing distinct keys $a,b$, write $c$ for their collision bit.
Of the remaining $N-2$ keys exactly $d-c$ collide with $a$. Among ordered distinct
remaining pairs exactly $(N-4)d+2c$ collide. When $N\ge4$, conditioning on a colliding
rather than noncolliding first pair therefore shifts the one-key continuation rate down
by $1/(N-2)$ and the disjoint-pair continuation rate up by $2/((N-2)(N-3))$, whenever
both conditioning cases occur. Sampling is uniform without replacement from the fixed table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary collisions, pp. 64, 66–67. Vadhan studies collisions
in dictionary hashing. The balanced-table conditional rates and their opposite shifts are proved
here. -/
theorem afterPair (h : I → B) (d : ℝ) (regular : ∀ i, (∑ j, edge h i j) = d)
    (a b : I) (ne : a ≠ b) (large : 4 ≤ Fintype.card I) :
    let n : ℝ := Fintype.card I; let S := ({a,b} : Finset I)ᶜ; let c := edge h a b
    let one := fun z : ℝ ↦ (d-z)/(n-2); let two := fun z : ℝ ↦ ((n-4)*d+2*z)/((n-2)*(n-3))
    (∑ j ∈ S,edge h a j)=d-c ∧ (∑ i ∈ S,∑ j ∈ S,edge h i j)=(n-4)*d+2*c ∧
      (∑ j ∈ S,edge h a j)/(S.card:ℝ)=one c ∧
      (∑ i ∈ S,∑ j ∈ S,edge h i j)/((S.card:ℝ)*(S.card-1))=two c ∧
      one 0-one 1=1/(n-2) ∧ two 1-two 0=2/((n-2)*(n-3)) ∧ one 1<one 0 ∧ two 0<two 1 := by
  classical
  intro n S c one two
  have sym i j : edge h i j=edge h j i := by dsimp [edge]; split_ifs <;> grind
  have zero i : edge h i i=0 := by simp [edge]
  have four : (4:ℝ) ≤ n := by dsimp [n]; exact_mod_cast large
  have row i : (∑ j ∈ S,edge h i j)=d-edge h i a-edge h i b := by
    have split := sum_add_sum_compl ({a,b}:Finset I) (edge h i)
    rw [regular,sum_insert (by simpa using ne),sum_singleton] at split
    change _+(∑ j ∈ S,edge h i j)=_ at split; linarith
  have wa : (∑ j ∈ S,edge h a j)=d-c := by rw [row,zero]; dsimp [c]; ring
  have wb : (∑ j ∈ S,edge h b j)=d-c := by rw [row,zero,sym b a]; dsimp [c]; ring
  have sz : (S.card:ℝ)=n-2 := by
    have c2 : ({a,b}:Finset I).card=2 := by simp [ne]
    have eq := card_add_card_compl ({a,b}:Finset I); rw [c2] at eq
    have cast : 2+(S.card:ℝ)=n := by dsimp [S,n]; exact_mod_cast eq
    linarith
  have pairs : (∑ i ∈ S,∑ j ∈ S,edge h i j)=(n-4)*d+2*c := by
    simp_rw [row,sum_sub_distrib,sum_const,nsmul_eq_mul,sz]
    have ca : (∑ i ∈ S,edge h i a)=d-c := by simpa only [sym _ a] using wa
    have cb : (∑ i ∈ S,edge h i b)=d-c := by simpa only [sym _ b] using wb
    rw [ca,cb]; ring
  refine ⟨wa,pairs,?_,?_,?_,?_,?_,?_⟩
  · rw [wa,sz]
  · rw [pairs,sz]; dsimp [two]; ring
  · dsimp [one]; ring
  · dsimp [two]; ring
  · dsimp [one]; exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · dsimp [two]; exact div_lt_div_of_pos_right (by linarith) (mul_pos (by linarith) (by linarith))

end MathlibExt.Combinatorics.BalancedHashPairAftereffects
