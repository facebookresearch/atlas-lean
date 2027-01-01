/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification of priorities in two-address routing

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses in finite tables, pp. 66–67. Vadhan discusses finite bucket assignments.
The two-address weighted routing protocol and its inverse from winner marginals are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DuelAddressMarginalIdentification
open Finset
variable {I : Type*} [Fintype I]

/-- **Aggregate wins of a candidate address.** For each competing bucket, multiply
the pair's proposal mass by the share of the two priorities belonging to the address.
Sum across opponents before reporting. With strictly positive priorities a self-proposal
contributes one half of its weight and never affects a comparison of priority laws.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses in finite tables, pp. 66–67. Vadhan describes dictionary tables indexed by
hash addresses. Pair proposals with priority-proportional routing are specified here. -/
noncomputable def wins (P : I → I → ℝ) (a : I → ℝ) (i : I) := ∑ j,P i j*(a i/(a i+a j))

/-- **Winner totals identify relative priorities on proposal components.** Compare
two strictly positive priority vectors with a fixed nonnegative symmetric matrix of
proposal weights. Pair their difference in winner totals with the pointwise ratio of
priorities. Twice that pairing is an explicit weighted sum of squares. Equality of the
winner marginals is equivalent to the ratio being constant along all paths of positive
proposal edges. A connected proposal network therefore determines the priorities up to one
common positive factor, without requiring the recorded data to include any opponent identities.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, hash addresses in finite tables, pp. 66–67. Vadhan gives a finite hash-table model. The
two-candidate allocation protocol and the inverse result from aggregate wins are proved here. -/
theorem identify (P : I → I → ℝ) (nn : ∀ i j, 0 ≤ P i j) (sym : ∀ i j, P i j = P j i)
    (a b : I → ℝ) (pa : ∀ i, 0 < a i) (pb : ∀ i, 0 < b i) :
    let r := fun i ↦ a i/b i
    let c := fun i j ↦ P i j*b i*b j/((a i+a j)*(b i+b j))
    let R := Relation.ReflTransGen (fun i j ↦ 0<P i j)
    (2*(∑ i,r i*(wins P a i-wins P b i))=∑ i,∑ j,c i j*(r i-r j)^2) ∧
      (wins P a=wins P b ↔ ∀ i j,R i j → r i=r j) ∧
      (∀ o,(∀ j,R o j) → (wins P a=wins P b ↔ ∃ t : ℝ,0<t ∧ ∀ i,a i=t*b i)) := by
  intro r c R
  have non i j : 0≤c i j := div_nonneg (mul_nonneg (mul_nonneg (nn i j) (pb i).le) (pb j).le)
    (mul_pos (add_pos (pa i) (pa j)) (add_pos (pb i) (pb j))).le
  have cs i j : c j i=c i j := by dsimp [c]; rw [sym j i,add_comm (a j),add_comm (b j)]; ring
  have delta i : wins P a i-wins P b i=∑ j,c i j*(r i-r j) := by
    dsimp only [wins]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro j _
    dsimp [r,c]; field_simp [(pb i).ne',(pb j).ne',(add_pos (pa i) (pa j)).ne',
      (add_pos (pb i) (pb j)).ne']; ring
  let term := fun i j ↦ r i*(c i j*(r i-r j))
  have row i : r i*(wins P a i-wins P b i)=∑ j,term i j := by rw [delta,mul_sum]
  have pair i j : term i j+term j i=c i j*(r i-r j)^2 := by dsimp [term]; rw [cs i j]; ring
  have id : 2*(∑ i,r i*(wins P a i-wins P b i))=∑ i,∑ j,c i j*(r i-r j)^2 := by
    simp_rw [row]
    have z := sum_congr (s₁ := univ) rfl (fun i _ ↦
      sum_congr (s₁ := univ) rfl (fun j _ ↦ pair i j))
    simp_rw [sum_add_distrib] at z; rw [sum_comm (f := fun i j ↦ term j i)] at z; linarith
  have iffR : wins P a=wins P b ↔ ∀ i j,R i j → r i=r j := by
    constructor
    · intro eq; have z : (∑ i,∑ j,c i j*(r i-r j)^2)=0 := by rw [← id,eq]; simp
      have ge i j : 0≤c i j*(r i-r j)^2 := mul_nonneg (non i j) (sq_nonneg _)
      have localEq i j (edge : 0<P i j) : r i=r j := by
        have v := (sum_eq_zero_iff_of_nonneg
          (fun i _ ↦ sum_nonneg (fun j _ ↦ ge i j))).mp z i (mem_univ _)
        have u := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ ge i j)).mp v j (mem_univ _)
        have pos : 0<c i j := by dsimp [c]; positivity [pa i,pa j,pb i,pb j]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left pos.ne'))
      intro i j path; induction path with
      | refl => rfl
      | tail p e ih => exact ih.trans (localEq _ _ e)
    · intro agree; funext i; apply sub_eq_zero.mp; rw [delta]; apply sum_eq_zero; intro j _
      by_cases pos : 0<P i j
      · rw [agree i j (.single pos),sub_self,mul_zero]
      · simp [c,le_antisymm (le_of_not_gt pos) (nn i j)]
  refine ⟨id,iffR,?_⟩; intro o reach; rw [iffR]; constructor
  · intro same; refine ⟨r o,div_pos (pa o) (pb o),?_⟩; intro i
    exact (div_eq_iff (pb i).ne').mp (same o i (reach i)).symm
  · rintro ⟨t,_,val⟩ i j _; dsimp [r]; rw [val i,val j]; field_simp [(pb i).ne',(pb j).ne']

end MathlibExt.Combinatorics.DuelAddressMarginalIdentification
