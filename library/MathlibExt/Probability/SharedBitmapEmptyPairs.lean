/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Joint empty bucket counts of shared sketches

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and the dictionary analysis, pp. 66–67. Vadhan bounds pair
collisions in static hashing. The exact mixed occupancy calculation for a shared fully independent
table is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SharedBitmapEmptyPairs
open Finset
variable {I B : Type*} [Fintype I] [Fintype B] [DecidableEq I] [DecidableEq B]

/-- **Empty bucket event.** On the supplied finite key set, not one key hashes to the
specified bucket. The same hash table may be used by another set, so the two emptiness
events cannot generally be treated as independent.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and the dictionary analysis, pp. 66–67. Vadhan defines
distributions over hash functions. The bitmap event for a set of keys is defined here. -/
def Vacant (h : I → B) (S : Finset I) (b : B) := ∀ i ∈ S, h i ≠ b

open Classical in
/-- **Joint empty-cell count.** Fix two subsets of a finite key universe and two specified
buckets of a finite nonempty range. Under a uniform random map, keys outside the union have
$q$ choices, keys in just one set have $q-1$, and shared keys have $q-1$ or $q-2$ according
as the buckets coincide or differ. Multiplying those counts gives the number of maps jointly
avoiding both cells. Divide by $q^n$ for the probability; no independence of the two sketches
is assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and the dictionary analysis, pp. 66–67. The source bounds
pair collisions in a static dictionary. This joint law for empty cells in a shared table uses
full independence and is derived here. -/
theorem cells (A C : Finset I) (a b : B) :
    let q := Fintype.card B; let U := A ∪ C; let K := A ∩ C
    #{h : I → B | Vacant h A a ∧ Vacant h C b} =
      q^(Fintype.card I-U.card) * (q-1)^(U.card-K.card) *
        (if a=b then q-1 else q-2)^K.card := by
  classical
  intro q U K
  let allowed := fun i ↦ if i ∈ A then (if i ∈ C then (univ.erase a).erase b else univ.erase a)
    else if i ∈ C then univ.erase b else (univ : Finset B)
  have eq : univ.filter (fun h : I → B ↦ Vacant h A a ∧ Vacant h C b) =
      Fintype.piFinset allowed := by
    apply Finset.ext; intro h; rw [mem_filter,Fintype.mem_piFinset]
    simp only [mem_univ,true_and]; constructor
    · rintro ⟨x,y⟩ i
      have l := x i; have r := y i
      by_cases m : i ∈ A <;> by_cases n : i ∈ C <;> simp_all [allowed]
    · intro s; constructor <;> intro i hi <;> have t := s i <;>
        by_cases m : i ∈ A <;> by_cases n : i ∈ C <;> simp_all [allowed]
  have both i (h : i ∈ K) : (allowed i).card = if a=b then q-1 else q-2 := by
    obtain ⟨x,y⟩ := mem_inter.mp h; by_cases e : a=b
    · simp [allowed,x,e,q]
    · have nb : b ∈ univ.erase a := by simp [Ne.symm e]
      simp [allowed,x,y,e,card_erase_of_mem nb,q,Nat.sub_sub]
  have exclusive i (h : i ∈ U \ K) : (allowed i).card = q-1 := by
    simp [U,K] at h; by_cases x : i ∈ A <;> by_cases y : i ∈ C <;> simp_all [allowed,q]
  have other i (h : i ∈ Uᶜ) : (allowed i).card = q := by simp [U] at h; simp [allowed,h.1,h.2,q]
  rw [eq,Fintype.card_piFinset,← prod_mul_prod_compl U,
    ← prod_sdiff (f := fun i ↦ (allowed i).card)
      (show K ⊆ U from inter_subset_left.trans subset_union_left)]
  rw [prod_congr rfl both,prod_congr rfl exclusive,prod_congr rfl other]
  simp only [prod_const,card_compl,
    card_sdiff_of_subset (show K ⊆ U from inter_subset_left.trans subset_union_left)]; ring

omit [DecidableEq B] in
open Classical in
/-- **Mixed second moment of two empty-bucket totals.** Let $A$ and $C$ be key sets in a finite
key universe of size $n$, and let the finite bucket type have $q$ elements (possibly none). Sum,
over all maps from keys to buckets, the product of the number of buckets no key of $A$ hits and
the number of buckets no key of $C$ hits. With $u=|A\cup C|$, $k=|A\cap C|$ and
$f=q^{n-u}(q-1)^{u-k}$, this unnormalised sum equals $q\,f\,(q-1)^k+q(q-1)\,f\,(q-2)^k$, where
subtraction is truncated at zero. Empty key sets are allowed. When there is at least one map,
i.e. $q^n>0$, dividing by $q^n$ gives the mixed moment of the two totals under a uniform map,
and subtracting the product of the marginal means gives their covariance; otherwise only the
count identity applies.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21, p. 64 and the dictionary analysis, pp. 66–67. The book's static
dictionary analysis counts collisions within one input set. The mixed empty-bucket moment is
proved here. -/
theorem mixed (A C : Finset I) :
    let q := Fintype.card B; let U := (A ∪ C).card; let K := (A ∩ C).card
    let f := q^(Fintype.card I-U)*(q-1)^(U-K)
    (∑ h : I → B, (#{a : B | Vacant h A a}) * (#{b : B | Vacant h C b})) =
      q*(f*(q-1)^K)+q*(q-1)*(f*(q-2)^K) := by
  classical
  intro q U K f
  have ex h : (#{a : B | Vacant h A a}) * (#{b : B | Vacant h C b}) =
      ∑ a : B, ∑ b : B, if Vacant h A a ∧ Vacant h C b then (1:ℕ) else 0 := by
    simp only [card_filter,sum_mul_sum]; apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    by_cases x : Vacant h A a <;> by_cases y : Vacant h C b <;> simp [x,y]
  simp_rw [ex]; rw [sum_comm]
  have each a : (∑ h : I → B, ∑ b, if Vacant h A a ∧ Vacant h C b then (1:ℕ) else 0) =
      f*(q-1)^K + (q-1)*(f*(q-2)^K) := by
    rw [sum_comm]; simp_rw [← card_filter,cells]
    change (∑ b : B, f*(if a=b then q-1 else q-2)^K) = _
    rw [← sum_erase_add univ _ (mem_univ a)]; simp only [ite_true]; rw [add_comm]
    congr 1; rw [sum_congr rfl (fun b hb ↦ by rw [ite_eq_right (Ne.symm (ne_of_mem_erase hb))]),
      sum_const]; simp [q]
  simp_rw [each]; simp [q,mul_add,mul_assoc]

end MathlibExt.Probability.SharedBitmapEmptyPairs
