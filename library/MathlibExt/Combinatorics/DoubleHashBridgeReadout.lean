/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
import Mathlib.Tactic

/-!
# Bridge criterion for two-table load readout

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary hashing, pp. 64, 66–67; §3.6, Problem 3.6, pp. 75–76.
Vadhan discusses dictionary hash addresses and a stream frequency-moment sketch. The two additive
bucket tables and bridge readout theorem are proved here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.DoubleHashBridgeReadout
open Finset
variable {K A B : Type*} [Fintype K] [DecidableEq A] [DecidableEq B]

/-- **Signed bucket balance.** A key adds its integer load at its left address and
subtracts it at its right address. Negating every right-hand bucket recovers the ordinary
pair of bucket-sum tables, so the observations contain exactly the same information.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary hashing, pp. 64, 66–67; §3.6, Problem 3.6, pp.
75–76. Vadhan describes hash address tables. The two simultaneous additive readouts are specified
here. -/
def balance (h : K → A) (g : K → B) (f : K → ℤ) (v : A ⊕ B) :=
  ∑ k,f k*((if v=Sum.inl (h k) then 1 else 0)-(if v=Sum.inr (g k) then 1 else 0))

/-- **Bridge criterion for a named load.** For finitely many integer-weighted keys
in two finite hash tables, connect each key's two addresses across the two tables. The
load of $k$ is fixed by the two readouts for all inventories exactly when its endpoints
are disconnected after deleting its own edge. Parallel keys are separate edges. When
connected, there are two nonnegative integer inventories with identical readouts whose
loads at $k$ differ by one. Thus nonnegativity alone cannot repair nonidentifiability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.2–3.5.3, Definition 3.21 and dictionary hashing, pp. 64, 66–67; §3.6, Problem 3.6, pp.
75–76. Vadhan discusses dictionary addresses and stream frequency counters. The two-table inverse
problem and its bridge criterion are proved here. -/
theorem bridge [Finite A] [Finite B] (h : K → A) (g : K → B) (k : K) :
    let edge := fun (a b : A ⊕ B) ↦ ∃ j,j≠k ∧ a=Sum.inl (h j) ∧ b=Sum.inr (g j)
    let conn := Relation.EqvGen edge (Sum.inl (h k)) (Sum.inr (g k))
    ((∀ f t : K → ℤ,balance h g f=balance h g t → f k=t k) ↔ ¬conn) ∧
      (conn → ∃ f t : K → ℤ,(∀ j,0≤f j ∧ 0≤t j) ∧ balance h g f=balance h g t ∧ f k=t k+1) := by
  classical
  let _ := Fintype.ofFinite A; let _ := Fintype.ofFinite B
  intro edge conn
  let spike := fun (v z : A ⊕ B) ↦ if z=v then (1:ℤ) else 0
  let single := fun j l : K ↦ if l=j then (1:ℤ) else 0
  have unit j z : balance h g (single j) z=spike (.inl (h j)) z-spike (.inr (g j)) z := by
    dsimp [balance,single,spike]; simp only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  have add (f t : K → ℤ) z : balance h g (fun j ↦ f j+t j) z=balance h g f z+balance h g t z := by
    dsimp [balance]; simp_rw [add_mul,sum_add_distrib]
  have minus (f : K → ℤ) z : balance h g (fun j ↦ -f j) z= -balance h g f z := by
    dsimp [balance]; simp_rw [neg_mul,sum_neg_distrib]
  have route a b (path : Relation.EqvGen edge a b) : ∃ f : K → ℤ,f k=0 ∧
      ∀ z,balance h g f z=spike a z-spike b z := by
    induction path with
    | rel a b r => obtain ⟨j,ne,rfl,rfl⟩ := r; exact ⟨single j,ite_eq_right ne.symm,unit j⟩
    | refl a => exact ⟨0,rfl,fun z ↦ by simp [balance]⟩
    | symm a b _ ih => obtain ⟨f,zero,val⟩ := ih
                       exact ⟨fun j ↦ -f j,by simp [zero],fun z ↦ by rw [minus,val]; ring⟩
    | trans a b c _ _ ih jh =>
      obtain ⟨f,zf,vf⟩ := ih; obtain ⟨t,zt,vt⟩ := jh
      exact ⟨fun j ↦ f j+t j,by simp [zf,zt],fun z ↦ by rw [add,vf,vt]; ring⟩
  have ambiguity (p : conn) : ∃ f t : K → ℤ,(∀ j,0≤f j ∧ 0≤t j) ∧
      balance h g f=balance h g t ∧ f k=t k+1 := by
    obtain ⟨r,zero,val⟩ := route _ _ p; let pad := fun j ↦ |r j|
    refine ⟨fun j ↦ single k j+pad j,fun j ↦ r j+pad j,?_,?_,?_⟩
    · intro j; have p := abs_nonneg (r j); have t := neg_abs_le (r j)
      dsimp [single,pad]; split_ifs <;> omega
    · funext z; rw [add,add,unit,val]
    · dsimp [single]; rw [ite_eq_left rfl,zero]; ring
  refine ⟨⟨?_,?_⟩,ambiguity⟩
  · intro det p; obtain ⟨f,t,_,eq,ne⟩ := ambiguity p; have := det f t eq; omega
  · intro cut f t eq
    let S := univ.filter (fun z ↦ Relation.EqvGen edge (.inl (h k)) z)
    have tag j (ne : j≠k) : Sum.inl (h j) ∈ S ↔ Sum.inr (g j) ∈ S := by
      simp only [S,mem_filter,mem_univ,true_and]
      have r : Relation.EqvGen edge (.inl (h j)) (.inr (g j)) :=
        .rel _ _ ⟨j,ne,rfl,rfl⟩
      exact ⟨fun p ↦ .trans _ _ _ p r,fun p ↦ .trans _ _ _ p (.symm _ _ r)⟩
    have total (v : K → ℤ) : (∑ z ∈ S,balance h g v z)=v k := by
      dsimp only [balance]; rw [sum_comm]; simp_rw [← mul_sum,sum_sub_distrib,sum_ite_eq']
      rw [sum_eq_single k]
      · have yes : Sum.inl (h k) ∈ S := mem_filter.mpr ⟨mem_univ _,.refl _⟩
        have no : Sum.inr (g k) ∉ S := fun z ↦ cut (mem_filter.mp z).2; simp [yes,no]
      · intro j _ ne; rw [if_congr (tag j ne) rfl rfl]; ring
      · simp
    rw [← total f,← total t,eq]

end MathlibExt.Combinatorics.DoubleHashBridgeReadout
