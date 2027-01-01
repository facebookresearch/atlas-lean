/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Robust first-success costs from marginal seed counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan discusses one-sided randomized
tests and repetition. The dependent seed-table adversary and the optimal record-prefix scheduling
reduction are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NestedWorstCaseScanSchedule
open Finset
variable {I : Type*}

/-- **Worst-case total inspection charge on equally weighted seeds.** The state is
the largest success count seen before the current step. If all earlier successes were nested,
exactly the population size minus that state still pays the next test's cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan discusses repetitions of
one-sided tests. This marginal scan cost on a common seed population is defined here. -/
def charge (N : ℕ) (h c : I → ℕ) : ℕ → List I → ℕ
  | _,[] => 0
  | r,i::l => (N-r)*c i+charge N h c (max r (h i)) l

/-- **Record and deferred subsequences.** Keep a test in the first list exactly when it
raises the running maximum of success counts. Preserve the relative order in each list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan compares repeated randomized
tests. This separation of a scan into records and deferred tests is defined here. -/
def splitScan (h : I → ℕ) : ℕ → List I → List I × List I
  | _,[] => ([],[])
  | r,i::l =>
    let z := splitScan h (max r (h i)) l
    if r<h i then (i::z.1,z.2) else (z.1,i::z.2)

/-- **Actual total charge on one success table.** A seed pays for a test precisely when it
has not already succeeded. The starting set consists of seeds already served.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan discusses repeated trials. This
cost of scanning possibly dependent verdicts is defined here. -/
def actual (N : ℕ) (c : I → ℕ) (H : I → Finset (Fin N)) : Finset (Fin N) → List I → ℕ
  | _,[] => 0
  | U,i::l => (N-U.card)*c i+actual N c H (U ∪ H i) l

/-- **A common adversary and record-first orders.** On a finite population of equally weighted
seeds, each test has a known marginal success count and a nonnegative integer cost. Pay until
first success or exhaustion. Initial-segment success sets achieve the worst cost for all scan
orders simultaneously. Every scan can be rearranged without increasing this worst cost: first run
its strict successive records in success count, then run all nonrecords. At the start of the
suffix the running maximum of success counts, initialized to zero, equals the maximum over the
original list. Costs are totals over seeds; division by a positive seed count gives means.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.2–2.2.3, one-sided success and repetition, pp. 19–23. Vadhan discusses independent
repetition. The extremal dependence and record-order reduction given only marginal counts are
proved here. -/
theorem schedule (N : ℕ) (h c : I → ℕ) (cap : ∀ i, h i ≤ N) :
    let pref := fun k ↦ univ.filter (fun j : Fin N ↦ j.val<k)
    (∀ H,(∀ i,(H i).card=h i) → ∀ l,actual N c H ∅ l≤charge N h c 0 l) ∧
      (∀ l,actual N c (fun i ↦ pref (h i)) ∅ l=charge N h c 0 l) ∧
      ∀ l : List I,let z := splitScan h 0 l
        (z.1++z.2).Perm l ∧ z.1.Pairwise (fun i j ↦ h i<h j) ∧
          (∀ j ∈ z.2,h j≤z.1.foldl (fun r i ↦ max r (h i)) 0) ∧
          charge N h c 0 (z.1++z.2)≤charge N h c 0 l := by
  classical
  intro pref
  have bound H (hc : ∀ i,(H i).card=h i) l U r (hr : r≤U.card) :
      actual N c H U l≤charge N h c r l := by
    induction l generalizing U r with
    | nil => exact le_rfl
    | cons i l ih =>
      change (N-U.card)*c i+_≤(N-r)*c i+_
      have bigger : max r (h i)≤(U ∪ H i).card := max_le (hr.trans (card_le_card subset_union_left))
        ((hc i).symm.le.trans (card_le_card subset_union_right))
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (ih _ _ bigger)
  have sz k (hk : k≤N) : (pref k).card=k := by
    let e : ↥(pref k) ≃ Fin k :=
      { toFun := fun j ↦ ⟨j.val.val,(mem_filter.mp j.property).2⟩
        invFun := fun j ↦ ⟨⟨j.val,j.isLt.trans_le hk⟩,by simp [pref,j.isLt]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr e
  have zero : pref 0=∅ := by simp [pref]
  have achieve l r (hr : r≤N) : actual N c (fun i ↦ pref (h i)) (pref r) l=charge N h c r l := by
    induction l generalizing r with
    | nil => rfl
    | cons i l ih =>
      have join : pref r ∪ pref (h i)=pref (max r (h i)) := by ext j; simp [pref,lt_max_iff]
      change (N-(pref r).card)*c i+_=(_+_); rw [sz r hr,join,ih _ (max_le hr (cap i))]
  refine ⟨fun H hc l ↦ bound H hc l ∅ 0 (by simp),fun l ↦ zero ▸ achieve l 0 (by omega),?_⟩
  let last := fun r (l : List I) ↦ l.foldl (fun m i ↦ max m (h i)) r
  have app (u v : List I) r : charge N h c r (u++v)=charge N h c r u+charge N h c (last r u) v := by
    induction u generalizing r with
    | nil => simp [charge,last]
    | cons i u ih => simp [charge,last,ih,add_assoc]
  have norm (l : List I) r : let z := splitScan h r l
      (z.1++z.2).Perm l ∧ (∀ j ∈ z.1,r<h j) ∧ z.1.Pairwise (fun i j ↦ h i<h j) ∧
      r≤last r z.1 ∧ (∀ j ∈ z.2,h j≤last r z.1) ∧ charge N h c r (z.1++z.2)≤charge N h c r l := by
    induction l generalizing r with
    | nil => simp [splitScan,charge,last]
    | cons i l ih =>
      by_cases recd : r<h i
      · have hl := ih (h i); dsimp only at hl; dsimp only [splitScan]
        rw [max_eq_right recd.le,ite_eq_left recd]
        obtain ⟨perm,greater,ordered,fin,suffix,cost⟩ := hl
        refine ⟨List.Perm.cons i perm,?_,List.pairwise_cons.mpr ⟨greater,ordered⟩,?_,?_,?_⟩
        · intro j hj; rcases List.mem_cons.mp hj with rfl|inTail
          · exact recd
          · exact recd.trans (greater _ inTail)
        · simpa [last,max_eq_right recd.le] using recd.le.trans fin
        · simpa [last,max_eq_right recd.le] using suffix
        · simpa [charge,max_eq_right recd.le] using Nat.add_le_add_left cost ((N-r)*c i)
      · have le := le_of_not_gt recd; obtain ⟨perm,greater,ordered,fin,suffix,cost⟩ := ih r
        dsimp only [splitScan]; rw [max_eq_left le,ite_eq_right recd]
        refine ⟨List.perm_middle.trans (List.Perm.cons i perm),greater,ordered,fin,?_,?_⟩
        · intro j hj; rcases List.mem_cons.mp hj with rfl|inTail
          · exact le.trans fin
          · exact suffix _ inTail
        · let u := (splitScan h r l).1; let v := (splitScan h r l).2
          change charge N h c r (u++i::v)≤(N-r)*c i+charge N h c (max r (h i)) l
          rw [app,charge,max_eq_left (le.trans fin),max_eq_left le]; rw [app] at cost
          change r≤last r u at fin
          change charge N h c r u + charge N h c (last r u) v ≤ charge N h c r l at cost
          change charge N h c r u+((N-last r u)*c i+charge N h c (last r u) v)≤_
          have save := Nat.mul_le_mul_right (c i) (show N-last r u≤N-r by omega); omega
  intro l; obtain ⟨perm,_,ord,_,suffix,red⟩ := norm l 0; exact ⟨perm,ord,suffix,red⟩

end MathlibExt.Probability.NestedWorstCaseScanSchedule
