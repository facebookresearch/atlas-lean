/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic

/-! # Total seek bills on a bounded tape -/

@[expose] public section
namespace SeekTrace
open Finset

/-- **The total seek bill sums the unit distances to all requested addresses with multiplicity.**
The physical tape segment consists of the addresses zero through the given endpoint.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
tape positions and unit head moves. The batch bill is local. Defined here. -/
def bill (n : Nat) (m : Nat → Nat) (x : Nat) : Int :=
  ∑ a ∈ range (n+1),(m a : Int)*|(x : Int)-a|

/-- **A discrete slope gives the prefix population once the total demand is known.**
The reconstructed prefix excludes its upper endpoint. On a tape with a positive endpoint,
endpoint bills give the total; interior slopes give twice a prefix count minus that total.
Integer division is used also for untrusted traces, whose reconstructions must then pass the
forward test.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed cell locations. The reconstruction is local. Defined here. -/
def initialMass (n : Nat) (F : Nat → Int) (j : Nat) : Int :=
  let total := (F 0+F n)/(n : Int)
  if j=0 then 0 else if n < j then total else (total+F j-F (j-1))/2

/-- **Endpoint bills and consecutive slopes recover every request and recognize realizable traces.**
For a nontrivial tape, consecutive reconstructed prefixes differ by the multiplicity
at that address. Thus forward evaluation of the candidate histogram tests arbitrary
integer readings, with no existential search. Only readings and demands on the tape
are identified. A zero population and repetitions at either endpoint are allowed.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape addresses and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives unit
steps on a tape. The inverse and recognition test are local. Proved here. -/
theorem recover {n : Nat} (pos : 0 < n) (F : Nat → Int) :
    let guess := fun j => (initialMass n F (j+1)-initialMass n F j).toNat
    (∀ m : Nat → Nat,(∀ x ≤ n,F x=bill n m x) →
      ∀ j ≤ n,(m j : Int)=initialMass n F (j+1)-initialMass n F j) ∧
      ((∃ m,∀ x ≤ n,F x=bill n m x) ↔ ∀ x ≤ n,F x=bill n guess x) := by
  intro guess
  have inv (m : Nat → Nat) (ok : ∀ x ≤ n,F x=bill n m x) :
      ∀ j ≤ n,(m j : Int)=initialMass n F (j+1)-initialMass n F j := by
    let mass (k : Nat) := ∑ a ∈ range k,(m a : Int)
    have ends : F 0+F n=(n : Int)*mass (n+1) := by
      rw [ok 0 (by omega),ok n le_rfl]; simp only [bill,mass,←sum_add_distrib,mul_sum]
      apply sum_congr rfl; intro a am
      have le : (a : Int) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp am)
      rw [abs_of_nonpos (by simp),abs_of_nonneg (by omega)]; ring
    have total : (F 0+F n)/(n : Int)=mass (n+1) := by
      rw [ends,Int.mul_ediv_cancel_left _ (by exact_mod_cast pos.ne' : (n : Int)≠0)]
    have slope (x : Nat) (h : x < n) : F (x+1)-F x=2*mass (x+1)-mass (n+1) := by
      rw [ok _ h,ok _ h.le]; simp only [bill,←sum_sub_distrib]
      have prefixSum : mass (x+1)=∑ a ∈ range (n+1),if a ≤ x then (m a : Int) else 0 := by
        have eq : (range (n+1)).filter (fun a => a ≤ x)=range (x+1) := by ext a; simp; omega
        rw [←sum_filter,eq]
      rw [prefixSum,mul_sum]; dsimp only [mass]; rw [←sum_sub_distrib]; apply sum_congr rfl
      intro a _; push_cast; by_cases le : a ≤ x
      · rw [ite_eq_left le,abs_of_nonneg (by omega),abs_of_nonneg (by omega)]; ring
      · rw [ite_eq_right le,abs_of_nonpos (by omega),abs_of_nonpos (by omega)]; ring
    have pre (j : Nat) (h : j ≤ n+1) : initialMass n F j=mass j := by
      rw [initialMass,total]; split_ifs with z out
      · subst j; simp [mass]
      · congr 1; omega
      · obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z; have d := slope a (by omega)
        simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]; omega
    intro j bound; rw [pre _ (by omega),pre _ (by omega)]; simp [mass,sum_range_succ]
  refine ⟨inv,?_,fun h => ⟨guess,h⟩⟩; rintro ⟨m,ok⟩ x le; rw [ok x le]
  apply sum_congr rfl; intro a am; have bound := Nat.le_of_lt_succ (mem_range.mp am)
  have eq : guess a=m a := by dsimp only [guess]; rw [←inv m ok a bound]; rfl
  rw [eq]

end SeekTrace
