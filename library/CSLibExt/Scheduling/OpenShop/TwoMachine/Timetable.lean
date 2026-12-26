/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.OpenShop.TwoMachine
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.MinMax

/-!
# Materialized Gonzalez–Sahni start times

Produce one entry `(job, start on machine one, start on machine two)` per original job.
The normalized construction partitions the nonpivot list into two stable groups and scans
them once with two running clocks. In particular, reading out the plan does not require
recomputing a sum over all earlier jobs separately at every returned entry.
-/

public section

namespace Cslib.Scheduling.TwoMachineOpenShop
open Finset
variable {n : ℕ}

private def order (a b : Fin n → ℕ) (k : Fin n) :=
  let rest := (List.finRange n).filter (fun i => i != k)
  rest.filter (fun i => decide (a i ≤ b i)) ++ rest.filter (fun i => decide (¬ a i ≤ b i))

private lemma order_spec (a b : Fin n → ℕ) (k : Fin n) :
    let l := order a b k
    l.toFinset = univ.erase k ∧ l.Nodup ∧ l.Pairwise (fun i j => rank a b i < rank a b j) := by
  let rest := (List.finRange n).filter (fun i => i != k)
  have perm : (order a b k).Perm rest := by
    unfold order; dsimp only
    have neg : (fun i => decide (¬ a i ≤ b i)) = (fun i => !decide (a i ≤ b i)) := by
      funext i; by_cases h : a i ≤ b i <;> simp [h]
    rw [neg]; exact List.filter_append_perm _ _
  have orig : (List.finRange n).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr; intro i j hi hj lt; simpa using lt
  have sorted := orig.sublist (List.filter_sublist (p := fun i => i != k) (l := List.finRange n))
  refine ⟨?_,perm.nodup_iff.mpr (List.nodup_finRange n |>.filter _),?_⟩
  · ext i; simp only [List.mem_toFinset,perm.mem_iff]; simp [rest]
  · apply List.pairwise_append.mpr; refine ⟨?_,?_,?_⟩
    · apply (sorted.sublist List.filter_sublist).imp_of_mem
      intro i j mi mj lt; simpa [rank,of_decide_eq_true (List.mem_filter.mp mi).2,
        of_decide_eq_true (List.mem_filter.mp mj).2] using lt
    · apply (sorted.sublist List.filter_sublist).imp_of_mem
      intro i j mi mj lt; simpa [rank,of_decide_eq_true (List.mem_filter.mp mi).2,
        of_decide_eq_true (List.mem_filter.mp mj).2] using lt
    · intro i mi j mj; rw [rank,ite_eq_left (of_decide_eq_true (List.mem_filter.mp mi).2),rank,
        ite_eq_right (of_decide_eq_true (List.mem_filter.mp mj).2)]; have := i.isLt; omega

private def scan (a b : Fin n → ℕ) (x y : ℕ) : List (Fin n) → List (Fin n × ℕ × ℕ)
  | [] => []
  | i::l => (i,x,y)::scan a b (x+a i) (y+b i) l

private theorem scan_eq (a b ρ : Fin n → ℕ) (l : List (Fin n)) (nd : l.Nodup)
    (inc : l.Pairwise (fun i j => ρ i < ρ j)) (x y : ℕ) : scan a b x y l =
      l.map (fun i => (i,x+priorLoad ρ a l.toFinset i,y+priorLoad ρ b l.toFinset i)) := by
  induction l generalizing x y with
  | nil => rfl
  | cons i l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp inc; obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have head (p : Fin n → ℕ) : priorLoad ρ p (i::l).toFinset i = 0 := by
      have zero : (i::l).toFinset.filter (fun j => ρ j < ρ i) = ∅ := by
        ext j; simp only [mem_filter,List.mem_toFinset,List.mem_cons,notMem_empty,iff_false]
        rintro ⟨rfl | m,h⟩
        · exact lt_irrefl _ h
        · exact (first _ m).not_gt h
      rw [priorLoad,zero,sum_empty]
    have extend (p : Fin n → ℕ) {j} (m : j ∈ l) :
        priorLoad ρ p (i::l).toFinset j = p i + priorLoad ρ p l.toFinset j := by
      simp [priorLoad,filter_insert,first j m,fresh]
    rw [scan,List.map_cons,ih tail rest]; simp only [head,Nat.add_zero,List.cons.injEq,true_and]
    apply List.map_congr_left; intro j m; simp only [extend a m,extend b m,Nat.add_assoc]

private def packed (a b : Fin n → ℕ) (k : Fin n) (T : ℕ) : List (Fin n × ℕ × ℕ) :=
  let l := order a b k
  (k,T-a k,0)::scan a b 0 (T-(l.map b).sum) l

private theorem packed_spec (a b : Fin n → ℕ) (k : Fin n) (T) :
    let P := pivotPlan a b k T; let ids := k::order a b k
    ids.Perm (List.finRange n) ∧ packed a b k T = ids.map (fun i => (i,P.left i,P.right i)) := by
  obtain ⟨setEq,nd,ord⟩ := order_spec a b k
  have pm (i : Fin n) : i ∈ order a b k ↔ i ≠ k := by
    have e := Finset.ext_iff.mp setEq i; simpa using e
  have fresh := (pm k).not.mpr (not_not_intro rfl)
  refine ⟨(List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fresh,nd⟩) (List.nodup_finRange n)).mpr
    (fun i => by simp [pm,Classical.em]),?_⟩
  rw [packed]
  dsimp only
  rw [scan_eq a b (rank a b) _ nd ord, List.sum_toFinset b nd |>.symm, setEq]
  simp only [List.map_cons,List.cons.injEq]; refine ⟨by simp [pivotPlan],?_⟩
  apply List.map_congr_left; intro i m; simp [pivotPlan,(pm i).mp m]

/-- **Emit all original labeled start times with two running clocks.** The normalized
rows pack nonpivot work left on the first machine and right on the second. If machine
roles were exchanged, exchange each emitted pair of times back. The list order is for
reporting and is not a required common processing permutation.

Source: materialized implementation here of a pivot construction for the Gonzalez–Sahni result
cited by H. Lu, Y. Yuan, X. Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop
Scheduling with a Single Unavailability Interval*, arXiv:2609.11693v1 (2026), [§1, p.
2](https://arxiv.org/pdf/2609.11693v1#page=2). Reference: T. Gonzalez and S. Sahni, *Open shop
scheduling to minimize finish time*, J. ACM 23 (1976), 665–679 (not read; unverified). -/
def timetable (a b : Fin n → ℕ) : List (Fin n × ℕ × ℕ) :=
  match (List.finRange n).maxOn? (fun i => min (a i) (b i)) with
  | none => []
  | some k => if a k ≤ b k then packed a b k (horizon a b) else
      (packed b a k (horizon a b)).map (fun (i,x,y) => (i,y,x))

/-- **The materialized timetable is the attaining schedule.** Every original job
appears once, and that entry's starts are exactly those in `solve`, on their designated
machines. No converted or virtual jobs appear in the output.

Source: verified here for the classical two-machine open shop described by H. Lu, Y. Yuan, X.
Liu, X. Han and Y. Zhou, *An FPTAS for Two-Machine Open-Shop Scheduling with a Single
Unavailability Interval*, arXiv:2609.11693v1 (2026),
[§1](https://arxiv.org/pdf/2609.11693v1#page=2). -/
theorem timetable_spec (a b : Fin n → ℕ) : ∃ ids : List (Fin n), ids.Perm (List.finRange n) ∧
    timetable a b = ids.map (fun i => (i,(solve a b).left i,(solve a b).right i)) := by
  cases h : (List.finRange n).maxOn? (fun i => min (a i) (b i)) with
  | none =>
    have empty : List.finRange n = [] := by
      by_contra ne; rw [List.maxOn?_eq_some_maxOn ne] at h; contradiction
    refine ⟨[],by rw [empty],?_⟩; simp [timetable,h]
  | some k =>
    by_cases l : a k ≤ b k
    · obtain ⟨perm,eq⟩ := packed_spec a b k (horizon a b)
      exact ⟨_,perm,by simpa [timetable,solve,h,l] using eq⟩
    · obtain ⟨perm,eq⟩ := packed_spec b a k (horizon a b)
      refine ⟨_,perm,?_⟩; simp only [timetable,solve,h,ite_eq_right l,eq,List.map_map]; rfl

end Cslib.Scheduling.TwoMachineOpenShop
