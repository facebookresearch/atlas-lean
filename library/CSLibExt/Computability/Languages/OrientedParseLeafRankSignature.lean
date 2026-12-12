/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.InorderRegisterSpineRotationIslands
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Rank histograms along a distinguished parse branch -/

@[expose] public section
namespace LeafOffsets

/-- **An off-path sibling is an ordered binary parse subtree.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered binary branching. Shapes use `RegisterIslands.Tree`. -/
abbrev Shape := RegisterIslands.Tree

/-- **The sibling's displacement is its number of leaves.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
terminal occurrences. The leaf count is `RegisterIslands.size`. -/
abbrev size := RegisterIslands.size

/-- **The rank list records one zero-based rank for each sequence of path orientations.**
Start at the marked leaf. A sibling placed after its child leaves the rank alone;
placing it before the child shifts every rank by the sibling's entire leaf count.
Multiplicities are retained when different choices give the same position.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered children. The orientation rank list is local. Defined here. -/
def ranks : List Shape → List Nat
  | [] => [0] | s::w => ranks w ++ (ranks w).map (size s+·)

private def hist : List Nat → Nat → Nat
  | [],j => if j=0 then 1 else 0
  | a::w,j => hist w j+(if a ≤ j then hist w (j-a) else 0)

private theorem perm {w v : List Nat} (h : w.Perm v) : hist w=hist v := by
  induction h with
  | nil => rfl
  | cons x _ ih => funext j; simp only [hist,ih]
  | swap x y w =>
    funext j; have e : j-x-y=j-y-x := by omega
    simp only [hist,e]; split_ifs <;> omega
  | trans _ _ a b => exact a.trans b

/-- **The entire leaf-rank histogram determines exactly the multiset of sibling sizes.**
Two branches have the same number of choices at every rank precisely when the lists
of their sibling leaf counts differ only by permutation. This includes repeated
sizes, collisions between different subset sums and a branch with no siblings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, ordered binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary parse shapes. Recovery of the size multiset is local. Proved here. -/
theorem identify (u v : List Shape) :
    (∀ j,(ranks u).count j=(ranks v).count j) ↔ (u.map size).Perm (v.map size) := by
  have pos (s : Shape) : 0 < size s := by induction s <;> simp_all [size, RegisterIslands.size]
  have shifted (a j : Nat) (w : List Nat) : (w.map (a+·)).count j=
      if a ≤ j then w.count (j-a) else 0 := by
    induction w with
    | nil => simp
    | cons x w ih => simp only [List.map_cons,List.count_cons,ih]; split_ifs <;> simp_all <;> omega
  have count (p : List Shape) (j) : (ranks p).count j=hist (p.map size) j := by
    induction p generalizing j with
    | nil => by_cases eq : j=0 <;> simp [ranks,hist,eq,eq_comm]
    | cons a p ih => simp only [ranks,List.count_append,shifted,List.map_cons,hist,ih]
  have zero (w : List Nat) : 0 < hist w 0 := by induction w <;> simp_all [hist]
  have hit {w : List Nat} {a} (m : a ∈ w) : 0 < hist w a := by
    induction w with
    | nil => simp at m
    | cons b w ih => rcases List.mem_cons.mp m with rfl|m
                     · simp [hist]; have := zero w; omega
                     · have h := ih m; simp only [hist]; omega
  have small (w : List Nat) (j) (hj : 0 < j) (h : 0 < hist w j) : ∃ a ∈ w,a ≤ j := by
    induction w with
    | nil => simp [hist,hj.ne'] at h
    | cons a w ih => by_cases le : a ≤ j
                     · exact ⟨a,by simp,le⟩
                     · simp only [hist,ite_eq_right le,Nat.add_zero] at h
                       obtain ⟨b,m,bj⟩ := ih h; exact ⟨b,List.mem_cons_of_mem _ m,bj⟩
  have cancel (a : Nat) (pa : 0 < a) (w v : List Nat) (e : hist (a::w)=hist (a::v)) :
      hist w=hist v := by
    funext j; induction j using Nat.strong_induction_on with | ind j ih =>
      have t := congrFun e j; simp only [hist] at t; by_cases le : a ≤ j
      · have eq := ih (j-a) (by omega); simp only [ite_eq_left le,eq] at t; omega
      · simpa only [ite_eq_right le,Nat.add_zero] using t
  have recover (n : Nat) (w v : List Nat) (len : w.length=n) (pw : ∀ a ∈ w,0 < a)
      (pv : ∀ a ∈ v,0 < a) (e : hist w=hist v) : w.Perm v := by
    induction n generalizing w v with
    | zero => have nil : w=[] := List.length_eq_zero_iff.mp len; subst w
              cases v with
              | nil => rfl
              | cons a v => have h := hit (List.mem_cons_self (a:=a) (l:=v)); rw [←e] at h
                            simp [hist,(pv a (by simp)).ne'] at h
    | succ n ih =>
      have ne : w.toFinset.Nonempty := by cases w <;> simp_all
      let a := w.toFinset.min' ne; have aw : a ∈ w := List.mem_toFinset.mp (Finset.min'_mem _ _)
      have p := hit aw; rw [e] at p; obtain ⟨b,bm,ba⟩ := small v a (pw _ aw) p
      have q := hit bm; rw [←e] at q; obtain ⟨c,cm,cb⟩ := small w b (pv _ bm) q
      have ac := Finset.min'_le _ c (List.mem_toFinset.mpr cm); have ab : a=b := by dsimp [a]; omega
      have av : a ∈ v := ab ▸ bm
      have left := List.perm_cons_erase aw; have right := List.perm_cons_erase av
      have h := cancel a (pw _ aw) _ _ ((perm left).symm.trans (e.trans (perm right)))
      have rem := ih (w.erase a) (v.erase a) (by rw [List.length_erase_of_mem aw,len]; omega)
        (fun b m => pw b (List.mem_of_mem_erase m)) (fun b m => pv b (List.mem_of_mem_erase m)) h
      exact left.trans ((rem.cons a).trans right.symm)
  simp only [count]; constructor
  · intro h; exact recover _ _ _ rfl (by simpa using fun s (_ : s ∈ u) => pos s)
      (by simpa using fun s (_ : s ∈ v) => pos s) (funext h)
  · intro h j; exact congrFun (perm h) j

end LeafOffsets
