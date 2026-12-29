/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Exact majority spectrum for partitions of a fixed binary verdict pool -/

@[expose] public section
namespace VoteBatches

/-- **The number of positive batches counts rows with more than $k$ positive tickets.**
For rows of size $2k+1$ this is strict majority. Ticket values are fixed, with no
assumption of independence or random allocation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, independent repetitions and majority, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book uses majority votes for
repetition. Defined here. -/
def wins (k : Nat) (bs : List (List Bool)) := bs.countP (fun s => k<s.count true)

/-- **Two capacity inequalities characterize the attainable counts of positive majorities.**
Partition the given pool into $m$ batches, each containing $2k+1$ tickets. With $G$
positive tickets, precisely $w$ batches can have a positive majority if and only if
$w≤m$ and $(k+1)w≤G≤km+(k+1)w$. Batches keep their full size and every ticket is used.
There are no exceptions for zero batches or for batches of size one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, independent repetitions and majority, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text describes majority
amplification. Proved here. -/
theorem spectrum (pool : List Bool) (m k w : Nat) (len : pool.length = (2 * k + 1) * m) :
    (∃ bs : List (List Bool), bs.length=m ∧ (∀ row ∈ bs,row.length=2*k+1) ∧
      bs.flatten.Perm pool ∧ wins k bs=w) ↔
    w≤m ∧ (k+1)*w≤pool.count true ∧ pool.count true≤k*m+(k+1)*w := by
  let H := 2*k+1
  have bounds (bs : List (List Bool)) (width : ∀ r ∈ bs,r.length=H) :
      wins k bs≤bs.length ∧ (k+1)*wins k bs≤bs.flatten.count true ∧
      bs.flatten.count true≤k*bs.length+(k+1)*wins k bs := by
    induction bs with
    | nil => simp [wins]
    | cons r bs ih =>
      have old := ih (fun s m => width _ (List.mem_cons_of_mem _ m))
      have lim := (List.count_le_length (a:=true) (l:=r)).trans_eq (width r (by simp))
      dsimp [H] at lim; by_cases good : k<r.count true
      · have inc : wins k (r::bs)=wins k bs+1 := by simp [wins,good]
        rw [inc]
        simp only [List.length_cons,List.flatten_cons,List.count_append,Nat.mul_succ]; omega
      · have inc : wins k (r::bs)=wins k bs := by simp [wins,good]
        rw [inc]
        simp only [List.length_cons,List.flatten_cons,List.count_append,Nat.mul_succ]; omega
  constructor
  · rintro ⟨bs,rfl,width,per,rfl⟩; simpa only [per.count_eq true] using bounds bs width
  · rintro ⟨wm,lo,hi⟩
    have fill (a b n g : Nat) (ab : a≤b) (low : a*n≤g) (high : g≤b*n) :
        ∃ xs : List Nat,xs.length=n ∧ xs.sum=g ∧ ∀ x ∈ xs,a≤x ∧ x≤b := by
      induction n generalizing g with
      | zero =>
        have z : g=0 := by simpa using high
        exact ⟨[],rfl,z.symm,by simp⟩
      | succ n ih =>
        let v := max a (g-b*n)
        simp only [Nat.mul_succ] at low high
        have base := Nat.mul_le_mul_right n ab
        have v1 : a≤v := le_max_left ..; have v2 : v≤b := by dsimp [v]; omega
        have below : a*n≤g-v := by dsimp [v]; omega
        have above : g-v≤b*n := by dsimp [v]; omega
        obtain ⟨xs,l,z,range⟩ := ih (g-v) below above
        refine ⟨v::xs,by simp [l],by simp [z,v]; omega,?_⟩; intro x mem
        rcases List.mem_cons.mp mem with rfl|m
        · exact ⟨v1,v2⟩
        · exact range _ m
    let G := pool.count true; let n := m-w; let g := max ((k+1)*w) (G-k*n)
    have split : m=n+w := by dsimp [n]; omega
    have cap := List.count_le_length (a:=true) (l:=pool); rw [len,split,Nat.mul_add] at cap
    change (k+1)*w≤G at lo; change G≤k*m+(k+1)*w at hi; rw [split,Nat.mul_add] at hi
    have capW : (k+1)*w≤H*w := Nat.mul_le_mul_right _ (by dsimp [H]; omega)
    have z1 : g≤H*w := by
      apply max_le capW; have eq : k*w+(k+1)*w=H*w := by dsimp [H]; ring
      omega
    have z2 : g≤G := by dsimp [g]; omega
    obtain ⟨x,lx,sx,rx⟩ := fill (k+1) H w g (by dsimp [H]; omega) (le_max_left ..) z1
    obtain ⟨y,ly,sy,ry⟩ := fill 0 k n (G-g) (by omega) (by simp) (by dsimp [g]; omega)
    let row (v : Nat) := List.replicate v true++List.replicate (H-v) false
    have shape (v : Nat) (le : v≤H) : (row v).length=H := by simp [row]; omega
    have votes (v : Nat) : (row v).count true=v := by simp [row,List.count_replicate]
    let bs := x.map row++y.map row
    have all (v : Nat) (mem : v ∈ x++y) : v≤H := by
      rcases List.mem_append.mp mem with p|p
      · exact (rx _ p).2
      · exact (ry _ p).2.trans (by dsimp [H]; omega)
    have width (v : List Bool) (m : v ∈ bs) : v.length=H := by
      dsimp [bs] at m; simp only [List.mem_append,List.mem_map] at m
      rcases m with ⟨z,h,rfl⟩|⟨z,h,rfl⟩ <;> apply shape <;> apply all <;> simp [h]
    have nb : bs.length=m := by simp [bs,lx,ly,split,Nat.add_comm]
    have count (xs : List Nat) : (xs.map row).flatten.count true=xs.sum := by
      induction xs with | nil => rfl | cons z xs ih => simp [ih,votes]
    have good : bs.flatten.count true=G := by simp [bs,count,sx,sy]; omega
    have size : bs.flatten.length=pool.length := by
      rw [List.length_flatten,List.map_congr_left (g:=fun _ => H) width,len]
      simp [nb,H,Nat.mul_comm]
    have mass (s : List Bool) : s.count false+s.count true=s.length := by
      induction s with | nil => rfl | cons v s ih => cases v <;> simp_all <;> omega
    refine ⟨bs,nb,width,List.perm_iff_count.mpr ?_,?_⟩
    · intro v; cases v
      · have := mass bs.flatten; have := mass pool; dsimp [G] at good; omega
      · exact good
    · simp only [wins,bs,List.countP_append,List.countP_map,Function.comp_def,votes]
      have yes : x.countP (fun v => decide (k<v))=x.length := List.countP_eq_length.mpr (by
        intro v h; exact decide_eq_true (by have := (rx v h).1; omega))
      have no : y.countP (fun v => decide (k<v))=0 := List.countP_eq_zero.mpr (by
        intro v h; simp [(ry v h).2])
      omega

end VoteBatches
