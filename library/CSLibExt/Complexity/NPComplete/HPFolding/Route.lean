/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Strips
import Mathlib.Tactic

/-!
# Row allocations for a packing into bins of four items
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open Finset MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

abbrev Visit := ℕ × ℕ

def toll (b : ℕ) (xs : List Visit) : ℕ :=
  (xs.map fun e => if e.1 = b then e.2 else 0).sum

inductive Route (n : ℕ) : ℕ → ℕ → List Visit → Prop
  | nil (i : ℕ) : Route n i i []
  | up {i j w : ℕ} {xs : List Visit} (hi : i < n) (hw : w % 2 = 0)
      (next : Route n (i+1) j xs) : Route n i j ((i,w) :: xs)
  | down {i j w : ℕ} {xs : List Visit} (hi : i < n) (hw : w % 2 = 0)
      (next : Route n i j xs) : Route n (i+1) j ((i,w) :: xs)

variable {n i j k : ℕ} {xs ys : List Visit}

theorem Route.append (h : Route n i j xs) (h' : Route n j k ys) : Route n i k (xs ++ ys) := by
  induction h with
  | nil => exact h'
  | up h w _ ih => exact .up h w (ih h')
  | down h w _ ih => exact .down h w (ih h')

theorem dummy (n i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hn : 0 < n)
    (s : ℕ) (h : (i - j) + (j - i) ≤ s) (hp : (i + j + s) % 2 = 0) :
    ∃ xs, Route n i j xs ∧ xs.map Prod.snd = List.replicate s 0 := by
  induction s generalizing i with
  | zero =>
    have : i = j := by omega
    subst i; exact ⟨[], .nil _, rfl⟩
  | succ s ih =>
    by_cases go : i < j ∨ i = 0
    · obtain ⟨xs, hx, hy⟩ := ih (i+1) (by omega) (by omega) (by omega)
      exact ⟨(i,0) :: xs, .up (by omega) rfl hx, by rw [List.map_cons, hy, List.replicate_succ]⟩
    · cases i with
      | zero => omega
      | succ i =>
        obtain ⟨xs, hx, hy⟩ := ih i (by omega) (by omega) (by omega)
        exact ⟨(i,0) :: xs, .down (by omega) rfl hx, by rw [List.map_cons, hy, List.replicate_succ]⟩

theorem routeOne (d : Data) (a q : ℕ) (hq : q < d.p) :
    ∃ xs, Route d.bins 0 0 xs ∧ xs.map Prod.snd = d.tour a ∧
      ∀ b, toll b xs = if 2*q+1 = b then d.weight a else 0 := by
  have hn : d.bins = 2*d.p + 1 := rfl
  obtain ⟨l,hl,el⟩ := dummy d.bins 0 (2*q+1) (by omega) (by omega) (by omega)
    (2*d.p-1) (by omega) (by omega)
  obtain ⟨r,hr,er⟩ := dummy d.bins (2*q+2) 0 (by omega) (by omega) (by omega)
    (6*d.p-2) (by omega) (by omega)
  have hw : d.weight a % 2 = 0 := by rw [Data.weight, Data.scale, mul_assoc]; omega
  refine ⟨l ++ (2*q+1,d.weight a) :: r, hl.append (.up (by omega) hw hr), ?_, ?_⟩
  · rw [List.map_append, el, List.map_cons, er]
    simp only [Data.tour, List.append_assoc, List.cons_append, List.nil_append]
  · intro b
    have paid (xs : List Visit) (n : ℕ) (e : xs.map Prod.snd = List.replicate n 0) :
        toll b xs = 0 := by
      apply List.sum_eq_zero_iff.mpr
      intro v hv
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
      have h : p.2 ∈ List.replicate n 0 := e ▸ List.mem_map_of_mem (f := Prod.snd) hp
      simp only [(List.mem_replicate.mp h).2, ite_self]
    have ex := paid _ _ el
    have ey := paid _ _ er
    unfold toll at *
    rw [List.map_append, List.sum_append, ex, List.map_cons, List.sum_cons, ey, zero_add, add_zero]

theorem schedule (d : Data) (he : ExactFourBin d.p d.target d.items) :
    ∃ xs, Route d.bins 0 0 xs ∧ xs.map Prod.snd = d.waves ∧ ∀ b < d.bins, toll b xs = d.room b := by
  obtain ⟨bin, hc, hs⟩ := he
  have sched (l : List ℕ) (f : Fin l.length → Fin d.p) :
      ∃ xs, Route d.bins 0 0 xs ∧ xs.map Prod.snd = l.flatMap d.tour ∧
        ∀ b, toll b xs =
          ∑ i : Fin l.length, if 2*(f i).val+1 = b then d.weight (l.get i) else 0 := by
    induction l with
    | nil => exact ⟨[], .nil _, rfl, fun _ => by simp [toll]⟩
    | cons a l ih =>
      let q := f ⟨0,Nat.zero_lt_succ _⟩
      obtain ⟨x,hx,ex,px⟩ := routeOne d a q q.isLt
      obtain ⟨y,hy,ey,py⟩ := ih (fun i => f i.succ)
      refine ⟨x ++ y, hx.append hy, by rw [List.map_append, ex, ey, List.flatMap_cons], ?_⟩
      intro b
      have add : toll b (x ++ y) = toll b x + toll b y := by simp [toll]
      rw [add, px, py]
      change _ = ∑ i : Fin (l.length + 1), if 2*(f i).val+1 = b then
        d.weight ((a :: l).get i) else 0
      rw [Fin.sum_univ_succ]
      rfl
  obtain ⟨xs, r, e, hx⟩ := sched d.items bin
  refine ⟨xs,r,e,fun b hb => ?_⟩
  rw [hx, ← sum_filter, Data.room]
  split_ifs with hodd
  · let q : Fin d.p := ⟨b/2, by unfold Data.bins at hb; omega⟩
    have goal : (univ.filter fun i => 2*(bin i).val+1 = b) = univ.filter fun i => bin i = q := by
      ext i
      simp only [mem_filter, mem_univ, true_and, Fin.ext_iff, q]; omega
    rw [goal]
    simp only [Data.weight, ← mul_sum, sum_add_distrib, hs q, sum_const, smul_eq_mul, hc q,
      Data.budget]
  · rw [filter_false_of_mem (by intros; omega), sum_empty]

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
