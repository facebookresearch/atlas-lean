/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Slots
import Mathlib.Tactic

/-!
# Drawing the visits in chain order
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

variable {d : Data} {xs : List Visit} {i j t : ℕ} {y : ℤ} {s : Slots} {p : List Bool}

def visitWord (d : Data) (xs : List Visit) (t : ℕ) :=
  d.body (((xs.map Prod.snd).zipIdx t).flatMap fun a => d.layer a.1 a.2)

theorem Route.run (route : Route d.bins i j xs) (ht : xs.length ≤ d.visits)
    (st : State d xs i y s) (done : Filled d p t y (radius xs.length) (s.free d.bins)) :
    ∃ s' y', State d [] j y' s' ∧
      Filled d (p ++ visitWord d xs t) (t+xs.length) y' (radius 0) (s'.free d.bins) := by
  induction route generalizing s y p t with
  | nil =>
    rw [show visitWord d [] t = [] by rfl, List.append_nil]
    exact ⟨s,y,st,done⟩
  | @up b j w xs hb hw _ ih =>
    obtain ⟨s₁,y₁,h₁,e₁⟩ := st.step (j := b+1) hb hw (.inl ⟨rfl,rfl⟩) ht done
    obtain ⟨s₂,y₂,h₂,e₂⟩ := ih (Nat.le_of_succ_le ht) h₁ e₁
    refine ⟨s₂,y₂,h₂,?_⟩
    simpa only [visitWord, List.map_cons, List.zipIdx_cons, List.flatMap_cons, Data.body,
      List.flatMap_append, List.append_assoc, List.length_cons, add_assoc,
      add_comm 1 xs.length] using e₂
  | @down b j w xs hb hw _ ih =>
    obtain ⟨s₁,y₁,h₁,e₁⟩ := st.step (j := b) hb hw (.inr ⟨rfl,rfl⟩) ht done
    obtain ⟨s₂,y₂,h₂,e₂⟩ := ih (Nat.le_of_succ_le ht) h₁ e₁
    refine ⟨s₂,y₂,h₂,?_⟩
    simpa only [visitWord, List.map_cons, List.zipIdx_cons, List.flatMap_cons, Data.body,
      List.flatMap_append, List.append_assoc, List.length_cons, add_assoc,
      add_comm 1 xs.length] using e₂

def Slots.rest (s : Slots) (n i : ℕ) (z : ℤ) :=
  ∃ b, i ≤ b ∧ b < n ∧ s.lo b ≤ z ∧ z ≤ s.hi b

theorem State.centres {y₀ : ℤ} (st : State d [] 0 y₀ s)
    (hy : 0 ≤ y ∧ y ≤ edge d) (hp : y % 2 = 0) (lt : ∀ b, i ≤ b → b < d.bins → y < s.lo b)
    (done : Filled d p (d.waves.length + i) y (radius 0) (s.rest d.bins i))
    (n : ℕ) (he : i + n = d.bins) :
    ∃ y', Filled d (p ++ d.body ((List.range' i n).flatMap d.centre))
      (d.waves.length + d.bins) y' (radius 0) (s.rest d.bins d.bins) := by
  induction n generalizing i y p with
  | zero =>
    rw [Nat.add_zero] at he
    subst i
    rw [show d.body ((List.range' d.bins 0).flatMap d.centre) = [] by rfl, List.append_nil]
    exact ⟨_,done⟩
  | succ n ih =>
    have hi : i < d.bins := by omega
    have bounds := st.bound i hi
    have ⟨_,h₁,h₂⟩ := st.above i hi (Nat.zero_le _)
    have size := st.exactSize i hi
    rw [show load i [] = 0 by rfl] at size
    have hc : 2 ≤ d.core := by unfold Data.core; omega
    have smaller (v : ℤ) (hv : s.rest d.bins (i+1) v) : s.hi i < v := by
      obtain ⟨b,hi',hb,hv,-⟩ := hv
      exact (st.ordered i b hi' hb).trans_le hv
    have next := done.centre (a := s.lo i) (b := s.hi i) hy hp (by omega) h₁ (lt i le_rfl hi)
      (by omega) bounds.2 (fun v h h' => ⟨i,le_rfl,hi,h,h'⟩) (by
        rintro v ⟨b,ht,hb,hv⟩; exact ⟨b,by omega,hb,hv⟩) smaller
    obtain ⟨y',h⟩ := ih (i := i+1) (by omega) h₂ (fun b hlt hb => st.ordered i b hlt hb)
      next (by omega)
    refine ⟨y',?_⟩
    simpa only [Data.body, Data.centre, List.range'_succ, List.flatMap_cons, List.flatMap_append,
      List.flatMap_nil, List.nil_append, strands, Dry, Wet, List.append_assoc] using h

def stem (d : Data) := [false] ++ d.cap ++ d.body d.frame ++ [false,false] ++ d.cap

theorem finish (r : Route d.bins 0 0 xs) (hx : xs.map Prod.snd = d.waves)
    (hv : xs.length = d.visits) (st : State d xs 0 0 s)
    (frame : Filled d (stem d) 0 0 (radius xs.length) (s.free d.bins)) :
    HPFoldingFeasible 2 d.problem := by
  obtain ⟨s', y', state, path⟩ := r.run hv.le st frame
  have hlen : xs.length = d.waves.length := by rw [← hx, List.length_map]
  have he : (s'.free d.bins) = s'.rest d.bins 0 := by
    funext i
    simp [Slots.free, Slots.rest]
  rw [he, zero_add, hlen, ← Nat.add_zero d.waves.length] at path
  obtain ⟨z, h⟩ := state.centres state.level state.parity
    (fun b _ hb => (state.above b hb (Nat.zero_le _)).1) path d.bins (by omega)
  have cap : Draw (Cell (edge d)) [false] (edge d+1,z) (edge d+1,z)
      (Bar (edge d+1) (edge d+1) z) := by
    have hh := horiz (a := edge d+1) (b := edge d+1) (y := z) le_rfl (Cell (edge d)) false
      (by intro x h₁ h₂; simp only [Cell, Bool.false_eq_true, false_iff]; omega)
    rw [show (edge d+1-(edge d+1)+1).toNat = 1 by omega] at hh
    exact hh
  have full := Draw.join h cap (by simp only [Step]; omega) (by
    intro x i hx hi
    have := hx.2.1 hi.2.2
    have := hi.1
    omega)
  apply feasible_of_draw d (a := (-1,edge d)) (b := (edge d+1,z)) (R := Merge _ _)
  simpa only [visitWord, stem, Data.chain, Data.payload, Data.body, hx, List.range_eq_range',
    List.flatMap_append, List.append_assoc, edge] using full

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
