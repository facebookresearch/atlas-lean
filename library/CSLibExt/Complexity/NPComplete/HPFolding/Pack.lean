/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HPFolding.Frame
import Mathlib.Tactic

/-!
# Folding the packing word
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips

open MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

variable {d : Data} {xs : List Visit}

def panel (d : Data) (xs : List Visit) (n : ℕ) : Area := fun x y =>
  x ≤ edge d + 1 ∧ floorAt d xs n ≤ y ∧ y ≤ floorAt d xs (n+1) ∧
    (y = floorAt d xs (n+1) → x = edge d + 1) ∧ (y = floorAt d xs n → x ≤ edge d) ∧
    (floorAt d xs n < y → y < floorAt d xs (n+1) - 1 → x < -radius xs.length)

theorem Ready.panelDraw (h : Ready d xs) (n : ℕ) (hn : n < d.bins) :
    Draw (Cell (edge d)) (d.body [2,d.roof n]) (edge d+1,floorAt d xs (n+1))
      (edge d,floorAt d xs n) (panel d xs n) := by
  let a := floorAt d xs (n+1)
  let b := floorAt d xs n
  have ha : a ≤ edge d := by rw [← h.top]; exact (growth d xs).monotone hn
  have hb : 2 ≤ b := by
    have := (growth d xs).monotone (Nat.zero_le n)
    rw [show floorAt d xs 0 = 2 by simp [floorAt]] at this
    exact this
  have gap : b + 2 ≤ a := by unfold a b; rw [steps]; omega
  have start := bend (m := edge d) (x := edge d+1) (a := a) (b := a-1) (by omega) (by omega)
  have bar := (straightRow d (a := a-1) (by omega)).flip
  rw [Wet, List.reverse_replicate] at bar
  have top := start.join bar (by simp only [Step]; omega) (by unfold Bar; intros; omega)
  obtain ⟨r,hr,harch⟩ := h.roofArc n hn
  change Draw _ _ (-1,a-1) (-1,b) (fun x i => Arc (a-1) b r r (-x) i) at harch
  have arch := top.join harch (by simp [Step])
    (by unfold Merge Bar Arc; intros; omega)
  have full := arch.join (straightRow d (a := b) (by omega)) (by simp [Step])
    (by unfold Merge Bar Arc; intros; omega)
  have q := full.widen (S := panel d xs n) (by
    intro x y hy
    change x ≤ edge d + 1 ∧ b ≤ y ∧ y ≤ a ∧ (y = a → x = edge d + 1) ∧
      (y = b → x ≤ edge d) ∧ (b < y → y < a - 1 → x < -radius xs.length)
    unfold Merge Bar Arc Span at hy
    rcases hy with ((h₁ | h₁) | h₁) | h₁ <;> omega)
  simpa only [Data.body, List.flatMap_cons, List.flatMap_nil, List.append_nil, Dry, Wet,
    List.append_assoc] using q

theorem Ready.bandsDraw (h : Ready d xs) (n : ℕ) (hn : n ≤ d.bins) :
    Draw (Cell (edge d)) (bands d n) (edge d+1,floorAt d xs n) (edge d,0) (slab d xs n) := by
  induction n with
  | zero => exact ground _ _
  | succ n ih =>
    have full := (h.panelDraw n hn).join (ih (by omega)) (by simp only [Step]; omega) (by
      intro x y h₁ h₂
      have h₃ := h₁.2.1
      have h₄ := h₂.2.1
      have he : y = floorAt d xs n := by omega
      have := h₁.2.2.2.2.1 he
      have := h₂.2.2.2.1 he
      omega)
    have fl : 2 ≤ floorAt d xs n := by
      have := (growth d xs).monotone (Nat.zero_le n)
      simpa only [floorAt, Finset.range_zero, Finset.sum_empty, add_zero] using this
    have lt := growth d xs (show n < n+1 by omega)
    have q := full.widen (S := slab d xs (n+1)) (by
      intro x y hy
      rcases hy with a | b
      · refine ⟨a.1,a.2.2.1, by have := a.2.1; omega, a.2.2.2.1, ?_⟩
        rintro ⟨i,hi,h₁,h₂⟩
        simp only [initial] at h₁ h₂
        rcases (show i ≤ n by omega).eq_or_lt with rfl | hi'
        · exact a.2.2.2.2.2 (by omega) (by omega)
        · have := (growth d xs).monotone (show i+1 ≤ n by omega)
          have := a.2.1
          omega
      · have hh := b.2.1
        refine ⟨b.1,by omega,b.2.2.1,by omega,?_⟩
        rintro ⟨i,hi,h₁,h₂⟩
        rcases (show i ≤ n by omega).eq_or_lt with rfl | hi'
        · simp only [initial] at h₁; omega
        · exact b.2.2.2.2 ⟨_,hi',h₁,h₂⟩)
    simpa only [bands, List.range_succ, List.reverse_append, List.reverse_singleton,
      List.cons_append, List.nil_append, List.flatMap_cons, Data.body, List.append_assoc,
      List.flatMap_nil, List.append_nil] using q

theorem Ready.draw (h : Ready d xs) :
    Filled d (stem d) 0 0 (radius xs.length) ((initial d xs).free d.bins) := by
  have hm : 4 ≤ edge d := by unfold edge; have := (dimensions d).minWidth; omega
  have first : Draw (Cell (edge d)) [false] (-1,edge d) (-1,edge d) (Bar (-1) (-1) (edge d)) := by
    have h' := horiz (a := -1) (b := -1) (y := edge d) le_rfl (Cell (edge d)) false (by
      unfold Cell; intro x h₁ h₂; simp only [Bool.false_eq_true, false_iff]; omega)
    exact h'
  have top := first.join (capDraw d (edge d) (edge d+1) (.inr ⟨rfl,rfl⟩))
    (by simp [Step]) (by unfold Bar; intros; omega)
  have lower := h.bandsDraw d.bins le_rfl
  rw [h.top] at lower
  have full := top.join lower (by simp only [Step]; omega) (by
    intro x y hh hq
    have hx := hq.2.1
    have ht := hq.2.2.2.1
    rw [h.top] at hx ht
    unfold Merge Bar at hh
    omega)
  have q := full.widen (S := Past d 0 0 (radius xs.length) ((initial d xs).free d.bins)) (by
    intro x y e
    rw [Past, show reach d 0 = 1 by simp [reach]]
    rcases e with e | e
    · unfold Merge Bar at e
      refine ⟨by omega,by omega,?_⟩
      rintro ⟨i,hi,-,hh⟩
      simp only [initial] at hh
      have hx := (growth d xs).monotone (show i + 1 ≤ d.bins from hi)
      rw [h.top] at hx
      omega
    · exact ⟨e.1,e.2.2.1,e.2.2.2.2⟩)
  unfold Filled
  simpa only [stem, Data.frame, bands, List.append_assoc] using q

theorem pack (d : Data) (h : Valid d) (he : ExactFourBin d.p d.target d.items) :
    HPFoldingFeasible 2 d.problem := by
  obtain ⟨xs,hr,hx,hb⟩ := schedule d he
  have hl (l : List ℕ) : (l.flatMap d.tour).length = l.length * (2*d.half) := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul l.length]
      simp only [Data.tour, Data.half, List.length_append, List.length_replicate,
        List.length_cons, List.length_nil]
      have := h.pos
      omega
  have hv : xs.length = d.visits := by
    rw [← List.length_map (f := Prod.snd) (as := xs), hx]
    exact hl d.items
  have ready : Ready d xs := ⟨hr,hx,hv,hb⟩
  exact finish hr hx hv ready.initialState ready.draw

end MetaMathlibExt.Complexity.NPComplete.HPFolding.Strips
