/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-! # Calibrating the width of a reflecting tape from timed addresses -/

@[expose] public section
namespace WallPhase
open Finset

/-- **A reflected head at address $x$ has one of two unfolded phases modulo twice the width.**
The left wall is at zero, the right wall at the positive address $L$. In one tick
the unfolded coordinate advances by one. A log entry is a clock and a position.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
addressed tape moves. The reflected log is local. Defined here. -/
def fits (log : Finset (ℤ × ℤ)) (L c : ℤ) := 0<L ∧ ∀ e ∈ log,0≤e.2 ∧ e.2≤L ∧
  (2*L ∣ e.1-e.2-c ∨ 2*L ∣ e.1+e.2-c)

/-- **Beyond a finite cutoff, compatible wall widths are either all present or all absent.**
Start with any nonempty log of nonnegative times and positions both bounded by $B$.
For any proposed width just two phases from one anchored entry suffice. At widths
above twice $B$ the log fits precisely when the addresses lie on one translated
absolute-value trajectory. If not, every admissible width is at most twice $B$.
Thus the unknown phase does not require a separate unbounded search.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
local head motion. The width cutoff and phase calibration are local. Proved here. -/
theorem widths (log : Finset (ℤ × ℤ)) (t x B : ℤ) (anchor : (t, x) ∈ log)
    (bounds : ∀ e ∈ log, 0 ≤ e.1 ∧ e.1 ≤ B ∧ 0 ≤ e.2 ∧ e.2 ≤ B) :
    let V := ∃ c : ℤ,∀ e ∈ log,e.2=|e.1-c|
    (∀ L,(∃ c,fits log L c) ↔ fits log L (t-x) ∨ fits log L (t+x)) ∧
      (∀ L,2*B < L → ((∃ c,fits log L c) ↔ V)) ∧
      ((∀ M : ℤ,∃ L ≥ M,∃ c,fits log L c) ↔ V) := by
  intro V
  have shift {L c d} (h : fits log L c) (cd : 2*L ∣ d-c) : fits log L d := by
    refine ⟨h.1,?_⟩; intro e m; obtain ⟨pos,le,v⟩ := h.2 e m; refine ⟨pos,le,?_⟩
    rcases v with v|v
    · left; convert dvd_sub v cd using 1; ring
    · right; convert dvd_sub v cd using 1; ring
  have phase L : (∃ c,fits log L c) ↔ fits log L (t-x) ∨ fits log L (t+x) := by
    constructor
    · rintro ⟨c,h⟩; obtain a|a := (h.2 _ anchor).2.2
      · exact Or.inl (shift h a)
      · exact Or.inr (shift h a)
    · rintro (h|h) <;> exact ⟨_,h⟩
  have large L (big : 2*B < L) : (∃ c,fits log L c) ↔ V := by
    have base := bounds _ anchor; change 0≤t ∧ t≤B ∧ 0≤x ∧ x≤B at base
    have small {z : ℤ} (lo : -(2*L) < z) (hi : z < 2*L) (d : 2*L ∣ z) : z=0 := by
      obtain ⟨k,rfl⟩ := d; rcases lt_trichotomy k 0 with h|h|h
      · have e := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show 0≤2*L by omega); nlinarith
      · simp [h]
      · have e := mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤2*L by omega); nlinarith
    constructor
    · intro ok; have test c (fit : fits log L c) (lo : -B≤c) (hi : c≤2*B) : V := by
        refine ⟨c,?_⟩; intro e m; have b := bounds e m; obtain p|p := (fit.2 e m).2.2
        · have eq := small (z:=e.1-e.2-c) (by omega) (by omega) p; rw [abs_eq_max_neg]; omega
        · have eq := small (z:=e.1+e.2-c) (by omega) (by omega) p; rw [abs_eq_max_neg]; omega
      rcases (phase _).1 ok with h|h <;> exact test _ h (by omega) (by omega)
    · rintro ⟨c,h⟩; refine ⟨c,by omega,?_⟩; intro e m; have b := bounds e m; have val := h e m
      refine ⟨b.2.2.1,by omega,?_⟩; rw [abs_eq_max_neg] at val; by_cases side : c≤e.1
      · left; rw [show e.1-e.2-c=0 by omega]; exact dvd_zero _
      · right; rw [show e.1+e.2-c=0 by omega]; exact dvd_zero _
  refine ⟨phase,large,⟨?_,?_⟩⟩
  · intro all; obtain ⟨L,lo,ok⟩ := all (2*B+1); exact (large _ (by omega)).1 ok
  · intro v M; exact ⟨max M (2*B+1),le_max_left ..,(large _ (by omega)).2 v⟩

end WallPhase
