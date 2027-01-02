/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PlanarMatchingCut.Gadgets

/-!
# Correctness of the graph realisation

The index of a vertex divided by six (in the column coordinate) specifies the state
from which it takes its colour. Reading just those states turns the matching-cut
conditions into the strip transitions, and conversely.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips

open MatchingCut Mode

private def Check (c : Dot → Bool) (ps : List Piece) := ∀ p ∈ ps, Holds c p

variable {m n x y i k : ℕ} {gs : List Gate} {g : Gate} {c : Dot → Bool} {w : ℕ → Wire}

private theorem idle_iff : Check c (idle m x) ↔
    ∀ y ≤ 4 * m, c (x + 1, y) = c (x, y) ∧ c (x + 2, y) = c (x, y) ∧ c (x + 3, y) = c (x, y) := by
  simp only [Check, idle, List.forall_mem_flatMap, List.mem_range, Nat.lt_succ_iff,
    drawWire, Bool.false_eq_true, ↓reduceIte, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, Holds]
  exact forall_congr' fun y => forall_congr' fun _ => by grind

private theorem wire_left {b : Bool} (h : Check c (drawWire x y b)) :
    c (x + 1, y) = c (x, y) ∧ c (x + 2, y) = c (x, y) := by
  cases b <;> simp [Check, drawWire, Holds] at h <;> grind

private theorem cell_left {o : Mode} (h : Check c (cell x i o))
    (hy : 4 * i < y) (hz : y ≤ 4 * i + 3) :
    c (x + 1, y) = c (x, y) ∧ c (x + 2, y) = c (x, y) := by
  have : y = 4 * i + 1 ∨ y = 4 * i + 2 ∨ y = 4 * i + 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact wire_left (b := offset o == 1) (fun p hp => h p (by simp [cell, hp]))
  · exact wire_left (b := offset o == 2) (fun p hp => h p (by simp [cell, hp]))
  · exact wire_left (b := offset o == 3) (fun p hp => h p (by simp [cell, hp]))

private theorem stage_left (h : Check c (stage m k g)) (hy : y ≤ 4 * m) :
    c (6 * k + 4, y) = c (6 * k + 3, y) ∧ c (6 * k + 5, y) = c (6 * k + 3, y) := by
  let i := y / 4
  by_cases he : y = 4 * i
  · have hi : i ≤ m := by omega
    rw [he]
    exact wire_left (x := 6 * k + 3) (b := false) (fun p hp => h p
      (mem_stage.mpr (.inl ⟨i, hi, hp⟩)))
  · have hi : i < m := by unfold i at *; omega
    apply cell_left (i := i) (x := 6 * k + 3) (o := mode g i)
    · exact fun p hp => h p (mem_stage.mpr (.inr (.inl ⟨i, hi, hp⟩)))
    · unfold i at *; omega
    · unfold i at *; omega

private def Normal (m n : ℕ) (c : Dot → Bool) (w : ℕ → Wire) :=
  ∀ x ≤ width n, ∀ y ≤ 4 * m, c (x, y) = w (x / 6) y

private theorem normal_of_check (h : Check c (pieces m gs)) :
    Normal m gs.length c (fun k y => c (6 * k, y)) := by
  have ha (k : ℕ) (hk : k < gs.length) : Check c (stage m k gs[k]) :=
    fun p hp => h p (mem_pieces.mpr (.inr (.inl ⟨k, hk, hp⟩)))
  have hi (k : ℕ) (hk : k ≤ gs.length) : Check c (idle m (6 * k)) := by
    cases k with
    | zero => exact fun p hp => h p (mem_pieces.mpr (.inl hp))
    | succ k =>
      rw [Nat.mul_succ]
      exact fun p hp => ha k hk p (mem_stage.mpr (.inr (.inr (.inr hp))))
  intro x hx y hy
  unfold width at hx
  let k := x / 6
  change c (x, y) = c (6 * k, y)
  have h₁ : 6 * k ≤ x := by unfold k; omega
  have h₂ : x ≤ 6 * k + 5 := by unfold k; omega
  have h₃ := idle_iff.mp (hi k (by omega)) y hy
  by_cases h' : x ≤ 6 * k + 3
  · have : x = 6 * k ∨ x = 6 * k + 1 ∨ x = 6 * k + 2 ∨ x = 6 * k + 3 := by omega
    grind
  · have h₄ := stage_left (ha k (by omega)) hy
    have : x = 6 * k + 4 ∨ x = 6 * k + 5 := by omega
    grind

private theorem normal_at (h : Normal m n c w) (hx : 6 * k + i ≤ width n) (hi : i < 6)
    (hy : y ≤ 4 * m) : c (6 * k + i, y) = w k y := by
  rw [h _ hx _ hy, show (6 * k + i) / 6 = k by omega]

private theorem cell_iff (h : Normal m n c w) (hk : k < n) (hi : i < m) (o : Mode)
    (he : w (k + 1) (4 * (i + 1)) = w k (4 * (i + 1)))
    (hb : w (k + 1) (4 * i) = w k (4 * i)) :
    Check c (cell (6 * k + 3) i o) ↔
      Local (w k (4 * i)) (w k (4 * (i + 1))) (row (w k) i) (row (w (k + 1)) i) o := by
  have h3 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 3) h (by unfold width; omega)
    (by decide) hy
  have h4 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 4) h (by unfold width; omega)
    (by decide) hy
  have h5 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 5) h (by unfold width; omega)
    (by decide) hy
  have h6 (y : ℕ) (hy : y ≤ 4 * m) : c (6 * k + 6, y) = w (k + 1) y := by
    rw [h _ (by unfold width; omega) _ hy, show (6 * k + 6) / 6 = k + 1 by omega]
  have hd : 4 * (i + 1) = 4 * i + 4 := by omega
  rw [hd] at he
  cases o <;> simp (disch := omega) [Check, cell, drawWire, switchAt, swaps, offset, Holds, Local,
    row, h3, h4, h5, h6, hd, he, hb, Prod.ext_iff] <;> grind

private theorem normal_idle (h : Normal m n c w) (hk : k ≤ n) : Check c (idle m (6 * k)) := by
  refine idle_iff.mpr fun y hy => ?_
  simp only [h _ (by unfold width; omega : 6 * k + 1 ≤ width n) _ hy,
    h _ (by unfold width; omega : 6 * k + 2 ≤ width n) _ hy,
    h _ (by unfold width; omega : 6 * k + 3 ≤ width n) _ hy,
    h _ (by unfold width; omega : 6 * k ≤ width n) _ hy,
    show (6 * k + 1) / 6 = k by omega, show (6 * k + 2) / 6 = k by omega,
    show (6 * k + 3) / 6 = k by omega, show 6 * k / 6 = k by omega, and_self]

private theorem stage_iff (h : Normal m n c w) (hk : k < n) :
    Check c (stage m k g) ↔ Link m g (w k) (w (k + 1)) := by
  have h3 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 3) h (by unfold width; omega)
    (by decide) hy
  have h4 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 4) h (by unfold width; omega)
    (by decide) hy
  have h5 (y : ℕ) (hy : y ≤ 4 * m) := normal_at (k := k) (i := 5) h (by unfold width; omega)
    (by decide) hy
  have h6 (y : ℕ) (hy : y ≤ 4 * m) : c (6 * k + 6, y) = w (k + 1) y := by
    rw [h _ (by unfold width; omega) _ hy, show (6 * k + 6) / 6 = k + 1 by omega]
  have hw (i) (hi : i ≤ m) : Check c (drawWire (6 * k + 3) (4 * i) false) ↔
      w (k + 1) (4 * i) = w k (4 * i) := by
    simp (disch := omega) [Check, drawWire, Holds, h3, h4, h5, h6, eq_comm]
  have ht (i) (hi : i + 1 < m) : Holds c (contact (6 * k + 3) i) ↔
      between (w k (4 * i + 3)) (w k (4 * (i + 1))) (w k (4 * (i + 1) + 1)) := by
    simp (disch := omega) [contact, Holds, h3, Nat.mul_succ]
  constructor
  · intro hc
    have hb (i) (hi : i ≤ m) := (hw i hi).mp (fun p hp => hc p (mem_stage.mpr (.inl ⟨i, hi, hp⟩)))
    refine ⟨hb, fun i hi => (cell_iff h hk hi _ (hb (i + 1) hi) (hb _ hi.le)).mp ?_,
      fun hg i hi => (ht i hi).mp (hc _ (mem_stage.mpr (.inr (.inr (.inl ⟨hg, i, hi, rfl⟩)))) )⟩
    exact fun p hp => hc p (mem_stage.mpr (.inr (.inl ⟨i, hi, hp⟩)))
  · rintro ⟨hb, hc, hg⟩ p hp
    rcases mem_stage.mp hp with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩ | ⟨ht', i, hi, rfl⟩ | hp
    · exact (hw i hi).mpr (hb _ hi) p hp
    · exact (cell_iff h hk hi _ (hb (i + 1) hi) (hb _ hi.le)).mpr (hc i hi) p hp
    · exact (ht i hi).mpr (hg ht' i hi)
    · rw [← Nat.mul_succ] at hp
      exact normal_idle h (k := k + 1) hk p hp

private theorem pins_iff (h : Normal m n c w) (hi : i < m) :
    Check c (pins n i) ↔
      row (w 0) i = (w 0 (4 * (i + 1)), w 0 (4 * (i + 1)), w 0 (4 * (i + 1))) ∧
      row (w n) i = (w n (4 * i), w n (4 * i), w n (4 * i)) := by
  have h₀ (y) (hy : y ≤ 4 * m) : c (0, y) = w 0 y := h 0 (by omega) _ hy
  have h₂ (y) (hy : y ≤ 4 * m) : c (2, y) = w 0 y := h 2 (by unfold width; omega) _ hy
  have hₙ (y) (hy : y ≤ 4 * m) : c (width n, y) = w n y := by
    rw [h _ le_rfl _ hy, show width n / 6 = n by unfold width; omega]
  have hprev (y) (hy : y ≤ 4 * m) : c (width n - 1, y) = w n y := by
    rw [h _ (by omega) _ hy, show (width n - 1) / 6 = n by unfold width; omega]
  simp (disch := omega) [Check, pins, Holds, row, h₀, h₂, hₙ, hprev, Nat.mul_succ]
  grind

private theorem cap_iff (h : Normal m gs.length c w) (ht : Trace m gs w) (hi : i + 1 < m) :
    Check c (cap gs.length i) ↔ w 0 (4 * i) = w 0 (4 * (i + 2)) ∧
      c (width gs.length + 1, 2 * i) = w 0 (4 * i) ∧
      c (width gs.length + 1, 2 * i + 1) = w 0 (4 * i) := by
  have hs (j : ℕ) (hj : j ≤ m) : c (capSide gs.length i, 4 * j) = w 0 (4 * j) := by
    unfold capSide
    split
    · exact h 0 (by omega) _ (by omega)
    · rw [h _ le_rfl _ (by omega), show width gs.length / 6 = gs.length by unfold width; omega]
      exact ht.border hj le_rfl
  simp only [Check, cap, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, Holds, show 4 * i + 8 = 4 * (i + 2) by omega, hs i (by omega), hs (i + 2) (by omega)]
  grind

theorem solution_iff (m : ℕ) (gs : List Gate) : Solution m gs ↔ BoardRun m gs := by
  constructor
  · rintro ⟨c, hc, ⟨x, y⟩, hu, hn⟩
    let w := fun k y => c (6 * k, y)
    have h : Normal m gs.length c w := normal_of_check hc
    have ht : Trace m gs w := fun k hk => (stage_iff h hk).mp
      (fun p hp => hc p (mem_pieces.mpr (.inr (.inl ⟨k, hk, hp⟩))))
    have hp (i) (hi : i < m) := (pins_iff h hi).mp
      (fun p hp => hc p (mem_pieces.mpr (.inr (.inr (.inl ⟨i, hi, hp⟩)))))
    have hd (i) (hi : i + 1 < m) := (cap_iff h ht hi).mp
      (fun p hp => hc p (mem_pieces.mpr (.inr (.inr (.inr ⟨i, hi, hp⟩)))))
    refine ⟨w, ht, ⟨fun i hi => (hp i hi).1, fun i hi => (hp i hi).2⟩,
      fun i hi => (hd i hi).1, ?_⟩
    simp only [Inside] at hu
    rcases hu with ⟨hx, hy⟩ | ⟨rfl, hy⟩
    · refine ⟨x / 6, by unfold width at hx; omega, y, hy, ?_⟩
      rw [h _ hx _ hy] at hn
      exact hn
    · have hi : y / 2 + 1 < m := by omega
      obtain ⟨_, h₁, h₂⟩ := hd _ hi
      have h₃ : c (width gs.length + 1, y) = w 0 (4 * (y / 2)) := by
        by_cases he : y = 2 * (y / 2)
        · exact (congrArg (fun t => c (width gs.length + 1, t)) he).trans h₁
        · exact (congrArg (fun t => c (width gs.length + 1, t))
            (by omega : y = 2 * (y / 2) + 1)).trans h₂
      rw [h₃] at hn
      exact ⟨0, by omega, _, by omega, hn⟩
  · rintro ⟨w, ht, hp, hr, x, hx, y, hy, hl⟩
    let c := fun d : Dot => if d.1 ≤ width gs.length then w (d.1 / 6) d.2 else w 0 (4 * (d.2 / 2))
    have h : Normal m gs.length c w := fun x hx y _ => by simp [c, hx]
    have ha : 6 * x ≤ width gs.length := by unfold width; omega
    refine ⟨c, ?_, (6 * x, y), .inl ⟨ha, hy⟩, by simpa [c, ha] using hl⟩
    intro p hmem
    rcases mem_pieces.mp hmem with hh | ⟨k, hk, hh⟩ | ⟨i, hi, hh⟩ | ⟨i, hi, hh⟩
    · exact normal_idle h (k := 0) (by omega) p hh
    · exact (stage_iff h hk).mpr (ht k hk) p hh
    · exact (pins_iff h hi).mpr ⟨hp.1 i hi, hp.2 i hi⟩ p hh
    · refine (cap_iff h ht hi).mpr ⟨hr i hi, ?_, ?_⟩ p hh <;>
        simp [c, show (2 * i + 1) / 2 = i by omega]

theorem boardGraph_feasible (hm : 0 < m) (gs : List Gate) :
    MatchingCutFeasible (boardGraph m gs) ↔
      Run (m := m) gs (fun _ => (false, false)) (fun _ => (true, true)) :=
  (feasible_iff_solution m gs).trans ((solution_iff m gs).trans (boardRun_iff hm gs))

end MetaMathlibExt.Complexity.NPComplete.PlanarMatchingCut.Strips
