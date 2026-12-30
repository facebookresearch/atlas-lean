/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeMania.Tail

/-!
# Local geometry of a switch

In the switch rows, reduce a neighbor test to a single box of width 37. Include the first
row of the vertical legs in the test. The three unused columns between neighboring boxes
rule out steps from one ring directly to another.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout

open Switch

variable {c : List (List ℕ)} {q j : ℕ} {v : ℕ × ℕ} {p : Port c}

private def spot (i y x : ℕ) : Prop :=
  40 * i ≤ x ∧ x ≤ 40 * i + 36 ∧ y ≤ 17 ∧
    (y = 0 ∨ (y ≤ 16 ∧ (x = 40 * i ∨ x = 40 * i + 36)) ∨
      (y = 16 ∧ (x < 40 * i + 4 ∨ 40 * i + 32 < x)) ∨
      (4 ≤ y ∧ 40 * i + 4 ≤ x ∧ x ≤ 40 * i + 32 ∧
        (x % 4 = 0 ∨ (y = 4 ∧ (x % 8 = 0 ∨ 4 ≤ x % 8)) ∨ (y = 16 ∧ x % 8 ≤ 4))))

private theorem spot_of_free (hy : v.1 ≤ 17) (h : IsFree (board q c) v) :
    ∃ i : Fin c.length, spot i.val v.1 v.2 := by
  obtain ⟨_, _, r, hr | hr⟩ := (free_iff _).mp h
  · have ha : 5 ≤ rise c.length (link c r).1 := high_wire r
    simp only [onWire, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hr
    rcases hr with ⟨_, h₁ | h₂⟩ | hbar
    · refine ⟨r.1, ?_⟩
      change v.2 = startCol c r at h₁
      simp only [spot, h₁, startCol, input, column, address]
      omega
    · refine ⟨(wire c r).1, ?_⟩
      change v.2 = endCol c r at h₂
      simp only [spot, h₂, endCol, input, column, address]
      omega
    · omega
  · refine ⟨r.1, ?_⟩
    unfold spot
    simp only [onRing, address, column, Bool.or_eq_true, Bool.and_eq_true] at hr
    simp only [decide_eq_true_iff] at hr
    rcases hr with (((⟨a, h₁ | h₂⟩ | h₃) | h₄) | h₅) | h₆
    · rw [of_decide_eq_true h₁]; omega
    · rw [of_decide_eq_true h₂]; omega
    · have lo := of_decide_eq_true h₃.1.2
      have hi := of_decide_eq_true h₃.2
      omega
    · rcases h₄ with ⟨hr, ⟨l, u⟩ | ⟨l, u⟩⟩ <;>
        have lo := of_decide_eq_true l <;> have hi := of_decide_eq_true u <;> omega
    · rcases h₅.2 with h₁ | h₂
      · rw [of_decide_eq_true h₁]; omega
      · rw [of_decide_eq_true h₂]; omega
    · have lo := of_decide_eq_true h₆.1.2
      have hi := of_decide_eq_true h₆.2
      omega

private def near (a b : ℕ × ℕ) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
    (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

private theorem near_of_adj {a b : ℕ × ℕ} (h : Adjacent a b) : near a b := by
  obtain ⟨_, _, e⟩ := h
  unfold near
  unfold Toward at e
  omega

private theorem in_box {a : ℕ × ℕ} (i : Fin c.length) (ha : a.1 ≤ 16)
    (hx : 40 * i.val ≤ a.2) (hu : a.2 ≤ 40 * i.val + 36) (hv : IsFree (board q c) v)
    (e : near a v) : spot i.val v.1 v.2 := by
  unfold near at e
  obtain ⟨r, hr⟩ := spot_of_free (by omega : v.1 ≤ 17) hv
  have ho := hr.1
  have hp := hr.2.1
  have h : i = r := by omega
  rwa [h]

/-- A free neighbor of an input is on its vertical leg, one step into its U, or to its left. -/
theorem input_neighbors (p : Port c) (h : IsFree (board q c) v)
    (e : Adjacent (16, input c p) v) :
    v = (17, input c p) ∨ v = (15, input c p) ∨ v = (16, input c p - 1) := by
  have hn := near_of_adj e
  have h₁ : 40 * p.1.val ≤ input c p := by unfold input column address; dsimp; omega
  have h₂ : input c p ≤ 40 * p.1.val + 36 := by unfold input column address; dsimp; omega
  have hv := in_box p.1 (by change 16 ≤ 16; decide) h₁ h₂ h hn
  simp only [near, spot, input, column, address, Prod.ext_iff] at hn hv ⊢
  omega

/-- A free neighbor of an output is on its vertical leg, one step into its U, or to its right. -/
theorem output_neighbors (p : Port c) (h : IsFree (board q c) v)
    (e : Adjacent (16, startCol c p) v) :
    v = (17, startCol c p) ∨ v = (15, startCol c p) ∨ v = (16, startCol c p + 1) := by
  have hn := near_of_adj e
  have h₁ : 40 * p.1.val ≤ startCol c p := by unfold startCol input column address; dsimp; omega
  have h₂ : startCol c p ≤ 40 * p.1.val + 36 := by
    unfold startCol input column address; dsimp; omega
  have hv := in_box p.1 (by change 16 ≤ 16; decide) h₁ h₂ h hn
  simp only [near, spot, startCol, input, column, address, Prod.ext_iff] at hn hv ⊢
  omega

set_option maxHeartbeats 1200000 in
-- Split at the bends of the three piecewise-linear gap shapes.
/-- Every interior gap tile has just its predecessor and successor as possible neighbors. -/
theorem gap_neighbors {b : Bool} (hj : 0 < j) (hl : j < gapLength p.2 b)
    (hv : IsFree (board q c) v) (e : Adjacent (gapPoint c p b j) v) :
    v = gapPoint c p b (j - 1) ∨ v = gapPoint c p b (j + 1) := by
  have hn := near_of_adj e
  obtain ⟨a, d, g⟩ := gap_box p b hl
  have ht := in_box p.1 a d g hv hn
  clear e a d g hv
  unfold spot at ht
  cases b
  · change j < 28 at hl
    simp only [near, gapPoint, input, column, address, Bool.false_eq_true, ↓reduceIte] at hn ⊢
    split_ifs at hn ⊢ <;> simp only [Prod.ext_iff] at hn ⊢ <;> omega
  · by_cases hk : p.2 = 0
    · simp [gapLength, hk] at hl
      simp only [near, gapPoint, input, column, address, hk, ne_eq, not_true_eq_false,
        false_or, ↓reduceIte, Fin.val_zero, Nat.mul_zero, Nat.add_zero] at hn ⊢
      split_ifs at hn ⊢ <;> simp only [Prod.ext_iff, or_false, Nat.add_sub_cancel] at hn ⊢ <;>
        omega
    · simp [gapLength, hk] at hl
      have he (m : ℕ) : gapPoint c p true m = (16, input c p - m) := by
        unfold gapPoint
        simp only [↓reduceIte]
        rw [ite_eq_left (Or.inl hk)]
      rw [he] at hn
      rw [he, he]
      simp only [near, input, column, address, Prod.ext_iff] at hn ⊢
      omega

/-- Every free cell in the switch rows lies on a gap, allowing either endpoint. -/
theorem on_gap (h : IsFree (board q c) v) (hy : v.1 ≤ 16) :
    ∃ (p : Port c) (b : Bool) (j : ℕ), j ≤ gapLength p.2 b ∧ v = gapPoint c p b j := by
  obtain ⟨y, x⟩ := v
  change y ≤ 16 at hy
  obtain ⟨i, hspot⟩ := spot_of_free (by dsimp; omega) h
  change spot i.val y x at hspot
  unfold spot at hspot
  obtain ⟨hx, hu, _, hs⟩ := hspot
  rcases hs with hz | ⟨_, hleft | hright⟩ | ⟨h16, hleft | hright⟩ | ⟨h4, hl, hr, hs⟩
  · refine ⟨(i, 0), true, 20 + (x - 40 * i.val), ?_, ?_⟩
    · simp [gapLength]; omega
    · simp [gapPoint, input, address, column]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨(i, 0), true, 20 - y, ?_, ?_⟩
    · simp [gapLength]; omega
    · simp [gapPoint, input, address, column]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨(i, 0), true, 56 + y, ?_, ?_⟩
    · simp [gapLength]; omega
    · simp only [gapPoint, input, address, column, Fin.val_zero, Nat.mul_zero, Nat.add_zero,
        ne_eq, not_true_eq_false, false_or, ↓reduceIte]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · refine ⟨(i, 0), true, 40 * i.val + 4 - x, ?_, ?_⟩
    · change 40 * i.val + 4 - x ≤ 76; omega
    · have hle : 40 * i.val + 4 - x ≤ 4 := by omega
      simp [gapPoint, input, column, address, hle]
      omega
  · refine ⟨(i, 0), true, 76 - (x - (40 * i.val + 32)), ?_, ?_⟩
    · change 76 - (x - (40 * i.val + 32)) ≤ 76; omega
    · simp only [gapPoint, input, address, column, Fin.val_zero, Nat.mul_zero, Nat.add_zero,
        ne_eq, not_true_eq_false, false_or, ↓reduceIte]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  let k : Fin 4 := ⟨(x - 40 * i.val - 4) / 8, by omega⟩
  have eq : input c (i, k) = 40 * i.val + 4 + 8 * ((x - 40 * i.val - 4) / 8) := rfl
  by_cases hv : x % 4 = 0
  · by_cases ha : x = input c (i, k)
    · refine ⟨(i, k), false, 16 - y, by change 16 - y ≤ 28; omega, ?_⟩
      simp only [gapPoint, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
    · refine ⟨(i, k), false, y + 12, by change y + 12 ≤ 28; omega, ?_⟩
      simp only [gapPoint, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  rcases hs.resolve_left hv with ⟨hy4, hg⟩ | ⟨hy16, hg⟩
  · refine ⟨(i, k), false, 12 + (x - input c (i, k)), ?_, ?_⟩
    · simp only [gapLength, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [gapPoint, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [Prod.mk.injEq] <;> omega
  · let l : Fin 4 := ⟨(x - 40 * i.val) / 8, by omega⟩
    have el : input c (i, l) = 40 * i.val + 4 + 8 * ((x - 40 * i.val) / 8) := rfl
    refine ⟨(i, l), true, input c (i, l) - x, ?_, ?_⟩
    · simp only [gapLength, ↓reduceIte]; split <;> omega
    · have hle : input c (i, l) - x ≤ 4 := by omega
      simp only [gapPoint, hle, or_true, ↓reduceIte, Prod.mk.injEq]
      omega

end MetaMathlibExt.Complexity.NPComplete.PipeMania.Layout
