/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.BusyBeaver
import all CSLibExt.Computability.BusyBeaverOnesFive.Semantics
import all CSLibExt.Computability.BusyBeaverOnesFive.Lanes
import all CSLibExt.Computability.BusyBeaverOnesFive.Tape
import all CSLibExt.Computability.BusyBeaverOnesFive.Gray
import all CSLibExt.Computability.BusyBeaverOnesFive.GrayRounds
import Mathlib.Tactic

/-!
# The machine that follows the Gray code never halts

After the last round for `k + 4` numbers the machine goes on with the first round for `k + 6`
numbers.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

namespace gray

/-- The rounds before the last two numbers have reached their first values. -/
structure Early (k d j : ℕ) (s : ℕ → ℕ) : Prop where
  prev : s (k + 2) + d = 2 ^ (k + 1)
  last : s (k + 3) = 0
  other : ∀ i ≤ k + 1, s i + pending i j = base i
  even : j % 2 = 0
  le : j ≤ k + 2
  phase : d = 2 ∧ 4 ≤ j ∨ d = 1 ∧ j = k + 2

namespace Early

variable {k d j : ℕ} {s : ℕ → ℕ}

theorem ups_eq (hd : d = 1 ∨ d = 2) {w : ℕ} (hw : w ≤ k) :
    ups (2 ^ (k + 1) - d) w + (if d = 2 ∧ w = 0 then 1 else 0) = 2 ^ (k - w) := by
  have p : 2 ^ (k + 1) = 2 ^ (k - w) * 2 ^ (w + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h₁ := Nat.one_le_two_pow (n := k - w)
  have h₂ := Nat.one_le_two_pow (n := w)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (k - w) = m + 1 := ⟨2 ^ (k - w) - 1, by omega⟩
  rw [ups, p, hm]
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [pow_zero, Nat.zero_add, pow_one]
    split_ifs <;> omega
  · have h₃ : 2 ≤ 2 ^ w := Nat.le_self_pow (by omega) 2
    rw [ite_eq_right (by omega), pow_succ, show (m + 1) * (2 ^ w * 2) - d + 2 ^ w =
      2 ^ w * 2 * (m + 1) + (2 ^ w - d) by rw [Nat.mul_comm (m + 1), Nat.mul_succ]; omega,
      Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]

theorem round (h : Early k d j s) (hk : k % 2 = 0) (hk0 : 2 ≤ k) :
    Round k s fun i => s i + if i = j then 1 else 0 := by
  have hprev := h.prev
  have hlast := h.last
  have heven := h.even
  have hle := h.le
  have hphase := h.phase
  have hd : d = 1 ∨ d = 2 := by omega
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have hB : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hs : s (k + 2) = 2 ^ (k + 1) - d := by omega
  have hup : ∀ w, ups 0 w = 0 := fun w => ups_eq_zero (Nat.two_pow_pos w)
  have next : ∀ i, pending (i + 2) j = pending i j + if i + 2 = j then 1 else 0 := by
    intro i
    simp only [pending]
    split_ifs <;> omega
  have small : ∀ i, i ≤ 3 → pending i j = 0 := by
    intro i hi
    simp only [pending]
    exact ite_eq_right (by omega)
  have h0 := h.other 0 (by omega)
  have h1 := h.other 1 (by omega)
  have h2 := h.other 2 (by omega)
  rw [small _ (by omega)] at h0 h1 h2
  have b0 : base 0 = 0 := rfl
  have b1 : base 1 = 1 := rfl
  have b2 : base 2 = 2 := rfl
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi1
    rcases Nat.lt_or_ge i (k + 2) with hi2 | hi2
    · have h₁ := h.other i (by omega)
      have h₂ : pending i j ≤ 1 := by
        simp only [pending]
        split_ifs <;> omega
      match i with
      | 0 => omega
      | 1 => omega
      | i + 2 =>
        have : base (i + 2) = 2 * 2 ^ i := by rw [base, pow_succ, Nat.mul_comm]
        have := Nat.one_le_two_pow (n := i)
        omega
    · obtain rfl : i = k + 2 := by omega
      omega
  · rw [ite_eq_right (show ¬ 0 = j by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · rw [ite_eq_right (show ¬ 1 = j by omega), Nat.div_eq_of_lt (by omega)]
    omega
  · have := ups_eq hd (show k ≤ k from le_rfl)
    rw [ite_eq_right (by omega), Nat.sub_self, pow_zero, Nat.add_zero] at this
    rw [ite_eq_right (show ¬ 2 = j by omega), hlast, hup, hs, this]
    omega
  · intro i hi
    have hn := next (i + 1)
    rw [show i + 1 + 2 = i + 3 from rfl] at hn
    have h3 := h.other (i + 1) (by omega)
    have hb : base (i + 1) = 2 ^ i := rfl
    have hu := ups_eq hd (show k - 1 - i ≤ k by omega)
    rw [show k - (k - 1 - i) = i + 1 by omega] at hu
    have p4 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [hlast, hup, hs]
    rcases Nat.eq_or_lt_of_le hi with hik | hik
    · obtain rfl : k = i + 1 := by omega
      have hp : pending (i + 3) j = 1 := by
        simp only [pending]
        exact ite_eq_left (by omega)
      rw [show i + 1 + 2 = i + 3 from rfl] at hs
      split_ifs at hu hn ⊢ <;> omega
    · have h4 := h.other (i + 3) (by omega)
      have hb3 : base (i + 3) = 4 * 2 ^ i := by rw [base, pow_add]; ring
      rw [ite_eq_right (by omega)] at hu
      omega
  · have h3 := h.other (k + 1) le_rfl
    have hb : base (k + 1) = 2 ^ k := rfl
    have hp : pending (k + 1) j = 0 := by
      simp only [pending]
      exact ite_eq_right (by omega)
    rw [ite_eq_right (show ¬ k + 3 = j by omega), hlast, hup]
    omega

/-- The machine reaches the first values of all numbers. -/
theorem run (hk : k % 2 = 0) (hk0 : 2 ≤ k) (N : ℕ) : ∀ {d j : ℕ} {s : ℕ → ℕ}, Early k d j s →
    d * (k + 4) + (k + 2 - j) ≤ N → ∃ t, State k 0 0 0 t ∧
      gray.Reach₁ (conf (dn (fun i => 2 * s i) (k + 3)))
        (conf (dn (fun i => 2 * t i) (k + 3))) := by
  induction N with
  | zero =>
    intro d j s h hN
    have := h.phase
    have : 0 < d * (k + 4) := Nat.mul_pos (by omega) (by omega)
    omega
  | succ N ih =>
    intro d j s h hN
    have h₁ := (h.round hk hk0).reach
    have hle := h.le
    have heven := h.even
    rcases h.phase with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
    · rcases Nat.lt_or_ge j (k + 2) with hj2 | hj2
      · have h' : Early k 2 (j + 2) fun i => s i + if i = j then 1 else 0 := by
          refine ⟨?_, ?_, fun i hi => ?_, by omega, by omega, .inl ⟨rfl, by omega⟩⟩
          · rw [ite_eq_right (show ¬ k + 2 = j by omega)]
            exact h.prev
          · rw [ite_eq_right (show ¬ k + 3 = j by omega)]
            exact h.last
          · rw [← h.other i hi]
            simp only [pending]
            split_ifs <;> omega
        obtain ⟨t, ht, h₂⟩ := ih h' (by omega)
        exact ⟨t, ht, h₁.trans h₂.reach⟩
      · obtain rfl : j = k + 2 := by omega
        have h' : Early k 1 (k + 2) fun i => s i + if i = k + 2 then 1 else 0 := by
          refine ⟨?_, ?_, fun i hi => ?_, heven, le_rfl, .inr ⟨rfl, rfl⟩⟩
          · rw [ite_eq_left rfl]
            exact h.prev
          · rw [ite_eq_right (show ¬ k + 3 = k + 2 by omega)]
            exact h.last
          · rw [← h.other i hi, ite_eq_right (show ¬ i = k + 2 by omega)]
            rfl
        obtain ⟨t, ht, h₂⟩ := ih h' (by omega)
        exact ⟨t, ht, h₁.trans h₂.reach⟩
    · refine ⟨_, ⟨?_, ?_, fun i hi => ?_, ?_, fun _ => .inl rfl, by omega, by omega⟩, h₁⟩
      · rw [ite_eq_left rfl]
        exact h.prev
      · rw [ite_eq_right (show ¬ k + 3 = k + 2 by omega)]
        exact h.last
      · have h₂ := h.other i hi
        have h₃ : pending i (k + 2) = 0 := by
          simp only [pending]
          exact ite_eq_right (by omega)
        have h₄ : pending i 0 = if i % 2 = 0 then 1 else 0 := by
          simp only [pending]
          split_ifs <;> omega
        rw [ite_eq_right (show ¬ i = k + 2 by omega), h₄, chains, chains]
        omega
      · rfl

end Early

/-- The Gray code of a number that is a little below a power of two. -/
theorem ups_below {n w c : ℕ} (hw : w < n) (hc : c ≤ 2 ^ w) (hc0 : 0 < c) :
    ups (2 ^ n - c) w = 2 ^ (n - 1 - w) := by
  have p : 2 ^ n = 2 ^ (n - 1 - w) * 2 ^ (w + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h₁ := Nat.one_le_two_pow (n := n - 1 - w)
  obtain ⟨m, hm⟩ : ∃ m, 2 ^ (n - 1 - w) = m + 1 := ⟨2 ^ (n - 1 - w) - 1, by omega⟩
  rw [ups, p, hm, pow_succ, show (m + 1) * (2 ^ w * 2) - c + 2 ^ w =
    2 ^ w * 2 * (m + 1) + (2 ^ w - c) by rw [Nat.mul_comm (m + 1), Nat.mul_succ]; omega,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]

theorem ups_one {w : ℕ} (hw : 0 < w) : ups 1 w = 0 :=
  ups_eq_zero (Nat.one_lt_two_pow (by omega))

theorem isCode_shift₃ {S : ℕ → ℕ} {k : ℕ} (h0 : S 0 % 2 = 1)
    (heven : ∀ i, i + 3 ≤ k + 1 → 1 ≤ i → S i % 2 = 0) :
    IsCode (shift₃ S) (k + 1) (2 ^ k - 1) := by
  have hk := Nat.one_le_two_pow (n := k)
  intro i hi
  match i with
  | 0 => rw [ups_eq_zero (by rw [Nat.sub_zero, pow_succ]; omega)]; rfl
  | 1 => rw [Nat.add_sub_cancel, ups_eq_zero (by omega)]; rfl
  | 2 => rw [ups_top (by omega), show k - 1 - (k + 1 - 2) = 0 by omega]; rfl
  | 3 =>
    rw [ups_top (by omega), show k - 1 - (k + 1 - 3) = 1 by omega, shift₃]
    omega
  | i + 4 =>
    have := heven (i + 1) hi (by omega)
    rw [ups_top (by omega), show k - 1 - (k + 1 - (i + 4)) = i + 1 + 1 by omega, shift₃, pow_succ]
    omega

theorem isPos_shift₃ {S : ℕ → ℕ} {k : ℕ} (hpos : ∀ i, i + 3 ≤ k + 1 → 1 ≤ i → 0 < S i) :
    IsPos (shift₃ S) (k + 1) (2 ^ k - 1) := by
  have hk := Nat.one_le_two_pow (n := k)
  intro i hi hi1
  match i with
  | 0 => omega
  | 1 => exact .inr (by rw [Nat.add_sub_cancel]; omega)
  | 2 => exact .inl (Nat.succ_pos _)
  | 3 => exact .inl (Nat.succ_pos _)
  | i + 4 => exact .inl (hpos (i + 1) hi (by omega))

namespace Final

variable {k : ℕ} {s : ℕ → ℕ}

/-- The numbers when the Gray code has been counted up to its end. -/
structure Full (k : ℕ) (Y : ℕ → ℕ) : Prop where
  zero : Y 0 = 1
  one : Y 1 = 2
  two : Y 2 = 8
  more : ∀ i ≤ k, Y (i + 3) + (if i % 2 = 0 then 2 else 0) + (if i = k then 2 else 0) = 2 ^ (i + 4)

theorem full (h : Final k s) (hk : k % 2 = 0) : ∃ Y, Full k Y ∧
    gray.Reach₁ (conf (dn (fun i => 2 * s i) (k + 3))) (conf (0 :: dn Y (k + 3))) := by
  have hprev := h.prev
  have hlast := h.last
  have hB := Nat.one_le_two_pow (n := k)
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have p4 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  set S : ℕ → ℕ := fun i => 2 * s i with hSdef
  have hS : S (k + 3) = 2 ^ (k + 3) - 4 := by simp only [hSdef]; omega
  have hpos : ∀ i ≤ k + 2, 1 ≤ i → 0 < S i := by
    intro i hi hi1
    simp only [hSdef]
    rcases Nat.lt_or_ge i (k + 2) with hi2 | hi2
    · have h₁ := h.other i (by omega)
      have h₂ : 2 ≤ 2 ^ i := Nat.le_self_pow (by omega) 2
      omega
    · obtain rfl : i = k + 2 := by omega
      omega
  have h₁ := first_phase S (k + 1) (fun i _ => by simp [hSdef]) hpos
    (by rw [show k + 1 + 2 = k + 3 from rfl]; omega)
  rw [show k + 1 + 2 = k + 3 from rfl, show k + 1 + 3 = k + 4 from rfl,
    show 2 ^ (k + 3) - 1 - S (k + 3) = 3 by omega] at h₁
  have hc₁ : IsCode (shift₂ S) (k + 4) (2 ^ (k + 3) - 1) :=
    isCode_shift₂ (k := k + 3) fun i _ => by simp [hSdef]
  have hp₁ : IsPos (shift₂ S) (k + 4) (2 ^ (k + 3) - 1) :=
    isPos_shift₂ (k := k + 3) fun i hi hi1 => hpos i (by omega) hi1
  replace hc₁ := (hc₁.down (a := 3) (by omega)).tail
  replace hp₁ := (hp₁.down (a := 3) (by omega)).tail
  rw [show 3 / 2 = 1 from rfl] at hc₁ hp₁
  set Y₁ := go (shift₂ S) (k + 4) 3 (2 ^ (k + 3) - 1) with hY₁
  have hY₁i : ∀ i, 2 ≤ i → i ≤ k + 4 →
      Y₁ i = shift₂ S i + ups (2 ^ (k + 3) - 4) (k + 4 - i) := by
    intro i hi hik
    have := ups_sub (x := 2 ^ (k + 3) - 4) (show k + 4 - i < k + 3 by omega) (by omega)
    rw [show 2 ^ (k + 3) - 1 - (2 ^ (k + 3) - 4) = 3 by omega] at this
    rw [hY₁, go, this, Nat.add_sub_cancel_left]
  have hY₁0 : Y₁ 0 = 0 := by
    rw [hY₁, go, ups_eq_zero (G := 2 ^ (k + 3) - 1) (by rw [Nat.sub_zero]; omega), Nat.zero_sub]
    rfl
  have hY₁1 : Y₁ 1 = 0 := by
    rw [hY₁, go, ups_eq_zero (G := 2 ^ (k + 3) - 1)
      (by rw [show k + 4 - 1 = k + 3 by omega]; omega), Nat.zero_sub]
    rfl
  have hn₁ : Y₁ (k + 4) = 2 ^ (k + 4) - 2 := by
    rw [hY₁i _ (by omega) le_rfl, Nat.sub_self, ups_zero,
      show shift₂ S (k + 4) = 2 * s (k + 2) from rfl]
    omega
  have h₂ := ticks_up Y₁ (k + 3) (Y₁ (k + 4)) 1 (by omega) hc₁ hp₁ (Y₁ (k + 4)) le_rfl
    (by rw [show k + 3 + 1 = k + 4 from rfl]; omega)
  rw [Nat.sub_self, show 1 + Y₁ (k + 4) = 2 ^ (k + 4) - 1 by omega] at h₂
  refine ⟨_, ⟨?_, ?_, ?_, fun i hi => ?_⟩, h₁.trans h₂⟩
  · rw [go, hY₁0, ups_top (by omega), Nat.sub_zero, ups_one (by omega),
      show k + 4 - 1 - (k + 3) = 0 by omega]
    rfl
  · rw [go, hY₁1, ups_top (by omega), ups_one (by omega),
      show k + 4 - 1 - (k + 3 - 1) = 1 by omega]
    rfl
  · have h0 := h.other 0 (by omega)
    have : base 0 = 0 := rfl
    rw [ite_eq_left (by omega), pow_zero] at h0
    have h4 : 4 ≤ 2 ^ (k + 4 - 2) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [go, hY₁i 2 le_rfl (by omega), ups_below (by omega) h4 (by omega), ups_top (by omega),
      ups_one (by omega), show k + 3 - 1 - (k + 4 - 2) = 0 by omega,
      show k + 4 - 1 - (k + 3 - 2) = 2 by omega, show shift₂ S 2 = 2 * s 0 + 1 from rfl]
    omega
  · have h3 := h.other (i + 1) (by omega)
    have hb : base (i + 1) = 2 ^ i := rfl
    have q1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    have q3 : 2 ^ (i + 3) = 8 * 2 ^ i := by ring
    have q4 : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
    rw [go, hY₁i (i + 3) (by omega) (by omega), ups_top (by omega),
      show k + 4 - 1 - (k + 3 - (i + 3)) = i + 3 by omega,
      show shift₂ S (i + 3) = 2 * s (i + 1) from rfl]
    rcases Nat.eq_or_lt_of_le hi with rfl | hik
    · rw [show i + 4 - (i + 3) = 1 by omega, Nat.sub_self, show ups 1 0 = 1 from rfl]
      have : ups (2 ^ (i + 3) - 4) 1 = 2 ^ (i + 1) - 1 := by
        rw [ups, show 2 ^ (1 + 1) = 4 from rfl, pow_one]
        omega
      rw [this, ite_eq_left hk, ite_eq_left rfl]
      rw [ite_eq_right (by omega)] at h3
      omega
    · have h4 : 4 ≤ 2 ^ (k + 4 - (i + 3)) := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      rw [ups_below (by omega) h4 (by omega), ups_one (by omega),
        show k + 3 - 1 - (k + 4 - (i + 3)) = i + 1 by omega, ite_eq_right (show ¬ i = k by omega)]
      split_ifs at h3 ⊢ <;> omega

/-- The number before the last one is a power of two. -/
theorem Full.prev {Y : ℕ → ℕ} (h : Full k Y) (hk : k % 2 = 0) : Y (k + 2) = 2 ^ (k + 3) := by
  match k with
  | 0 => exact h.two
  | k + 1 =>
    have := h.more k (by omega)
    rwa [ite_eq_right (by omega), ite_eq_right (by omega)] at this

theorem Full.top {Y : ℕ → ℕ} (h : Full k Y) (hk : k % 2 = 0) : Y (k + 3) + 4 = 2 ^ (k + 4) := by
  have := h.more k le_rfl
  rwa [ite_eq_left hk, ite_eq_left rfl] at this

/-- The first numbers of the next epoch. -/
theorem restart {Y : ℕ → ℕ} (h : Full k Y) (hk : k % 2 = 0) : ∃ t, Early (k + 2) 2 4 t ∧
    gray.Reach₁ (conf (0 :: dn Y (k + 3))) (conf (dn (fun i => 2 * t i) (k + 5))) := by
  have hprev := h.prev hk
  have htop := h.top hk
  have hB := Nat.one_le_two_pow (n := k)
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have p4 : 2 ^ (k + 4) = 16 * 2 ^ k := by ring
  have p5 : 2 ^ (k + 5) = 32 * 2 ^ k := by ring
  have p6 : 2 ^ (k + 6) = 64 * 2 ^ k := by ring
  have heven : ∀ i ≤ k + 3, 1 ≤ i → Y i % 2 = 0 := by
    intro i hi hi1
    match i with
    | 0 => omega
    | 1 => rw [h.one]
    | 2 => rw [h.two]
    | i + 3 =>
      have h₁ := h.more i (by omega)
      have : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
      split_ifs at h₁ <;> omega
  have hpos : ∀ i ≤ k + 3, 1 ≤ i → 0 < Y i := by
    intro i hi hi1
    match i with
    | 0 => omega
    | 1 => rw [h.one]; omega
    | 2 => rw [h.two]; omega
    | i + 3 =>
      have h₁ := h.more i (by omega)
      have : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
      have := Nat.one_le_two_pow (n := i)
      split_ifs at h₁ <;> omega
  obtain ⟨hs, ha⟩ := after_odd Y (k + 2) (by rw [h.zero]) (fun i hi => heven i (by omega))
    (fun i hi => hpos i (by omega)) (Y (k + 3)) (heven _ le_rfl (by omega))
    (hpos _ le_rfl (by omega))
  have h₁ := drop hs
  rw [ha, inc, Nat.sub_add_cancel (hpos _ le_rfl (by omega))] at h₁
  have h₂ := phase_up (shift₃ Y) (k + 4) (Y (k + 3)) (2 ^ (k + 4) - 1) (by omega)
    (isCode_shift₃ (by rw [h.zero]) fun i hi => heven i (by omega))
    (isPos_shift₃ fun i hi => hpos i (by omega))
    (by rw [show k + 4 + 2 = k + 6 from rfl]; omega)
  rw [show k + 4 + 1 = k + 5 from rfl,
    show 2 ^ (k + 4) - 1 + Y (k + 3) + 1 = 2 ^ (k + 5) - 4 by omega] at h₂
  have hc : IsCode (shift₃ Y) (k + 5) (2 ^ (k + 4) - 1) :=
    isCode_shift₃ (k := k + 4) (by rw [h.zero]) fun i hi => heven i (by omega)
  have hp : IsPos (shift₃ Y) (k + 5) (2 ^ (k + 4) - 1) :=
    isPos_shift₃ (k := k + 4) fun i hi => hpos i (by omega)
  replace hc := (hc.up (b := 2 ^ (k + 5) - 4) (by omega)).tail
  replace hp := (hp.up (b := 2 ^ (k + 5) - 4)).tail
  rw [show (2 ^ (k + 5) - 4) / 2 = 2 ^ (k + 4) - 2 by omega] at hc hp
  set Z := go (shift₃ Y) (k + 5) (2 ^ (k + 4) - 1) (2 ^ (k + 5) - 4) with hZ
  have hZ0 : Z 0 = 0 := by
    rw [hZ, go, ups_eq_zero (G := 2 ^ (k + 5) - 4) (by rw [Nat.sub_zero]; omega), Nat.zero_sub]
    rfl
  have hZ1 : Z 1 = 1 := by
    have h4 : 4 ≤ 2 ^ (k + 5 - 1) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hZ, go, ups_below (by omega) h4 (by omega), ups_eq_zero (G := 2 ^ (k + 4) - 1)
      (by rw [show k + 5 - 1 = k + 4 by omega]; omega), show k + 5 - 1 - (k + 5 - 1) = 0 by omega]
    rfl
  have hZi : ∀ i, 2 ≤ i → i ≤ k + 3 → Z i = shift₃ Y i + 2 ^ (i - 2) := by
    intro i hi hik
    have h4 : 4 ≤ 2 ^ (k + 5 - i) := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    rw [hZ, go, ups_below (by omega) h4 (by omega), ups_top (by omega),
      show k + 5 - 1 - (k + 5 - (i + 2)) = i + 1 by omega,
      show k + 4 - 1 - (k + 5 - (i + 2)) = i by omega, Nat.add_sub_cancel, pow_succ]
    omega
  have hZ4 : Z (k + 4) + 1 = Y (k + 1) + 4 * 2 ^ k := by
    rw [hZ, go, show k + 5 - (k + 4) = 1 by omega, ups_top (by omega),
      show k + 4 - 1 - 1 = k + 2 by omega, show shift₃ Y (k + 4) = Y (k + 1) from rfl, ups,
      show 2 ^ (1 + 1) = 4 from rfl, pow_one, show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
    omega
  have hZ5 : Z (k + 5) = 2 ^ (k + 4) - 2 := by
    rw [hZ, go, Nat.sub_self, ups_zero, ups_zero, show shift₃ Y (k + 5) = Y (k + 2) from rfl]
    omega
  have h₃ := ticks_down Z (k + 4) (Z (k + 5)) (2 ^ (k + 4) - 2) (by omega) hc hp
    (by rw [show k + 4 + 1 = k + 5 from rfl]; omega) (2 ^ (k + 4) - 2) (by omega) le_rfl
  rw [hZ5, Nat.sub_self] at h₃
  set W := go Z (k + 4) 0 (2 ^ (k + 4) - 2) with hW
  have hz : ∀ w, ups 0 w = 0 := fun w => ups_eq_zero (Nat.two_pow_pos w)
  have hW0 : W 0 = 0 := by
    rw [hW, go, hZ0, ups_eq_zero (G := 2 ^ (k + 4) - 2) (by rw [Nat.sub_zero]; omega),
      Nat.zero_sub]
  have hWi : ∀ i, i + 1 ≤ k + 3 → W (i + 1) = Z (i + 1) + 2 ^ i := by
    intro i hi
    have h2 : 2 ≤ 2 ^ (k + 4 - (i + 1)) := Nat.le_self_pow (by omega) 2
    rw [hW, go, hz, ups_below (by omega) h2 (by omega), Nat.sub_zero,
      show k + 4 - 1 - (k + 4 - (i + 1)) = i by omega]
  have hW4 : W (k + 4) = Z (k + 4) + (2 ^ (k + 3) - 1) := by
    rw [hW, go, hz, Nat.sub_self, ups_zero]
    omega
  have hW1 : W 1 = 2 := by rw [hWi 0 (by omega), hZ1]; rfl
  have hW2 : W 2 = 4 := by rw [hWi 1 (by omega), hZi 2 le_rfl (by omega)]; rfl
  have hW3 : W 3 = 8 := by
    rw [hWi 2 (by omega), hZi 3 (by omega) (by omega), show shift₃ Y 3 = Y 0 + 1 from rfl, h.zero]
    rfl
  have hWm : ∀ i ≤ k, W (i + 4) + (if i = k then 2 else 0) = Y (i + 1) + 12 * 2 ^ i := by
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hik
    · rw [ite_eq_left rfl]
      omega
    · rw [ite_eq_right (by omega), hWi (i + 3) (by omega), hZi (i + 4) (by omega) (by omega),
        show shift₃ Y (i + 4) = Y (i + 1) from rfl, show i + 4 - 2 = i + 2 by omega, pow_add,
        pow_add]
      omega
  have hWv : ∀ i ≤ k, W (i + 4) + (if i % 2 = 0 then 2 else 0) + (if i = k then 2 else 0) =
      2 ^ (i + 4) := by
    intro i hi
    have h₁ := hWm i hi
    match i with
    | 0 =>
      rw [h.one, show 12 * 2 ^ 0 = 12 from rfl] at h₁
      rw [ite_eq_left (show 0 % 2 = 0 from rfl), show 2 ^ (0 + 4) = 16 from rfl]
      omega
    | 1 =>
      rw [h.two, show 12 * 2 ^ 1 = 24 from rfl] at h₁
      rw [ite_eq_right (show ¬ 1 % 2 = 0 by omega), show 2 ^ (1 + 4) = 32 from rfl]
      omega
    | i + 2 =>
      have h₂ := h.more i (by omega)
      have q1 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
      have q2 : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
      have q3 : 2 ^ (i + 2 + 4) = 64 * 2 ^ i := by ring
      rw [ite_eq_right (show ¬ i = k by omega)] at h₂
      rw [show i + 2 + 1 = i + 3 from rfl] at h₁
      rw [Nat.add_mod_right]
      omega
  have hWe : ∀ i ≤ k + 4, W i % 2 = 0 := by
    intro i hi
    match i with
    | 0 => rw [hW0]
    | 1 => rw [hW1]
    | 2 => rw [hW2]
    | 3 => rw [hW3]
    | i + 4 =>
      have h₁ := hWv i (by omega)
      have q2 : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
      split_ifs at h₁ <;> omega
  refine ⟨fun i => if i = k + 5 then 0 else W i / 2, ⟨?_, ?_, fun i hi => ?_, rfl, by omega,
    .inl ⟨rfl, le_rfl⟩⟩, h₁.trans (h₂.reach.trans ?_)⟩
  · have h₄ := hWv k le_rfl
    rw [ite_eq_left hk, ite_eq_left rfl] at h₄
    rw [show k + 2 + 2 = k + 4 from rfl, show k + 2 + 1 = k + 3 from rfl,
      ite_eq_right (show ¬ k + 4 = k + 5 by omega)]
    omega
  · exact ite_eq_left rfl
  · rw [ite_eq_right (show ¬ i = k + 5 by omega)]
    match i with
    | 0 => rw [hW0]; rfl
    | 1 => rw [hW1]; rfl
    | 2 => rw [hW2]; rfl
    | 3 => rw [hW3]; rfl
    | i + 4 =>
      have h₄ := hWv i (by omega)
      have q1 : base (i + 4) = 8 * 2 ^ i := by rw [base, pow_add]; ring
      have q2 : 2 ^ (i + 4) = 16 * 2 ^ i := by ring
      rw [ite_eq_right (show ¬ i = k by omega)] at h₄
      simp only [pending]
      split_ifs at h₄ ⊢ <;> omega
  · have e : dn (fun i => 2 * if i = k + 5 then 0 else W i / 2) (k + 5) = 0 :: dn W (k + 4) := by
      rw [dn]
      congr 1
      · rw [ite_eq_left (show k + 4 + 1 = k + 5 from rfl)]
      · refine dn_congr fun i hi => ?_
        have := hWe i hi
        rw [ite_eq_right (show ¬ i = k + 5 by omega)]
        omega
    rw [e]
    rw [dn, hZ5]
    exact h₃

end Final

/-- From the first round for `k + 4` numbers to the first round for `k + 6` numbers. -/
theorem epoch {k : ℕ} (hk : k % 2 = 0) {s : ℕ → ℕ} (h : State k 0 0 0 s) :
    ∃ t, State (k + 2) 0 0 0 t ∧ gray.Reach₁ (conf (dn (fun i => 2 * s i) (k + 3)))
      (conf (dn (fun i => 2 * t i) (k + 5))) := by
  obtain ⟨t₁, h₁, r₁⟩ := State.run hk _ h (Nat.two_pow_pos _) le_rfl
  obtain ⟨Y, h₂, r₂⟩ := h₁.full hk
  obtain ⟨t₂, h₃, r₃⟩ := Final.restart h₂ hk
  obtain ⟨t₃, h₄, r₄⟩ := Early.run (by omega) (by omega) _ h₃ le_rfl
  exact ⟨t₃, h₄, r₁.trans (r₂.reach.trans (r₃.reach.trans r₄.reach))⟩

theorem not_halts {M : Machine 5} (hM : gray.Fits M) : ¬ HaltsIn M 0 := by
  refine hM.not_halts (fun c => ∃ k s, k % 2 = 0 ∧ State k 0 0 0 s ∧
    c = conf (dn (fun i => 2 * s i) (k + 3)))
    ⟨conf [0, 4, 2, 0],
      Reach.trans (.of 204 (by decide +kernel)) (Reach.blank (line [0, 4, 2, 0]) [] 1), 0,
      fun i => if i < 3 then i else 0, rfl,
      ⟨rfl, rfl, fun i hi => ?_, rfl, fun _ => .inl rfl, by omega, by omega⟩, rfl⟩ ?_
  · rw [chains, chains]
    match i with
    | 0 => rfl
    | 1 => rfl
  · rintro _ ⟨k, s, hk, h, rfl⟩
    obtain ⟨t, ht, hr⟩ := epoch hk h
    exact ⟨_, hr, k + 2, t, by omega, ht, rfl⟩

end gray

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
