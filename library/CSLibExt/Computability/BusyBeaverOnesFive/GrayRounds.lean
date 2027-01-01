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
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
# The rounds of the machine that follows the Gray code

In each round the half of one number grows by one. The number with index `j` is followed by the
number with index `j + 2`, and the last two numbers say where the next chain begins: the chain
begins the further to the left, the more often two divides the number.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

namespace gray

/-- How often two divides a number. -/
noncomputable def twos (n : ℕ) : ℕ := multiplicity 2 n

theorem two_pow_dvd (t d : ℕ) : 2 ^ d ∣ t + 1 ↔ d ≤ twos (t + 1) :=
  multiplicity_dvd_iff_le (p := 2) t.succ_ne_zero

theorem ups_succ (t d : ℕ) : ups (t + 1) d = ups t d + if twos (t + 1) = d then 1 else 0 := by
  rw [ups, ups, show t + 1 + 2 ^ d = t + 2 ^ d + 1 by ring, Nat.succ_div]
  congr 2
  rw [show t + 2 ^ d + 1 = t + 1 + 2 ^ d by ring]
  apply propext
  have h₁ := two_pow_dvd t d
  have h₂ := two_pow_dvd t (d + 1)
  have h₃ : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
  constructor
  · intro h
    have h₄ : 2 ^ d ∣ t + 1 :=
      (Nat.dvd_add_left (dvd_refl _)).mp ((Dvd.intro _ h₃.symm).trans h)
    have h₅ : ¬ 2 ^ (d + 1) ∣ t + 1 := fun h₆ => by
      have := Nat.le_of_dvd (Nat.two_pow_pos d) ((Nat.dvd_add_right h₆).mp h)
      rw [h₃] at this
      have := Nat.two_pow_pos d
      omega
    have := h₁.mp h₄
    have := mt h₂.mpr h₅
    omega
  · intro h
    obtain ⟨m, hm⟩ := h₁.mpr h.ge
    have hm2 : m % 2 = 1 := by
      by_contra hm2
      have : d + 1 ≤ twos (t + 1) := h₂.mp ⟨m / 2, by
        rw [hm, h₃, Nat.mul_assoc]
        congr 1
        omega⟩
      omega
    refine ⟨(m + 1) / 2, ?_⟩
    rw [hm, h₃, Nat.mul_assoc, show 2 * ((m + 1) / 2) = m + 1 by omega]
    ring

theorem div_succ (t d : ℕ) :
    (t + 1) / 2 ^ d = t / 2 ^ d + if d ≤ twos (t + 1) then 1 else 0 := by
  rw [Nat.succ_div]
  congr 2
  exact propext (two_pow_dvd t d)

/-- How many of the numbers up to `t` begin a chain that meets a given index. -/
noncomputable def chains (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => chains d t + if d ≤ twos (t + 1) ∧ twos (t + 1) % 2 = d % 2 then 1 else 0

theorem chains_two (d t : ℕ) : chains d t = ups t d + chains (d + 2) t := by
  induction t with
  | zero => rw [chains, chains, ups_eq_zero (Nat.two_pow_pos d)]
  | succ t ih =>
    rw [chains, chains, ih, ups_succ]
    split_ifs <;> omega

theorem chains_add (d t : ℕ) : chains d t + chains (d + 1) t = t / 2 ^ d := by
  induction t with
  | zero => simp [chains]
  | succ t ih =>
    rw [chains, chains, div_succ, ← ih]
    split_ifs <;> omega

theorem chains_eq_zero {d t : ℕ} (h : t < 2 ^ d) : chains d t = 0 := by
  have := chains_add d t
  rw [Nat.div_eq_of_lt h] at this
  omega

theorem chains_mono (d : ℕ) {a b : ℕ} (h : a ≤ b) : chains d a ≤ chains d b := by
  induction b with
  | zero => rw [Nat.le_zero.mp h]
  | succ b ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans (Nat.le_add_right _ _)
    · exact le_rfl

theorem chains_lt {a b : ℕ} (h : a < b) (hb : twos b % 2 = 1) : chains 1 a < chains 1 b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have := chains_mono 1 (Nat.lt_succ_iff.mp h)
  rw [chains, ite_eq_left (by omega)]
  omega

/-- The chain that begins with the index `j` has not met the index `i` yet. -/
def pending (i j : ℕ) : ℕ := if j ≤ i ∧ j % 2 = i % 2 then 1 else 0

/-- The halves of the numbers at the beginning. -/
def base : ℕ → ℕ
  | 0 => 0
  | i + 1 => 2 ^ i

/-- The state of the rounds with `k + 4` numbers: `r` and `q` are what has been added to the last
two numbers, and the next number to grow has the index `j`. -/
structure State (k r q j : ℕ) (s : ℕ → ℕ) : Prop where
  prev : s (k + 2) = 2 ^ (k + 1) + r
  last : s (k + 3) = q
  other : ∀ i ≤ k + 1, s i + pending i j =
    base i + (if i % 2 = 0 then 1 else 0) + chains (k + 2 - i) r + chains (k + 3 - i) q
  rel : chains 1 r = chains 1 q + j % 2
  odd : j % 2 = 0 → q = 0 ∨ twos q % 2 = 1
  le : j ≤ k + 3
  one : j = 1 → 2 ^ (k + 1) ≤ r

/-- The halves of the numbers at the end. -/
structure Final (k : ℕ) (s : ℕ → ℕ) : Prop where
  prev : s (k + 2) = 3 * 2 ^ (k + 1)
  last : s (k + 3) + 2 = 2 ^ (k + 2)
  other : ∀ i ≤ k + 1, s i + 1 = base i + (if i % 2 = 0 then 1 else 0) + 2 ^ i

namespace State

variable {k r q j : ℕ} {s : ℕ → ℕ}

theorem q_le (h : State k r q j s) : q ≤ r := by
  have := h.rel
  by_contra hlt
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj
  · rcases h.odd hj with h0 | h1
    · omega
    · have := chains_lt (Nat.lt_of_not_le hlt) h1
      omega
  · have := chains_mono 1 (Nat.le_of_not_le hlt)
    omega

theorem round (h : State k r q j s) (hk : k % 2 = 0) (hr : r < 2 ^ (k + 2)) :
    Round k s fun i => s i + if i = j then 1 else 0 := by
  have hq := h.q_le
  have hprev := h.prev
  have hlast := h.last
  have hrel := h.rel
  have hle := h.le
  have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have p3 : 2 ^ (k + 3) = 8 * 2 ^ k := by ring
  have hB := Nat.one_le_two_pow (n := k)
  have hrs : chains 0 r + chains 1 r = r := by simpa using chains_add 0 r
  have hqs : chains 0 q + chains 1 q = q := by simpa using chains_add 0 q
  have next : ∀ i, pending (i + 2) j = pending i j + if i + 2 = j then 1 else 0 := by
    intro i
    simp only [pending]
    split_ifs <;> omega
  have h0 := h.other 0 (by omega)
  have h1 := h.other 1 (by omega)
  rw [Nat.sub_zero, Nat.sub_zero, chains_eq_zero hr,
    chains_eq_zero (show q < 2 ^ (k + 3) by omega)] at h0
  rw [show k + 2 - 1 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega, chains_two (k + 1) r,
    chains_eq_zero (show r < 2 ^ (k + 1 + 2) by rw [show k + 1 + 2 = k + 3 from rfl]; omega),
    chains_eq_zero (show q < 2 ^ (k + 2) by omega)] at h1
  have hzero : pending 0 j = if 0 = j then 1 else 0 := by
    simp only [pending]
    split_ifs <;> omega
  have hone : pending 1 j = if 1 = j then 1 else 0 := by
    simp only [pending]
    split_ifs <;> omega
  have hquot : ups r (k + 1) = (2 ^ (k + 1) + r) / 2 ^ (k + 2) := by rw [ups, Nat.add_comm]
  -- the number before the last one
  have key : s k + pending k j = base k + 1 + chains 2 r + chains 3 q := by
    have := h.other k (by omega)
    rwa [ite_eq_left hk, show k + 2 - k = 2 by omega, show k + 3 - k = 3 by omega] at this
  have hc₁ : chains 0 r = ups r 0 + chains 2 r := chains_two 0 r
  have hc₂ : chains 1 q = ups q 1 + chains 3 q := chains_two 1 q
  have hc₃ : chains 0 q = ups q 0 + chains 2 q := chains_two 0 q
  have parity : ∀ i, (if (i + 2) % 2 = 0 then 1 else 0) = if i % 2 = 0 then 1 else 0 := by
    intro i
    rw [Nat.add_mod_right]
  have hpk := next k
  have hpk1 := next (k + 1)
  have hsum : pending (k + 2) j = if j % 2 = 0 then 1 else 0 := by
    simp only [pending]
    split_ifs <;> omega
  have hsum1 : pending (k + 3) j = if j % 2 = 1 then 1 else 0 := by
    simp only [pending]
    split_ifs <;> omega
  have hodd2 : k % 2 = 0 := hk
  refine ⟨?_, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi hi1
    rcases Nat.lt_or_ge i (k + 2) with hi2 | hi2
    · have h₁ := h.other i (by omega)
      have h₂ : pending i j ≤ 1 := by
        simp only [pending]
        split_ifs <;> omega
      match i with
      | 0 => omega
      | 1 =>
        have : pending 1 j ≤ ups r (k + 1) := by
          rw [hone]
          split_ifs with hj
          · exact Nat.div_pos (by have := h.one hj.symm; omega) (Nat.two_pow_pos _)
          · exact Nat.zero_le _
        have : base 1 = 1 := rfl
        omega
      | i + 2 =>
        have : base (i + 2) = 2 * 2 ^ i := by rw [base, pow_succ, Nat.mul_comm]
        have := Nat.one_le_two_pow (n := i)
        omega
    · obtain rfl : i = k + 2 := by omega
      omega
  · have : base 0 = 0 := rfl
    rw [hprev, show 3 * 2 ^ (k + 1) + (2 ^ (k + 1) + r) = 2 ^ (k + 3) + r by omega,
      Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega), ← hzero, h0]
    rfl
  · have : base 1 = 1 := rfl
    rw [hprev, ← hone, h1, ← hquot]
    simp only [this]
    rfl
  · have h0' := h.other 0 (by omega)
    have : base 0 = 0 := rfl
    have hn0 := next 0
    rw [Nat.zero_add] at hn0
    rw [hprev, hlast, ups_add (by omega), show k + 1 - 1 - k = 0 by omega]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [Nat.zero_add] at hprev hpk hsum
      have p5 : 2 ^ (0 + 1) = 2 := rfl
      have p6 : 2 ^ 0 = 1 := rfl
      rw [Nat.zero_add 1]
      split_ifs at hsum hpk ⊢ <;> omega
    · have h2 := h.other 2 (by omega)
      have hb2 : base 2 = 2 := rfl
      have e₁ := chains_two k r
      have e₂ := chains_two (k + 1) q
      rw [show k + 2 - 2 = k by omega, show k + 3 - 2 = k + 1 by omega] at h2
      rw [Nat.sub_zero, Nat.sub_zero] at h0'
      rw [show k + 1 + 2 = k + 3 from rfl] at e₂
      have p5 : 2 ^ 0 = 1 := rfl
      rw [parity 0] at h2
      omega
  · intro i hi
    have hn := next (i + 1)
    rw [show i + 1 + 2 = i + 3 from rfl] at hn
    have h2 := h.other (i + 1) (by omega)
    have hb : base (i + 1) = 2 ^ i := rfl
    rw [hprev, hlast, ups_add (by omega), show k + 1 - 1 - (k - 1 - i) = i + 1 by omega]
    rcases Nat.eq_or_lt_of_le hi with hik | hik
    · obtain rfl : k = i + 1 := by omega
      rw [show i + 1 - i = 1 by omega, show i + 1 - 1 - i = 0 by omega]
      rw [show i + 1 + 2 = i + 3 from rfl] at hprev hsum
      split_ifs at hsum <;> omega
    · have h3 := h.other (i + 3) (by omega)
      have hb3 : base (i + 3) = 2 ^ (i + 2) := rfl
      have e₁ := chains_two (k - 1 - i) r
      have e₂ := chains_two (k - i) q
      rw [show k + 2 - (i + 3) = k - 1 - i by omega, show k + 3 - (i + 3) = k - i by omega] at h3
      rw [show k + 2 - (i + 1) = k - 1 - i + 2 by omega,
        show k + 3 - (i + 1) = k - i + 2 by omega] at h2
      have p4 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
      have p5 : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
      rw [show i + 3 = i + 1 + 2 from rfl, parity (i + 1)] at h3
      rw [show i + 3 = i + 1 + 2 from rfl] at hb3 ⊢
      rw [show i + 3 = i + 1 + 2 from rfl] at hn
      omega
  · have h2 := h.other (k + 1) le_rfl
    have hb : base (k + 1) = 2 ^ k := rfl
    rw [ite_eq_right (by omega), show k + 2 - (k + 1) = 1 by omega,
      show k + 3 - (k + 1) = 2 by omega] at h2
    rw [show k + 1 + 2 = k + 3 from rfl] at hpk1
    rw [hlast]
    split_ifs at hsum1 <;> omega

theorem twos_le {n d : ℕ} (hn : n + 1 < 2 ^ d) : twos (n + 1) < d := by
  by_contra h
  have := Nat.le_of_dvd n.succ_pos ((two_pow_dvd n d).mpr (Nat.le_of_not_lt h))
  omega

/-- The chain goes on. -/
theorem next₀ (h : State k r q j s) (hj : j ≤ k + 1) :
    State k r q (j + 2) fun i => s i + if i = j then 1 else 0 where
  prev := by
    rw [ite_eq_right (by omega), h.prev]
    rfl
  last := by
    rw [ite_eq_right (by omega), h.last]
    rfl
  other i hi := by
    rw [← h.other i hi]
    simp only [pending]
    split_ifs <;> omega
  rel := by rw [Nat.add_mod_right, h.rel]
  odd hj2 := h.odd (by omega)
  le := by omega
  one h1 := by omega

/-- The number before the last one grows. -/
theorem next₁ (h : State k r q (k + 2) s) (hk : k % 2 = 0) (hr : r + 1 < 2 ^ (k + 2)) :
    State k (r + 1) q (k + 2 - twos (r + 1)) fun i => s i + if i = k + 2 then 1 else 0 := by
  have hv := twos_le hr
  refine ⟨?_, ?_, fun i hi => ?_, ?_, fun _ => h.odd (by omega), by omega, fun h1 => ?_⟩
  · rw [ite_eq_left rfl, h.prev]
    rfl
  · rw [ite_eq_right (by omega), h.last]
    rfl
  · have h₁ := h.other i hi
    have h₂ : pending i (k + 2) = 0 := by
      simp only [pending]
      exact ite_eq_right (by omega)
    rw [ite_eq_right (by omega), chains]
    rw [h₂] at h₁
    simp only [pending]
    split_ifs at h₁ ⊢ <;> omega
  · have := h.rel
    rw [chains]
    split_ifs <;> omega
  · exact Nat.le_of_dvd r.succ_pos ((two_pow_dvd r _).mpr (by omega))

/-- The last number grows. -/
theorem next₂ (h : State k r q (k + 3) s) (hk : k % 2 = 0) (hr : r < 2 ^ (k + 2)) :
    State k r (q + 1) (k + 3 - twos (q + 1)) fun i => s i + if i = k + 3 then 1 else 0 := by
  have hrel := h.rel
  have hq : q < r := by
    by_contra hlt
    have := chains_mono 1 (Nat.le_of_not_lt hlt)
    omega
  have hv := twos_le (show q + 1 < 2 ^ (k + 2) by omega)
  refine ⟨?_, ?_, fun i hi => ?_, ?_, fun h0 => .inr (by omega), by omega, fun h1 => by omega⟩
  · rw [ite_eq_right (by omega), h.prev]
    rfl
  · rw [ite_eq_left rfl, h.last]
  · have h₁ := h.other i hi
    have h₂ : pending i (k + 3) = 0 := by
      simp only [pending]
      exact ite_eq_right (by omega)
    rw [ite_eq_right (by omega), chains]
    rw [h₂] at h₁
    simp only [pending]
    split_ifs at h₁ ⊢ <;> omega
  · rw [chains]
    split_ifs <;> omega

theorem final (h : State k r q (k + 2) s) (hk : k % 2 = 0) (hr : r + 1 = 2 ^ (k + 2)) :
    Final k fun i => s i + if i = k + 2 then 1 else 0 := by
  have p2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
  have hB := Nat.one_le_two_pow (n := k)
  have hrel := h.rel
  have hq := h.q_le
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
  have t₁ : twos (m + 1) = 1 := by
    have h₁ := two_pow_dvd m 1
    have h₂ := two_pow_dvd m 2
    have h₃ : (2 ^ 1 ∣ m + 1) := ⟨2 * 2 ^ k - 1, by omega⟩
    have h₄ : ¬ (2 ^ 2 ∣ m + 1) := by
      rintro ⟨c, hc⟩
      omega
    have := h₁.mp h₃
    have := mt h₂.mpr h₄
    omega
  have t₀ : twos (m + 1 + 1) = 0 := by
    have h₂ := two_pow_dvd (m + 1) 1
    have h₄ : ¬ (2 ^ 1 ∣ m + 1 + 1) := by
      rintro ⟨c, hc⟩
      omega
    have := mt h₂.mpr h₄
    omega
  have hq2 : q = m + 1 := by
    rcases Nat.lt_trichotomy q (m + 1) with hlt | heq | hgt
    · have h₁ := chains_lt hlt (by omega)
      have h₂ := chains_mono 1 (show m + 1 ≤ m + 2 by omega)
      omega
    · exact heq
    · obtain rfl : q = m + 1 + 1 := by omega
      rcases h.odd (by omega) with h0 | h1 <;> omega
  subst hq2
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [ite_eq_left rfl, h.prev]
    have p1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  · rw [ite_eq_right (by omega), h.last]
    omega
  · have h₁ := h.other i hi
    have h₂ : pending i (k + 2) = 0 := by
      simp only [pending]
      exact ite_eq_right (by omega)
    have h₃ := chains_add (k + 2 - i) (m + 1)
    have h₄ : 2 ^ (k + 2) = 2 ^ (k + 2 - i) * 2 ^ i := by
      rw [← pow_add]
      congr 1
      omega
    have h₅ : 2 ≤ 2 ^ (k + 2 - i) := Nat.le_self_pow (by omega) 2
    have h₆ : (m + 1) / 2 ^ (k + 2 - i) = 2 ^ i - 1 := by
      have := Nat.one_le_two_pow (n := i)
      obtain ⟨c, hc⟩ : ∃ c, 2 ^ i = c + 1 := ⟨2 ^ i - 1, by omega⟩
      rw [hc, Nat.mul_succ] at h₄
      rw [hc, show m + 1 = 2 ^ (k + 2 - i) * c + (2 ^ (k + 2 - i) - 2) by omega,
        Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      rfl
    have h₇ := Nat.one_le_two_pow (n := i)
    have h₈ : chains (k + 2 - i) (m + 2) = chains (k + 2 - i) (m + 1) := by
      rw [show m + 2 = m + 1 + 1 from rfl, chains, t₀, ite_eq_right (by omega), Nat.add_zero]
    rw [show k + 2 - i + 1 = k + 3 - i by omega] at h₃
    rw [h₂, h₈] at h₁
    rw [ite_eq_right (show ¬ i = k + 2 by omega)]
    omega

/-- From the beginning the machine reaches the numbers at the end. -/
theorem run (hk : k % 2 = 0) (N : ℕ) : ∀ {r q j : ℕ} {s : ℕ → ℕ}, State k r q j s →
    r < 2 ^ (k + 2) → (2 * 2 ^ (k + 2) - r - q) * (k + 4) + (k + 3 - j) ≤ N →
    ∃ t, Final k t ∧ gray.Reach₁ (conf (dn (fun i => 2 * s i) (k + 3)))
      (conf (dn (fun i => 2 * t i) (k + 3))) := by
  induction N with
  | zero =>
    intro r q j s h hr hN
    have := h.q_le
    have : 0 < (2 * 2 ^ (k + 2) - r - q) * (k + 4) := Nat.mul_pos (by omega) (by omega)
    omega
  | succ N ih =>
    intro r q j s h hr hN
    have h₁ := (h.round hk hr).reach
    have hq := h.q_le
    have hj := h.le
    have hm : ∀ a, a + 1 = 2 * 2 ^ (k + 2) - r - q → (2 * 2 ^ (k + 2) - r - q) * (k + 4) =
        a * (k + 4) + (k + 4) := by
      intro a ha
      rw [← ha]
      ring
    rcases Nat.lt_or_ge j (k + 2) with hj2 | hj2
    · obtain ⟨t, ht, h₂⟩ := ih (h.next₀ (by omega)) hr (by omega)
      exact ⟨t, ht, h₁.trans h₂.reach⟩
    · rcases Nat.eq_or_lt_of_le hj2 with rfl | hj3
      · rcases Nat.lt_or_ge (r + 1) (2 ^ (k + 2)) with hr2 | hr2
        · have := hm (2 * 2 ^ (k + 2) - (r + 1) - q) (by omega)
          obtain ⟨t, ht, h₂⟩ := ih (h.next₁ hk hr2) hr2 (by omega)
          exact ⟨t, ht, h₁.trans h₂.reach⟩
        · exact ⟨_, h.final hk (by omega), h₁⟩
      · obtain rfl : j = k + 3 := by omega
        have := (h.next₂ hk hr).q_le
        have := hm (2 * 2 ^ (k + 2) - r - (q + 1)) (by omega)
        obtain ⟨t, ht, h₂⟩ := ih (h.next₂ hk hr) hr (by omega)
        exact ⟨t, ht, h₁.trans h₂.reach⟩

end State

end gray

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
