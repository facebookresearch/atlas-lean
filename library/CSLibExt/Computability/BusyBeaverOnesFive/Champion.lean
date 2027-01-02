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
import Mathlib.Tactic

/-!
# The machine that leaves 4098 ones

The machine `1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA` builds blocks of ones and of the word `001`. With
`m` ones and `k` words `001` behind them, a round of the head turns one word into ones and adds two
more ones, so that `m` grows by five. When no word is left, a sweep to the left turns three ones at
a time into a word; the number of ones left over decides how the run goes on, and the machine halts
when one is left over. This takes 47,176,870 steps.
-/

-- All declarations but the last one are private; other modules of the proof use them through
-- `import all`.

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA` -/
def champ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 2), some (true, true, 2),
  some (true, true, 1), some (true, true, 3), some (false, false, 4), some (true, false, 0),
  some (true, false, 3), none, some (false, false, 0)⟩

namespace champ

/-- The word `001` written from left to right. -/
abbrev word : List Bool := [false, false, true]

/-- The head is on the blank cell left of `m` ones and `k` words, followed by `R`. -/
def D (m k : ℕ) (R : List Bool) : Conf := ⟨[], 3, false :: (rep m [true] ++ (rep k word ++ R))⟩

theorem sweep_right (n : ℕ) (l r : List Bool) :
    champ.After n ⟨l, 1, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 1, r⟩ :=
  (After.right (b := []) (fun _ _ => .of 1 rfl) n l r).cast (Nat.mul_one n)

theorem sweep_left (n : ℕ) (l r : List Bool) :
    champ.After n ⟨rep n [true] ++ l, 3, [true] ++ r⟩ ⟨l, 3, [true] ++ (rep n [true] ++ r)⟩ :=
  (After.left (fun _ _ => .of 1 rfl) n l r).cast (Nat.mul_one n)

/-- One round: a word turns into ones. -/
theorem round (m k : ℕ) (R : List Bool) :
    champ.After (2 * m + 10) (D m (k + 1) R) (D (m + 5) k R) := by
  unfold D
  have h₁ : champ.After 2 ⟨[], 3, false :: (rep m [true] ++ (rep (k + 1) word ++ R))⟩
      ⟨[true], 1, rep (m + 1) [true] ++ (false :: false :: true :: (rep k word ++ R))⟩ :=
    .of 2 rfl
  have h₂ := sweep_right (m + 1) [true] (false :: false :: true :: (rep k word ++ R))
  have h₃ : champ.After 2
      ⟨rep (m + 1) [true] ++ [true], 1, false :: false :: true :: (rep k word ++ R)⟩
      ⟨rep (m + 4) [true], 3, [true] ++ (rep k word ++ R)⟩ := by
    have e : rep (m + 4) [true] = true :: true :: (rep (m + 1) [true] ++ [true]) := by
      have := rep_append (m + 1) [true] []
      rw [show m + 4 = m + 1 + 1 + 1 + 1 from rfl, rep_succ, rep_succ, rep_succ]
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and]
      rw [← List.append_assoc] at this
      simpa using this.symm
    rw [e]
    exact .of 2 rfl
  have h₄ := sweep_left (m + 4) [] (rep k word ++ R)
  rw [List.append_nil] at h₄
  have h₅ : champ.After 1 ⟨[], 3, [true] ++ (rep (m + 4) [true] ++ (rep k word ++ R))⟩
      ⟨[], 3, false :: (rep (m + 5) [true] ++ (rep k word ++ R))⟩ := .of 1 rfl
  exact (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))).cast (by ring)

theorem rounds (m k : ℕ) (R : List Bool) :
    champ.After (k * (2 * m + 5 * k + 5)) (D m k R) (D (m + 5 * k) 0 R) := by
  induction k generalizing m with
  | zero => exact (After.of 0 rfl).cast (Nat.zero_mul _).symm
  | succ k ih =>
    have := (round m k R).trans (ih (m + 5))
    rw [show m + 5 + 5 * k = m + 5 * (k + 1) by ring] at this
    exact this.cast (by ring)

theorem rep_true (n : ℕ) : rep n [true] = List.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, List.replicate_succ]; rfl

theorem rep_triple (j : ℕ) (l : List Bool) :
    rep (3 * j) [true] ++ l = rep j [true, true, true] ++ l := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 3 * (j + 1) = 3 + 3 * j by ring, rep_true, List.replicate_add, List.append_assoc,
      ← rep_true (3 * j), ih, rep_succ, List.append_assoc]
    rfl

theorem D_one (m : ℕ) : D m 0 [true] = D (m + 1) 0 [] := by
  unfold D
  simp only [rep_zero, List.nil_append, List.append_nil, rep_true, List.replicate_succ']

/-- The start of the conversion: the head goes to the right end and back to the ones. -/
theorem to_cycles (m : ℕ) :
    champ.After (m + 6) (D m 0 []) ⟨rep (m + 3) [true], 0, [true] ++ [true]⟩ := by
  unfold D
  have h₁ : champ.After 2 ⟨[], 3, false :: (rep m [true] ++ (rep 0 word ++ []))⟩
      ⟨[true], 1, rep (m + 1) [true] ++ []⟩ := .of 2 rfl
  have h₂ := sweep_right (m + 1) [true] []
  have h₃ : champ.After 3 ⟨rep (m + 1) [true] ++ [true], 1, []⟩
      ⟨rep (m + 3) [true], 0, [true] ++ [true]⟩ := by
    rw [show rep (m + 3) [true] = true :: (rep (m + 1) [true] ++ [true]) by
      simp only [rep_true, List.replicate_succ, List.cons_append]
      rw [← List.replicate_succ', List.replicate_succ]]
    exact .of 3 rfl
  exact (h₁.trans (h₂.trans h₃)).cast (by ring)

theorem cycles (j : ℕ) (l r : List Bool) :
    champ.After (j * 3) ⟨rep j [true, true, true] ++ l, 0, [true] ++ r⟩
      ⟨l, 0, [true] ++ (rep j word ++ r)⟩ :=
  After.left (fun _ _ => .of 3 rfl) j l r

theorem convert_zero (j : ℕ) :
    champ.After (6 * j + 13) (D (3 * j) 0 []) (D 2 (j + 1) [true]) := by
  have h₁ := to_cycles (3 * j)
  rw [show 3 * j + 3 = 3 * (j + 1) by ring, ← List.append_nil (rep (3 * (j + 1)) [true]),
    rep_triple] at h₁
  have h₂ := cycles (j + 1) [] [true]
  exact (h₁.trans (h₂.trans (.of 4 rfl))).cast (by ring)

theorem convert_two (j : ℕ) :
    champ.After (6 * j + 21) (D (3 * j + 2) 0 []) (D 4 (j + 1) [true]) := by
  have h₁ := to_cycles (3 * j + 2)
  rw [show 3 * j + 2 + 3 = 3 * (j + 1) + 2 by ring, show rep (3 * (j + 1) + 2) [true] =
    rep (3 * (j + 1)) [true] ++ [true, true] by
      simp only [rep_true, List.replicate_add]; rfl, rep_triple] at h₁
  have h₂ := cycles (j + 1) [true, true] [true]
  exact (h₁.trans (h₂.trans (.of 10 rfl))).cast (by ring)

/-- The configuration in which the machine halts, with `j` words. -/
def H (j : ℕ) : Conf := ⟨[], 4, false :: false :: true :: (rep j word ++ [true])⟩

theorem convert_one (j : ℕ) : champ.After (6 * j + 12) (D (3 * j + 1) 0 []) (H (j + 1)) := by
  have h₁ := to_cycles (3 * j + 1)
  rw [show 3 * j + 1 + 3 = 3 * (j + 1) + 1 by ring, show rep (3 * (j + 1) + 1) [true] =
    rep (3 * (j + 1)) [true] ++ [true] by
      simp only [rep_true, List.replicate_add]; rfl, rep_triple] at h₁
  have h₂ := cycles (j + 1) [true] [true]
  exact (h₁.trans (h₂.trans (.of 2 rfl))).cast (by ring)

theorem start : champ.After 14 ⟨[], 0, []⟩ (D 5 0 []) := .of 14 rfl

/-- One step of the map on the numbers of ones: `3 j ↦ 5 j + 8` and `3 j + 2 ↦ 5 j + 10`. -/
theorem macro_zero (j : ℕ) :
    champ.After (5 * j ^ 2 + 25 * j + 27) (D (3 * j) 0 []) (D (5 * j + 8) 0 []) := by
  have := (convert_zero j).trans (rounds 2 (j + 1) [true])
  rw [D_one, show 2 + 5 * (j + 1) + 1 = 5 * j + 8 by ring] at this
  exact this.cast (by ring)

theorem macro_two (j : ℕ) :
    champ.After (5 * j ^ 2 + 29 * j + 39) (D (3 * j + 2) 0 []) (D (5 * j + 10) 0 []) := by
  have := (convert_two j).trans (rounds 4 (j + 1) [true])
  rw [D_one, show 4 + 5 * (j + 1) + 1 = 5 * j + 10 by ring] at this
  exact this.cast (by ring)

theorem run_to_halt : champ.After 47176869 ⟨[], 0, []⟩ (H 4095) := by
  have h := start.trans (macro_two 1)
  have h := h.trans (macro_zero 5)
  have h := h.trans (macro_zero 11)
  have h := h.trans (macro_zero 21)
  have h := h.trans (macro_two 37)
  have h := h.trans (macro_zero 65)
  have h := h.trans (macro_zero 111)
  have h := h.trans (macro_two 187)
  have h := h.trans (macro_zero 315)
  have h := h.trans (macro_two 527)
  have h := h.trans (macro_two 881)
  have h := h.trans (macro_two 1471)
  have h := h.trans (macro_zero 2455)
  exact (h.trans (convert_one 4094)).cast (by norm_num)

end champ

/-! ### The score and the halting time -/

/-- The ones of a tape that is blank left of `o` and holds the cells `r` from `o` on. -/
theorem onesAt_of_tape {M : Machine 5} {t : ℕ} (o : ℤ) (r : List Bool)
    (hl : ∀ k : ℕ, (run M t).tape (o - 1 - k) = 0)
    (hr : ∀ k : ℕ, (run M t).tape (o + k) = sym (r.getD k false)) : onesAt M t = r.count true := by
  rw [← card_onesFrom r o]
  unfold onesAt
  congr 1
  ext i
  rw [Finset.mem_filter, mem_onesFrom]
  constructor
  · rintro ⟨-, hi⟩
    by_cases hh : o ≤ i
    · refine ⟨hh, ?_⟩
      have := hr (i - o).toNat
      rw [show o + ((i - o).toNat : ℤ) = i by omega, hi] at this
      revert this
      cases r.getD (i - o).toNat false <;> decide
    · have := hl (o - 1 - i).toNat
      rw [show o - 1 - ((o - 1 - i).toNat : ℤ) = i by omega, hi] at this
      exact absurd this (by decide)
  · rintro ⟨hh, h₂⟩
    have h₁ := hr (i - o).toNat
    rw [show o + ((i - o).toNat : ℤ) = i by omega, h₂] at h₁
    exact ⟨mem_window_of_tape_eq_one M t h₁, h₁⟩

theorem count_rep (n : ℕ) (u : List Bool) : (rep n u).count true = n * u.count true := by
  induction n with
  | zero => simp [rep_zero]
  | succ n ih => rw [rep_succ, List.count_append, ih]; ring

/-- The champion. -/
def champM : Machine 5 := fun q a =>
  match q, a with
  | 0, 0 => (1, .right, some 1) | 0, 1 => (1, .left, some 2)
  | 1, 0 => (1, .right, some 2) | 1, 1 => (1, .right, some 1)
  | 2, 0 => (1, .right, some 3) | 2, 1 => (0, .left, some 4)
  | 3, 0 => (1, .left, some 0) | 3, 1 => (1, .left, some 3)
  | 4, 0 => (1, .right, none) | 4, 1 => (0, .left, some 0)

theorem champM_fits : champ.Fits champM := by
  intro q a w d q' h
  fin_cases q <;> cases a <;> simp only [champ, Ten.at] at h <;> cases h <;> rfl

/-- If the champion reaches `champ.H 4095` after `n` steps, then it halts in the next step and
leaves 4098 ones. -/
theorem champM_halts {n : ℕ} (h : champ.After n ⟨[], 0, []⟩ (champ.H 4095)) :
    ∃ hH : Halts champM, haltTime champM hH = n + 1 ∧ onesAt champM (n + 1) = 4098 := by
  have hn : Describes (champ.H 4095) (run champM n) :=
    h champM champM_fits _ (describes_blankIn 0)
  have hst := step_of_state_some champM hn.state
  have hscan : (run champM n).tape (run champM n).head = 0 := by
    have := hn.right 0
    rw [Nat.cast_zero, add_zero] at this
    rw [this]
    rfl
  rw [hscan] at hst
  have hhalt : HaltsWithin champM (n + 1) := by
    rw [HaltsWithin, run_succ, hst]
    rfl
  have hH : Halts champM := ⟨n + 1, hhalt⟩
  have htime : haltTime champM hH = n + 1 := by
    refine le_antisymm (haltTime_le champM hH hhalt) ?_
    by_contra hlt
    have := haltsWithin_mono (haltsWithin_haltTime champM hH) (show haltTime champM hH ≤ n by omega)
    rw [HaltsWithin, hn.state] at this
    exact Option.some_ne_none _ this
  refine ⟨hH, htime, ?_⟩
  have htape : (run champM (n + 1)).tape =
      Function.update (run champM n).tape (run champM n).head 1 := by
    rw [run_succ, hst]
    rfl
  rw [onesAt_of_tape (run champM n).head (true :: false :: true :: (rep 4095 champ.word ++ [true]))
    (fun k => ?_) (fun k => ?_)]
  · rw [List.count_cons, List.count_cons, List.count_cons, List.count_append, count_rep]
    rfl
  · rw [htape, Function.update_of_ne (by omega), hn.left k]
    rfl
  · rw [htape]
    cases k with
    | zero => simp [sym]
    | succ k =>
      rw [Function.update_of_ne (by push_cast; omega), hn.right (k + 1)]
      rfl

theorem le_busyBeaverOnes_five : 4098 ≤ busyBeaverOnes 5 := by
  obtain ⟨hH, htime, hones⟩ := champM_halts champ.run_to_halt
  refine le_trans ?_ (scoreOf_le_busyBeaverOnes champM)
  rw [scoreOf, dite_eq_left hH, htime, hones]

public theorem Internal.le_busyBeaverSteps_five : 47176870 ≤ busyBeaverSteps 5 := by
  obtain ⟨hH, htime, -⟩ := champM_halts champ.run_to_halt
  exact htime.ge.trans (haltTime_le_busyBeaverSteps champM hH)

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
