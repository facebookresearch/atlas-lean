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
# A machine with a cascade of counters

The left side of the tape of this machine consists of blocks of the word `011`. Two neighbouring
blocks are separated either by `01` or by one of the four digits `1`, `010`, `11` and `0101` of a
counter in base four. A particle comes from the right, passes the separators `01` and is turned
round by a digit; the digit becomes the next one, and a digit `0101` sends the particle on to the
next block before it becomes `1`.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- `1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC` -/
def cascade : Program := Ten.at ⟨some (true, true, 1), some (true, true, 3), some (true, false, 2),
  some (false, true, 2), some (true, true, 0), some (true, false, 3), some (false, true, 4),
  some (false, false, 1), none, some (true, true, 2)⟩

namespace cascade

/-- A block of `n` words `011` in front of `l`. -/
def w (n : ℕ) (l : List Bool) : List Bool := rep n [false, true, true] ++ l

/-- The separator `01` in front of `l`. -/
abbrev sep (l : List Bool) : List Bool := false :: true :: l

/-- The digit `010` in front of `l`. -/
abbrev mid (l : List Bool) : List Bool := false :: true :: false :: l

theorem w_succ (n : ℕ) (l : List Bool) : w (n + 1) l = false :: true :: true :: w n l := rfl

theorem w_add (m n : ℕ) (l : List Bool) : w (m + n) l = w m (w n l) := rep_add m n _ l

theorem w_comm (m n : ℕ) (l : List Bool) : w m (w n l) = w n (w m l) := by
  rw [← w_add, Nat.add_comm, w_add]

/-- The state of a particle that moves to the right: `A` or `C`. -/
def ph (p : Bool) : Fin 5 := if p then 0 else 2

/-- The parity of a number. -/
def odd (n : ℕ) : Bool := n % 2 == 1

theorem odd_succ (n : ℕ) : odd (n + 1) = !odd n := by
  unfold odd
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem odd_add_two (n : ℕ) : odd (n + 2) = odd n := by rw [odd_succ, odd_succ, Bool.not_not]

theorem odd_add_mul (n k : ℕ) : odd (n + 2 * k) = odd n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, odd_add_two, ih]

/-! ### Particles between the words -/

theorem back_w (n : ℕ) (l r : List Bool) :
    cascade.Reach (back (w n l) 1 r) (back l 1 (w n r)) :=
  Reach.back (fun _ _ => .of 3 rfl) n l r

theorem word (p : Bool) (l r : List Bool) :
    cascade.Reach ⟨true :: l, ph p, w 1 r⟩ ⟨true :: w 1 l, ph !p, r⟩ := by
  cases p <;> exact .of 5 rfl

theorem words (n : ℕ) (p : Bool) (l r : List Bool) :
    cascade.Reach ⟨true :: l, ph p, w n r⟩ ⟨true :: w n l, ph (p ^^ odd n), r⟩ := by
  induction n generalizing p l with
  | zero => rw [show (p ^^ odd 0) = p by cases p <;> rfl]; exact .refl _
  | succ n ih =>
    have h := (word p l (w n r)).trans (ih (!p) (w 1 l))
    rw [← w_add, w_comm n 1, ← w_add, Nat.add_comm 1 n] at h
    rwa [odd_succ, show (p ^^ !odd n) = ((!p) ^^ odd n) by cases p <;> cases odd n <;> rfl]

/-- A particle in state `C` that finds a `0` behind it. -/
theorem lift (l r : List Bool) :
    cascade.Reach ⟨false :: l, 2, w 1 r⟩ ⟨true :: sep (false :: l), 0, r⟩ := .of 5 rfl

theorem lift_words (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨false :: l, 2, w (b + 1) r⟩
      ⟨true :: w b (sep (false :: l)), ph (odd (b + 1)), r⟩ := by
  have h := (lift l (w b r)).trans (words b true (sep (false :: l)) r)
  rw [← w_add, Nat.add_comm 1 b] at h
  rwa [odd_succ, show (!odd b) = (true ^^ odd b) by cases odd b <;> rfl]

/-- A particle that moves to the left passes a separator. -/
theorem back_sep (l r : List Bool) :
    cascade.Reach (back (sep (false :: l)) 1 r) (back (false :: l) 1 (sep r)) := .of 6 rfl

theorem back_sep_w (a : ℕ) (l r : List Bool) :
    cascade.Reach (back (sep (w (a + 1) l)) 1 r) (back l 1 (w (a + 1) (sep r))) :=
  (back_sep _ _).trans (back_w (a + 1) l (sep r))

/-! ### Particles that leave a separator to the right -/

theorem leave_A (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨true :: l, 0, sep (w (b + 1) r)⟩
      ⟨true :: w b (sep (w 1 l)), ph (odd (b + 1)), r⟩ :=
  (show cascade.Reach ⟨true :: l, 0, sep (w (b + 1) r)⟩ ⟨w 1 l, 2, w (b + 1) r⟩
    from .of 2 rfl).trans (lift_words b (true :: true :: l) r)

theorem leave_C_one (l r : List Bool) :
    cascade.Reach ⟨true :: l, 2, sep (w 1 r)⟩ ⟨w 1 (mid l), 2, r⟩ := by
  refine (Reach.of 10 rfl).trans (?_ : cascade.Reach ⟨false :: l, 2, w 1 (sep r)⟩ _)
  exact (lift l (sep r)).trans (.of 2 rfl)

theorem leave_C (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨true :: l, 2, sep (w (b + 2) r)⟩
      ⟨true :: w b (sep (w 1 (mid l))), ph (odd (b + 1)), r⟩ := by
  have h := leave_C_one l (w (b + 1) r)
  rw [← w_add, Nat.add_comm 1 (b + 1)] at h
  exact h.trans (lift_words b _ r)

/-- A particle in state `C` with a `0` behind it is sent back by a separator. -/
theorem again (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨false :: l, 2, sep (w (b + 1) r)⟩ (back (false :: l) 1 (w 1 (sep (w b r)))) :=
  .of 9 rfl

theorem leave_two (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨true :: l, 2, sep (sep (w b r))⟩
      ⟨true :: w (b + 1) (true :: l), ph (odd b), r⟩ := by
  refine (Reach.of 4 rfl).trans (?_ : cascade.Reach ⟨true :: w 1 (true :: l), 2, w b r⟩ _)
  have h := words b false (w 1 (true :: l)) r
  rw [← w_add] at h
  rwa [show (false ^^ odd b) = odd b by cases odd b <;> rfl] at h

theorem leave_two_zero (b : ℕ) (l r : List Bool) :
    cascade.Reach ⟨false :: l, 2, sep (sep (w b r))⟩
      ⟨true :: w (b + 1) (false :: l), ph (odd b), r⟩ := by
  refine (Reach.of 4 rfl).trans (?_ : cascade.Reach ⟨true :: w 1 (false :: l), 2, w b r⟩ _)
  have h := words b false (w 1 (false :: l)) r
  rw [← w_add] at h
  rwa [show (false ^^ odd b) = odd b by cases odd b <;> rfl] at h

/-! ### One arrival -/

/-- A particle that comes over `b` words to `L` leaves with phase `p` over `h` words and `L'`. -/
def One (p : Bool) (b h : ℕ) (L L' : List Bool) : Prop :=
  ∀ r, cascade.Reach (back L 1 (w b r)) ⟨true :: w h L', ph p, r⟩

/-- A particle that comes over `b` words to `L` uses up all words and stops in state `C`. -/
def Used (b : ℕ) (L L' : List Bool) : Prop :=
  ∀ r, cascade.Reach (back L 1 (w b r)) ⟨w 1 L', 2, r⟩

theorem One.shift {p : Bool} {b h : ℕ} {L L' : List Bool} (H : One p b h L L') (j : ℕ) :
    One p (b + 2 * j) (h + 2 * j) L L' := by
  intro r
  have h₁ := H (w (2 * j) r)
  have h₂ := words (2 * j) p (w h L') r
  rw [← w_add] at h₁
  rw [show (p ^^ odd (2 * j)) = p by
    have := odd_add_mul 0 j
    rw [Nat.zero_add] at this
    rw [this]
    cases p <;> rfl, ← w_add, Nat.add_comm] at h₂
  exact h₁.trans h₂

theorem one_digit {b : ℕ} (l : List Bool) : One (odd (b + 1)) (b + 1) b (true :: l) (mid l) :=
  fun r => (show cascade.Reach _ ⟨false :: l, 2, w (b + 1) r⟩ from .of 1 rfl).trans
    (lift_words b l r)

theorem one_mid (b c : ℕ) (l : List Bool) :
    One (odd b) b (b + 1) (mid (w (c + 1) l)) (true :: true :: w c l) := by
  intro r
  refine (back_sep _ _).trans ((Reach.of 5 rfl).trans
    (?_ : cascade.Reach ⟨true :: w 1 (true :: true :: w c l), 2, w b r⟩ _))
  have h := words b false (w 1 (true :: true :: w c l)) r
  rw [← w_add] at h
  rwa [show (false ^^ odd b) = odd b by cases odd b <;> rfl] at h

section Static

variable {a h : ℕ} {Z Z' : List Bool}

/-- The way to an inner level. -/
theorem enter (a b : ℕ) (Z r : List Bool) :
    cascade.Reach (back (sep (w (a + 1) Z)) 1 (w b r)) (back Z 1 (w (a + 1) (sep (w b r)))) :=
  back_sep_w a Z _

theorem One.static_good (H : One true (a + 1) h Z Z') (b : ℕ) :
    One (odd (b + 1)) (b + 1) b (sep (w (a + 1) Z)) (sep (w (h + 1) Z')) := fun r =>
  (enter a (b + 1) Z r).trans ((H _).trans (by
    have := leave_A b (w h Z') r
    rwa [← w_add, Nat.add_comm 1 h] at this))

theorem One.static_bad (H : One false (a + 1) h Z Z') (b : ℕ) :
    One (odd (b + 1)) (b + 2) b (sep (w (a + 1) Z)) (sep (w 1 (mid (w h Z')))) := fun r =>
  (enter a (b + 2) Z r).trans ((H _).trans (leave_C b _ r))

theorem One.static_used (H : One false (a + 1) h Z Z') :
    Used 1 (sep (w (a + 1) Z)) (mid (w h Z')) := fun r =>
  (enter a 1 Z r).trans ((H _).trans (leave_C_one _ r))

end Static

/-! ### The last digit -/

/-- A particle that comes over `b + 1` words to `L` is led to `V` over `f` words, between the two a
separator with `b` words. -/
def Turn (b f : ℕ) (L V : List Bool) : Prop :=
  ∀ r, cascade.Reach (back L 1 (w (b + 1) r)) (back V 1 (w f (sep (w b r))))

/-- The first cell is a `0`. -/
def Zero (l : List Bool) : Prop := ∃ l', l = false :: l'

theorem zero_w (n : ℕ) (l : List Bool) : Zero (w (n + 1) l) := ⟨_, w_succ n l⟩

section Last

variable {b c f h : ℕ} {L V V' Z Z' : List Bool}

theorem again_w (j b : ℕ) (V r : List Bool) :
    cascade.Reach ⟨w (j + 1) V, 2, sep (w (b + 1) r)⟩ (back V 1 (w (j + 2) (sep (w b r)))) := by
  have h := (again b (true :: true :: w j V) r).trans (back_w (j + 1) V (w 1 (sep (w b r))))
  rwa [← w_add] at h

theorem Turn.good (T : Turn (b + 1) f L V) (H : One true f h V V') :
    One (odd (b + 1)) (b + 2) b L (sep (w (h + 1) V')) := fun r =>
  (T r).trans ((H _).trans (by
    have := leave_A b (w h V') r
    rwa [← w_add, Nat.add_comm 1 h] at this))

theorem Turn.bad (T : Turn (b + 2) f L V) (H : One false f h V V') :
    One (odd (b + 1)) (b + 3) b L (sep (w 1 (mid (w h V')))) := fun r =>
  (T r).trans ((H _).trans (leave_C b _ r))

theorem Turn.used (T : Turn 1 f L V) (H : One false f h V V') : Used 2 L (mid (w h V')) := fun r =>
  (T r).trans ((H _).trans (leave_C_one _ r))

/-- A static block whose inner words are used up. -/
theorem Used.turn {a : ℕ} (H : Used (a + 1) Z V) (b : ℕ) : Turn b 2 (sep (w (a + 1) Z)) V :=
  fun r => (enter a (b + 1) Z r).trans ((H _).trans (again_w 0 b V r))

/-- The way to the level behind a digit `0101`. -/
theorem enter_two (hz : Zero (w c Z)) (b : ℕ) (r : List Bool) :
    cascade.Reach (back (sep (sep (w c Z))) 1 (w b r)) (back Z 1 (w c (sep (sep (w b r))))) := by
  obtain ⟨l, hl⟩ := hz
  have h := back_w c Z (sep (sep (w b r)))
  rw [hl] at h ⊢
  exact (back_sep (true :: false :: l) (w b r)).trans ((back_sep l (sep (w b r))).trans h)

/-- A wrong exit of the level behind a digit `0101`. -/
theorem One.turn (hz : Zero (w c Z)) (H : One true c h Z Z') (b : ℕ) :
    Turn b (h + 2) (sep (sep (w c Z))) Z' := fun r =>
  (enter_two hz (b + 1) r).trans ((H _).trans
    ((show cascade.Reach _ ⟨w (h + 1) Z', 2, sep (w (b + 1) r)⟩ from .of 2 rfl).trans
      (again_w h b Z' r)))

theorem One.last (hz : Zero (w c Z)) (H : One false c h Z Z') (b : ℕ) :
    One (odd b) b (b + 1) (sep (sep (w c Z))) (true :: w h Z') := fun r =>
  (enter_two hz b r).trans ((H _).trans (leave_two b _ r))

theorem Used.last (hz : Zero (w c Z)) (H : Used c Z V) (b : ℕ) :
    One (odd b) b (b + 2) (sep (sep (w c Z))) V := fun r =>
  (enter_two hz b r).trans ((H _).trans (by
    have := leave_two_zero b (true :: true :: V) r
    rwa [show false :: true :: true :: V = w 1 V from rfl, ← w_add] at this))

/-- More words than are used up. -/
theorem Used.more (H : Used f L V) (j : ℕ) :
    One false (f + 2 * (j + 1)) (2 * j + 1) L (sep (w 1 V)) := by
  intro r
  rw [w_add]
  have h := (H (w (2 * j + 1 + 1) r)).trans (lift_words (2 * j + 1) (true :: true :: V) r)
  rwa [show odd (2 * j + 1 + 1) = false by
    rw [Nat.add_assoc, Nat.add_comm, odd_add_mul]; rfl] at h

/-! ### An empty block behind the last digit -/

theorem One.empty_static_good {a : ℕ} (H : One true (a + 1) h Z Z') (b : ℕ) :
    One (odd b) b (b + h + 2) (sep (sep (sep (w (a + 1) Z)))) Z' := fun r =>
  (enter_two (c := 0) ⟨_, rfl⟩ b r).trans ((back_sep_w a Z _).trans ((H _).trans
    ((show cascade.Reach _ ⟨w (h + 1) Z', 2, sep (sep (w b r))⟩ from .of 2 rfl).trans (by
      have := leave_two_zero b (true :: true :: w h Z') r
      rwa [← w_succ, ← w_add, show b + 1 + (h + 1) = b + h + 2 by omega] at this))))

theorem One.empty_static_bad {a : ℕ} (H : One false (a + 1) h Z Z') (b : ℕ) :
    One (odd (b + 1)) (b + 2) b (sep (sep (sep (w (a + 1) Z))))
      (sep (w 1 (mid (w 1 (true :: w h Z'))))) := fun r =>
  (enter_two (c := 0) ⟨_, rfl⟩ (b + 2) r).trans ((back_sep_w a Z _).trans ((H _).trans
    ((leave_two 0 _ (sep (w (b + 2) r))).trans (leave_C b _ r))))

end Last

/-- An empty block and the blank part of the tape behind the last digit. -/
theorem one_blank (b : ℕ) :
    One (odd (b + 1)) (b + 2) b (sep (sep [])) (sep (w 1 (mid (w 1 [])))) := fun r => by
  have h : cascade.Reach (back (sep (sep [])) 1 (w 2 (w b r)))
    ⟨true :: sep (w 1 (mid (w 1 []))), 0, w b r⟩ := .of 39 rfl
  have h' := h.trans (words b true _ r)
  rwa [show (true ^^ odd b) = odd (b + 1) by rw [odd_succ]; cases odd b <;> rfl] at h'

/-! ### Many arrivals -/

/-- After `t` particles that all leave with phase `p` the front `b` has become `b'` and the list
`L` has become `L'`. A particle that leaves adds one word to the front. -/
def Runs (p : Bool) : ℕ → ℕ → List Bool → ℕ → List Bool → Prop
  | 0, b, L, b', L' => b = b' ∧ L = L'
  | t + 1, b, L, b', L' => ∃ h M, One p b h L M ∧ Runs p t (h + 1) M b' L'

section Runs

variable {p : Bool} {s t b b' b'' h : ℕ} {L L' L'' Z Z' : List Bool}

theorem Runs.refl (p : Bool) (b : ℕ) (L : List Bool) : Runs p 0 b L b L := ⟨rfl, rfl⟩

theorem One.runs (H : One p b h L L') : Runs p 1 b L (h + 1) L' := ⟨h, L', H, rfl, rfl⟩

theorem Runs.trans (H₁ : Runs p s b L b' L') (H₂ : Runs p t b' L' b'' L'') :
    Runs p (s + t) b L b'' L'' := by
  induction s generalizing b L with
  | zero =>
    obtain ⟨rfl, rfl⟩ := H₁
    rwa [Nat.zero_add]
  | succ s ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H₁
    rw [Nat.succ_add]
    exact ⟨h, M, h₁, ih h₂⟩

theorem Runs.shift (H : Runs p t b L b' L') (j : ℕ) :
    Runs p t (b + 2 * j) L (b' + 2 * j) L' := by
  induction t generalizing b L with
  | zero =>
    obtain ⟨rfl, rfl⟩ := H
    exact .refl _ _ _
  | succ t ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H
    refine ⟨h + 2 * j, M, h₁.shift j, ?_⟩
    have := ih h₂
    rwa [Nat.add_right_comm] at this

theorem Runs.pos (H : Runs p t b L b' L') (hb : 1 ≤ b) : 1 ≤ b' := by
  induction t generalizing b L with
  | zero => exact H.1 ▸ hb
  | succ t ih =>
    obtain ⟨h, M, -, h₂⟩ := H
    exact ih h₂ (Nat.succ_pos h)

theorem Runs.split_last (H : Runs p (t + 1) b L b' L') :
    ∃ b₁ L₁ h, Runs p t b L b₁ L₁ ∧ One p b₁ h L₁ L' ∧ b' = h + 1 := by
  induction t generalizing b L with
  | zero =>
    obtain ⟨h, M, h₁, rfl, rfl⟩ := H
    exact ⟨b, L, h, .refl _ _ _, h₁, rfl⟩
  | succ t ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H
    obtain ⟨b₁, L₁, k, h₃, h₄, h₅⟩ := ih h₂
    exact ⟨b₁, L₁, k, ⟨h, M, h₁, h₃⟩, h₄, h₅⟩

theorem Runs.one (H : Runs p 1 b L b' L') : ∃ h, One p b h L L' ∧ b' = h + 1 := by
  obtain ⟨h, M, h₁, rfl, rfl⟩ := H
  exact ⟨h, h₁, rfl⟩

/-- Many arrivals at a static block. -/
theorem Runs.static {a a' : ℕ} (H : Runs true t (a + 1) Z a' Z') (b : ℕ) :
    Runs (odd (b + 1)) t (b + 1) (sep (w (a + 1) Z)) (b + 1) (sep (w a' Z')) := by
  induction t generalizing a Z with
  | zero =>
    obtain ⟨rfl, rfl⟩ := H
    exact .refl _ _ _
  | succ t ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H
    exact ⟨b, _, h₁.static_good b, ih h₂⟩

/-- The digit `d` in front of `l`. -/
def dig : ℕ → List Bool → List Bool
  | 0, l => true :: l
  | 1, l => mid l
  | 2, l => true :: true :: l
  | _, l => sep (sep l)

theorem dig_zero_one (b : ℕ) (l : List Bool) :
    Runs (odd (b + 1)) 1 (b + 1) (dig 0 l) (b + 1) (dig 1 l) := (one_digit l).runs

theorem dig_two_three (b : ℕ) (l : List Bool) :
    Runs (odd (b + 1)) 1 (b + 1) (dig 2 l) (b + 1) (dig 3 l) := (one_digit (true :: l)).runs

theorem dig_one_two (b c : ℕ) (l : List Bool) :
    Runs (odd (b + 1)) 1 (b + 1) (dig 1 (w (c + 1) l)) (b + 3) (dig 2 (w c l)) :=
  (one_mid (b + 1) c l).runs

/-- From the digit `d` to the digit `d'` without an arrival at the next level. -/
theorem dig_few {d d' : ℕ} (hd : d ≤ d') (hd' : d' ≤ 3) (b c q : ℕ) (l : List Bool)
    (hq : q = if d ≤ 1 ∧ 2 ≤ d' then 1 else 0) :
    Runs (odd (b + 1)) (d' - d) (b + 1) (dig d (w (c + q) l)) (b + 1 + 2 * q) (dig d' (w c l)) := by
  have h₃ : Runs (odd (b + 1)) 1 (b + 3) (dig 2 (w c l)) (b + 3) (dig 3 (w c l)) := by
    have := dig_two_three (b + 2) (w c l)
    rwa [odd_add_two (b + 1)] at this
  subst hq
  interval_cases d' <;> interval_cases d
  · exact .refl _ _ _
  · exact dig_zero_one b _
  · exact .refl _ _ _
  · exact (dig_zero_one b _).trans (dig_one_two b c l)
  · exact dig_one_two b c l
  · exact .refl _ _ _
  · exact ((dig_zero_one b _).trans (dig_one_two b c l)).trans h₃
  · exact (dig_one_two b c l).trans h₃
  · exact dig_two_three b _
  · exact .refl _ _ _

/-- `n` arrivals at the next level turn the last digit `n` times. -/
theorem Runs.turns {n f f' : ℕ} (H : Runs false n f Z f' Z') (hf : 1 ≤ f) (j b : ℕ) :
    Runs (odd (b + 1)) (4 * n) (b + 1) (dig 3 (w (f + 2 * (n + j)) Z)) (b + 1 + 4 * n)
      (dig 3 (w (f' + 2 * j) Z')) := by
  induction n generalizing f Z b with
  | zero =>
    obtain ⟨rfl, rfl⟩ := H
    rw [Nat.zero_add]
    exact .refl _ _ _
  | succ n ih =>
    obtain ⟨h, M, h₁, h₂⟩ := H
    have hz : Zero (w (f + 2 * (n + 1 + j)) Z) := by
      rw [show f + 2 * (n + 1 + j) = f + 2 * (n + 1 + j) - 1 + 1 by omega]
      exact zero_w _ _
    have s₁ := ((h₁.shift (n + 1 + j)).last hz (b + 1)).runs
    have s₂ := dig_few (d := 0) (d' := 3) (by omega) le_rfl (b + 2) (h + 1 + 2 * (n + j)) 1 M rfl
    have s₃ := ih h₂ (Nat.succ_pos h) (b + 4)
    rw [show h + 1 + 2 * (n + j) + 1 = h + 2 * (n + 1 + j) by ring, odd_add_two (b + 1)] at s₂
    rw [show b + 4 + 1 = b + 1 + 2 * 2 by ring, odd_add_mul] at s₃
    rw [show 4 * (n + 1) = 1 + (3 - 0) + 4 * n by omega,
      show b + 1 + (1 + (3 - 0) + 4 * n) = b + 1 + 2 * 2 + 4 * n by omega]
    exact (s₁.trans s₂).trans s₃

/-- `n` arrivals at the next level, starting with the digit `d`. -/
theorem Runs.start {n f f' : ℕ} (H : Runs false n f Z f' Z') (hf : 1 ≤ f) {d : ℕ} (hd : d ≤ 3)
    (j b q : ℕ) (hq : q = if d ≤ 1 then 1 else 0) :
    Runs (odd (b + 1)) (3 - d + 4 * n) (b + 1) (dig d (w (f + 2 * (n + j) + q) Z))
      (b + 1 + 2 * q + 4 * n) (dig 3 (w (f' + 2 * j) Z')) := by
  have h₁ := dig_few hd le_rfl b (f + 2 * (n + j)) q Z (by simpa using hq)
  have h₂ := H.turns hf j (b + 2 * q)
  rw [Nat.add_right_comm, odd_add_mul] at h₂
  exact h₁.trans h₂

/-- `n + 1` arrivals at the next level, from the digit `d` to the digit `d'`. -/
theorem Runs.through {n f f' : ℕ} (H : Runs false (n + 1) f Z f' Z') (hf : 1 ≤ f) {d d' : ℕ}
    (hd : d ≤ 3) (hd' : d' ≤ 3) (b q q' : ℕ) (hq : q = if d ≤ 1 then 1 else 0)
    (hq' : q' = if 2 ≤ d' then 1 else 0) (hf' : q' + 1 ≤ f') :
    Runs (odd (b + 1)) (3 - d + 4 * n + 1 + d') (b + 1) (dig d (w (f + 2 * n + q) Z))
      (b + 1 + 2 * q + 4 * n + 2 + 2 * q') (dig d' (w (f' - (q' + 1)) Z')) := by
  obtain ⟨f₁, Z₁, h, h₁, h₂, rfl⟩ := H.split_last
  have s₁ := h₁.start hf hd 0 b q hq
  obtain ⟨f₂, rfl⟩ := Nat.exists_eq_add_of_le (h₁.pos hf)
  have s₂ := (h₂.last (by rw [Nat.add_comm 1]; exact zero_w _ _) (b + 1 + 2 * q + 4 * n)).runs
  have s₃ := dig_few (Nat.zero_le d') hd' (b + 2 * q + 4 * n + 2) (h - q') q' Z'
    (by simpa using hq')
  have e₁ : odd (b + 1 + 2 * q + 4 * n) = odd (b + 1) := by
    rw [show b + 1 + 2 * q + 4 * n = b + 1 + 2 * (q + 2 * n) by ring, odd_add_mul]
  have e₂ : odd (b + 2 * q + 4 * n + 2 + 1) = odd (b + 1) := by
    rw [show b + 2 * q + 4 * n + 2 + 1 = b + 1 + 2 * (q + 2 * n + 1) by ring, odd_add_mul]
  rw [e₁] at s₂
  rw [e₂, Nat.sub_add_cancel (by omega),
    show b + 2 * q + 4 * n + 2 + 1 = b + 1 + 2 * q + 4 * n + 1 + 1 by omega, Nat.sub_zero] at s₃
  rw [show h + 1 - (q' + 1) = h - q' by omega, show b + 1 + 2 * q + 4 * n + 2 + 2 * q' =
    b + 1 + 2 * q + 4 * n + 1 + 1 + 2 * q' by omega]
  exact (s₁.trans s₂).trans s₃

end Runs

end cascade

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
