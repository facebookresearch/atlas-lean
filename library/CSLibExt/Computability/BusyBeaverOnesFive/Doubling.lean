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
# A machine that doubles a block of cells

The machine turns `n` blocks `0011` in front of the head into `2 * n` such blocks whenever `n` is a
power of two. The proof by induction only uses the rules of the structure `Doubles`.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- The rules. `A` and `R` are configurations given by the cells behind the head, written in a way
that depends on the machine, and by the cells in front of it. -/
structure Doubles (P : Program) where
  A : List Bool → List Bool → Conf
  R : List Bool → List Bool → Conf
  pass : ∀ L X a, P.Reach (A L (rep a [true] ++ false :: true :: X))
    (A (rep a [false] ++ true :: true :: L) X)
  turn : ∀ L X a, P.Reach₁ (A L (rep a [true] ++ false :: false :: X))
    (R L (rep (a + 2) [true] ++ X))
  use : ∀ L X, P.Reach (R (false :: false :: false :: L) X) (A L (true :: true :: false :: X))
  skip : ∀ L X, P.Reach (R (false :: false :: true :: true :: L) X)
    (R L (false :: true :: true :: false :: X))
  /-- The cells behind the head at the end of the tape. -/
  e : List Bool
  used : ∀ X, P.Reach (R e X) (A e (true :: true :: false :: X))
  blank : ∀ L X, P.Reach (A L X) (A L (X ++ [false]))

namespace Doubles

variable {P : Program} (D : Doubles P)

/-- After `n` returns of the head to the cells `L`, the cells `L'` are left. -/
def Uses : ℕ → List Bool → List Bool → Prop
  | 0, L, L' => L = L'
  | n + 1, L, L' => ∃ M, (∀ X, P.Reach (D.R L X) (D.A M (true :: true :: false :: X))) ∧ Uses n M L'

/-- The cells `Y` in front of the head after `n` turns, starting with `X`. -/
def Turns : ℕ → List Bool → List Bool → Prop
  | 0, X, Y => X = Y
  | n + 1, X, Y => ∃ X' Z, X = true :: X' ∧ (∀ L, P.Reach₁ (D.A L X') (D.R L Z)) ∧ Turns n Z Y

theorem uses_add {m n : ℕ} {L L' : List Bool} (h : D.Uses (m + n) L L') :
    ∃ M, D.Uses m L M ∧ D.Uses n M L' := by
  induction m generalizing L with
  | zero => exact ⟨L, rfl, by rwa [Nat.zero_add] at h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨M, h₁, h₂⟩ := h
    obtain ⟨N, h₃, h₄⟩ := ih h₂
    exact ⟨N, ⟨M, h₁, h₃⟩, h₄⟩

theorem turns_add {m n : ℕ} {X Y : List Bool} (h : D.Turns (m + n) X Y) :
    ∃ Z, D.Turns m X Z ∧ D.Turns n Z Y := by
  induction m generalizing X with
  | zero => exact ⟨X, rfl, by rwa [Nat.zero_add] at h⟩
  | succ m ih =>
    rw [Nat.succ_add] at h
    obtain ⟨X', Z, h₁, h₂, h₃⟩ := h
    obtain ⟨W, h₄, h₅⟩ := ih h₃
    exact ⟨W, ⟨X', Z, h₁, h₂, h₄⟩, h₅⟩

theorem uses_zeros (n j : ℕ) (L : List Bool) :
    D.Uses n (rep (3 * n + j) [false] ++ L) (rep j [false] ++ L) := by
  induction n with
  | zero => rw [Nat.mul_zero, Nat.zero_add]; rfl
  | succ n ih =>
    refine ⟨_, fun X => ?_, ih⟩
    rw [show 3 * (n + 1) + j = 3 * n + j + 3 by omega]
    exact D.use _ X

theorem uses_end (n : ℕ) : D.Uses n D.e D.e := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_, D.used, ih⟩

/-- `k + 1` blocks `0011` in front of the head, without the first two cells, a blank and `X`. -/
def blocks (k : ℕ) (X : List Bool) : List Bool :=
  true :: true :: false :: (rep k [false, true, true, false] ++ X)

theorem turns_blocks (n b : ℕ) (X : List Bool) :
    D.Turns n (rep (b + 1) [true] ++ false :: (rep n [false, true, true, false] ++ X))
      (rep (b + 3 * n + 1) [true] ++ false :: X) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    refine ⟨_, rep (b + 2) [true] ++ true :: true :: false :: (rep n [false, true, true, false] ++
      X), rfl, fun L => D.turn L _ b, ?_⟩
    have := ih (b + 3)
    rw [show b + 3 + 3 * n + 1 = b + 3 * (n + 1) + 1 by omega] at this
    convert this using 1
    tape

theorem turns_blank (n b : ℕ) : D.Turns n (rep (b + 1) [true]) (rep (b + n + 1) [true]) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    refine ⟨rep b [true], rep (b + 2) [true], rfl, fun L => ?_, ?_⟩
    · have h := (D.blank L (rep b [true])).trans (D.blank L _)
      have h' := D.turn L [] b
      rw [List.append_assoc] at h
      rw [List.append_nil] at h'
      exact h.trans₁ h'
    · have := ih (b + 1)
      rwa [show b + 1 + n + 1 = b + (n + 1) + 1 by omega] at this

theorem skips (n : ℕ) (L X : List Bool) :
    P.Reach (D.R (rep n [false, false, true, true] ++ L) X)
      (D.R L (rep n [false, true, true, false] ++ X)) := by
  induction n generalizing X with
  | zero => exact .refl _
  | succ n ih =>
    refine (D.skip _ X).trans ((ih _).trans ?_)
    rw [rep_succ, List.append_assoc, ← rep_append]
    exact .refl _

/-- The four statements for `k + 1` blocks. -/
structure Step (k : ℕ) : Prop where
  /-- All blocks are passed. -/
  across : ∀ L L' X Y, D.Uses k L L' → D.Turns k X (true :: Y) →
    P.Reach (D.A L (blocks k X)) (D.A (rep (2 * k + 1) [false, false, true, true] ++ L') Y)
  /-- Half of the blocks become a block of ones. -/
  split : ∀ L L' X, D.Uses (k + 1) L L' → P.Reach (D.A L (blocks (2 * k + 1) X))
    (D.A L' (blocks k (rep (3 * k + 6) [true] ++ false :: (rep k [false, true, true, false] ++ X))))
  /-- One block becomes `k + 1` blocks. -/
  grow : ∀ L L' X Y, D.Uses k L L' → D.Turns k X Y →
    P.Reach (D.A L (blocks 0 X)) (D.A L' (blocks k Y))

theorem Step.double {D : Doubles P} {k : ℕ} (h : D.Step k) {L L' X Y : List Bool}
    (hL : D.Uses (k + 1) L L') (hX : D.Turns (k + 1) X Y) :
    P.Reach₁ (D.A L (blocks k X)) (D.A L' (blocks (2 * k + 1) Y)) := by
  obtain ⟨M, hM, _, hN, rfl⟩ := D.uses_add hL
  obtain ⟨_, hZ, X', _, rfl, hW, rfl⟩ := D.turns_add hX
  exact (h.across L M X X' hM hZ).trans₁ ((hW _).trans ((D.skips _ _ _).trans (hN _)))

theorem step (i : ℕ) : D.Step (2 ^ i - 1) := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rintro L _ X Y rfl hX
      obtain rfl : X = true :: Y := hX
      exact D.pass L Y 2
    · rintro L L' X ⟨M, hM, rfl⟩
      exact (D.turn L (true :: true :: false :: X) 2).reach.trans (hM _)
    · rintro L _ X _ rfl rfl
      exact .refl _
  | succ i h =>
    have hk : 2 ^ (i + 1) - 1 = 2 * (2 ^ i - 1) + 1 := by
      have := Nat.one_le_two_pow (n := i)
      rw [pow_succ]
      omega
    rw [hk]
    generalize 2 ^ i - 1 = k at h
    refine ⟨fun L L' X Y hL hX => ?_, fun L L' X hL => ?_, fun L L' X Y hL hX => ?_⟩
    · rw [show 2 * k + 1 = k + 1 + k by omega] at hL
      rw [show 2 * k + 1 = 1 + (k + k) by omega] at hX
      obtain ⟨M, hL₁, hL₂⟩ := D.uses_add hL
      obtain ⟨_, ⟨X', X₁, rfl, hX', rfl⟩, hX⟩ := D.turns_add hX
      obtain ⟨X₂, hX₁, hX₂⟩ := D.turns_add hX
      have s₁ := h.split L M (true :: X') hL₁
      have t₂ := D.turns_blocks k (3 * k + 5) (true :: X')
      rw [show 3 * k + 5 + 3 * k + 1 = 6 * k + 5 + 1 by omega] at t₂
      have s₂ := h.across M L' _ (rep (6 * k + 5) [true] ++ false :: true :: X') hL₂ t₂
      generalize hc : rep (2 * k + 1) [false, false, true, true] ++ L' = c at s₂
      have s₃ := D.pass c X' (6 * k + 5)
      have s₄ := D.use (rep (6 * k + 2) [false] ++ true :: true :: c) X₁
      have u₁ := D.uses_zeros k (3 * k + 2) (true :: true :: c)
      rw [show 3 * k + (3 * k + 2) = 6 * k + 2 by omega] at u₁
      have s₅ := h.grow _ _ X₁ X₂ u₁ hX₁
      have s₆ := h.across _ _ X₂ Y (D.uses_zeros k 2 (true :: true :: c)) hX₂
      have e : rep (2 * k + 1) [false, false, true, true] ++ (rep 2 [false] ++ true :: true :: c) =
          rep (2 * (2 * k + 1) + 1) [false, false, true, true] ++ L' := by
        rw [← hc, show 2 * (2 * k + 1) + 1 = 2 * k + 1 + (1 + (2 * k + 1)) by omega,
          rep_add (2 * k + 1), rep_add 1]
        rfl
      rw [e] at s₆
      exact s₁.trans (s₂.trans (s₃.trans ((hX' _).reach.trans (s₄.trans (s₅.trans s₆)))))
    · rw [show 2 * k + 1 + 1 = k + 1 + (k + 1) by omega] at hL
      obtain ⟨M, hL₁, hL₂⟩ := D.uses_add hL
      have s₁ := h.split L M (rep (2 * k + 2) [false, true, true, false] ++ X) hL₁
      have t := D.turns_blocks (k + 1) (3 * k + 5) (rep (2 * k + 1) [false, true, true, false] ++ X)
      have s₂ := (h.double hL₂ t).reach
      have e₁ : blocks (2 * k + 1) (rep (2 * k + 2) [false, true, true, false] ++ X) =
          blocks (2 * (2 * k + 1) + 1) X := by
        rw [blocks, blocks, ← rep_add,
          show 2 * (2 * k + 1) + 1 = 2 * k + 1 + (2 * k + 2) by omega]
      have e₂ : rep k [false, true, true, false] ++ (rep (2 * k + 2) [false, true, true, false] ++
          X) = rep (k + 1) [false, true, true, false] ++
            (rep (2 * k + 1) [false, true, true, false] ++ X) := by
        rw [← rep_add, ← rep_add, show k + (2 * k + 2) = k + 1 + (2 * k + 1) by omega]
      rw [e₁, e₂] at s₁
      rw [show 3 * k + 5 + 3 * (k + 1) + 1 = 3 * (2 * k + 1) + 6 by omega] at s₂
      exact s₁.trans s₂
    · rw [show 2 * k + 1 = k + (k + 1) by omega] at hL hX
      obtain ⟨M, hL₁, hL₂⟩ := D.uses_add hL
      obtain ⟨Z, hX₁, hX₂⟩ := D.turns_add hX
      exact (h.grow L M X Z hL₁ hX₁).trans (h.double hL₂ hX₂).reach

/-- The configurations at the start of each round. -/
def start (c i : ℕ) : Conf := D.A D.e (blocks (2 ^ i - 1) (rep (2 ^ i + c + 1) [true]))

theorem never_halts (c : ℕ) {q₀ : Fin 5} (h : P.Reach ⟨[], q₀, []⟩ (D.start c 0)) {M : Machine 5}
    (hM : P.Fits M) : ¬ HaltsIn M q₀ := by
  refine hM.not_halts_of_chain (D.start c) h fun n => ?_
  have h₁ := Nat.one_le_two_pow (n := n)
  have h₂ := (D.step n).double (D.uses_end _) (D.turns_blank _ (2 ^ n + c))
  rw [show 2 ^ n + c + (2 ^ n - 1 + 1) + 1 = 2 ^ (n + 1) + c + 1 by rw [pow_succ]; omega,
    show 2 * (2 ^ n - 1) + 1 = 2 ^ (n + 1) - 1 by rw [pow_succ]; omega] at h₂
  exact h₂

end Doubles

theorem map_rep (f : Bool → Bool) (n : ℕ) (a : Bool) (l : List Bool) :
    (rep n [a] ++ l).map f = rep n [f a] ++ l.map f := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (f a :: ·) ih

/-- `1RB1RA_1LC0LC_0LE0RD_0RA1LB_1LD---` -/
def doubler : Program := Ten.at ⟨some (true, true, 1), some (true, true, 0),
  some (true, false, 2), some (false, false, 2), some (false, false, 4), some (false, true, 3),
  some (false, true, 0), some (true, false, 1), some (true, false, 3), none⟩

/-- The machine follows the rules. -/
def doubles : Doubles doubler where
  A L X := ⟨L.map not, 2, true :: false :: X⟩
  R L X := back (L.map not) 3 (true :: false :: X)
  pass L X a := by
    have h : doubler.Reach
        ⟨false :: false :: L.map not, 0, rep a [true] ++ false :: true :: X⟩
        ⟨rep a [true] ++ false :: false :: L.map not, 0, false :: true :: X⟩ :=
      Reach.right (fun _ _ => .of 1 rfl) _ _ _
    rw [map_rep]
    exact (Reach.of 2 rfl).trans (h.trans (.of 2 rfl))
  turn L X a := by
    have h : doubler.Reach
        ⟨false :: false :: L.map not, 0, rep a [true] ++ false :: false :: X⟩
        ⟨rep a [true] ++ false :: false :: L.map not, 0, false :: false :: X⟩ :=
      Reach.right (fun _ _ => .of 1 rfl) _ _ _
    have h' : doubler.Reach
        ⟨rep a [true] ++ false :: false :: L.map not, 2, true :: true :: X⟩
        ⟨false :: false :: L.map not, 2, true :: true :: (rep a [true] ++ X)⟩ :=
      Reach.left (s := [true, true]) (fun _ _ => .of 3 rfl) _ _ _
    exact (Reach₁.of 1 rfl).trans (h.trans ((Reach.of 2 rfl).trans (h'.trans (.of 5 rfl))))
  use L X := .of 2 rfl
  skip L X := .of 4 rfl
  e := [false]
  used X := (Reach.of 8 rfl).trans (.blank' [true] _ _)
  blank L X := .unblank _ (true :: false :: X) _

theorem not_halts_doubler {M : Machine 5} (hM : doubler.Fits M) :
    ¬ HaltsIn M 0 ∧ ¬ HaltsIn M 1 ∧ ¬ HaltsIn M 4 :=
  ⟨doubles.never_halts 1 ((Reach.of 32 rfl).trans (.blank' [true] _ _)) hM,
    doubles.never_halts 0 ((Reach.of 24 rfl).trans (.blank' [true] _ _)) hM,
    doubles.never_halts 2 ((Reach.of 42 rfl).trans (.blank' [true] _ _)) hM⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
