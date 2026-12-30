/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.GarbageCollection.RecursiveCopying.Basic

/-!
# Descending signed word compaction

This is an original mathematical formalization by Jincheng Guu, aided by Codex.
It models the predecrement move loop and the already adjusted scratch-cell representation.
It preserves explicit overlap direction, RAM bounds, integer bounds and staged-layout premises.
Establishing that recursive collection produces this layout remains a separate obligation.

Motivation: Justine Alexandra Roberts Tunney, Sector Lisp, `lisp.c`, lines 43–48, 162–179,
and 220–241 at the following pinned source (ISC license):
https://github.com/jart/sectorlisp/blob/162c845c1dc3d0ac445951b6ef5af9f660682143/lisp.c
-/
@[expose] public section

/-! Direct word-memory model of the C Eval epilogue.
`move n m A B` performs n repetitions of `M[--A] = M[--B]`.
Integer arithmetic is mathematical; RAM bounds and C int bounds are explicit
separate obligations. In particular, this proof permits overlapping ranges. -/
namespace Cslib.GarbageCollection.RecursiveCopying.WordStaging

/-- Mathematical word memory indexed by signed integer addresses. -/
abbrev Memory := Int → Int

/-- Store one integer word, preserving every other address. -/
def store (m : Memory) (a v : Int) : Memory := fun x => if x = a then v else m x

/-- The resulting word memory and both predecrement frontiers. -/
structure MoveResult where
  memory : Memory
  a : Int
  b : Int

/-- Perform exactly `n` descending writes from the source to the destination frontier. -/
def move : Nat → Memory → Int → Int → MoveResult
  | 0, m, a, b => ⟨m, a, b⟩
  | n + 1, m, a, b => move n (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)

/-- Both frontiers decrease by exactly the number of copied words. -/
theorem move_frontiers (n : Nat) (m : Memory) (a b : Int) :
    (move n m a b).a = a - n ∧ (move n m a b).b = b - n := by
  induction n generalizing m a b with
  | zero => simp [move]
  | succ n ih =>
    have h := ih (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)
    simp only [move]
    constructor <;> omega

/-- Words outside the exact destination interval are unchanged. -/
theorem move_frame (n : Nat) (m : Memory) (a b x : Int)
    (outside : ¬ (a - n ≤ x ∧ x < a)) :
    (move n m a b).memory x = m x := by
  induction n generalizing m a b x with
  | zero => rfl
  | succ n ih =>
    have ne : x ≠ a - 1 := by omega
    have outside' : ¬ ((a - 1) - n ≤ x ∧ x < a - 1) := by omega
    rw [move, ih _ _ _ _ outside']
    simp [store, ne]

/-- The source snapshot is copied correctly even if destination and source
intervals overlap, as long as B ≤ A (the direction used by Sector Lisp). -/
theorem move_word (n : Nat) (m : Memory) (a b : Int) (order : b ≤ a)
    (i : Nat) (hi : i < n) :
    (move n m a b).memory (a - (i + 1 : Nat)) = m (b - (i + 1 : Nat)) := by
  induction n generalizing m a b i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [move, Nat.zero_add, Int.natCast_one]
      rw [move_frame n _ (a - 1) (b - 1) (a - 1) (by omega)]
      simp [store]
    | succ i =>
      have hi' : i < n := by omega
      have eqA : a - (i + 1 + 1 : Nat) = (a - 1) - (i + 1 : Nat) := by omega
      have eqB : b - (i + 1 + 1 : Nat) = (b - 1) - (i + 1 : Nat) := by omega
      have ne : (b - 1) - (i + 1 : Nat) ≠ a - 1 := by omega
      simp only [move, eqA]
      rw [ih _ _ _ (by omega) i hi']
      simp only [store, ite_eq_right ne]
      rw [eqB]

/-- Exact final memory equation for the predecrement loop. -/
def movedSnapshot (n : Nat) (m : Memory) (a b : Int) : Memory := fun x =>
  if a - n ≤ x ∧ x < a then m (x - a + b) else m x

/-- Under `b ≤ a`, descending writes produce the initial-source snapshot on the destination. -/
theorem move_snapshot (n : Nat) (m : Memory) (a b : Int) (order : b ≤ a) :
    (move n m a b).memory = movedSnapshot n m a b := by
  funext x
  by_cases hx : a - n ≤ x ∧ x < a
  · let i := (a - x - 1).toNat
    have hiCast : (i : Int) = a - x - 1 := by
      exact Int.toNat_of_nonneg (by omega)
    have hi : i < n := by omega
    have hA : a - (i + 1 : Nat) = x := by omega
    have hB : b - (i + 1 : Nat) = x - a + b := by omega
    have h := move_word n m a b order i hi
    rw [hA, hB] at h
    simpa only [movedSnapshot, ite_eq_left hx] using h
  · simpa [movedSnapshot, hx] using move_frame n m a b x hx

/-- Operational while-loop relation, with the original `C < B` guard. -/
inductive MoveLoop (c : Int) : Memory → Int → Int → MoveResult → Prop where
  | done (m a b) : b ≤ c → MoveLoop c m a b ⟨m, a, b⟩
  | step {m a b r} : c < b →
      MoveLoop c (store m (a - 1) (m (b - 1))) (a - 1) (b - 1) r →
      MoveLoop c m a b r

/-- The bounded mover executes the while-loop with stopping frontier `b - n`. -/
theorem move_loop (n : Nat) (m : Memory) (a b : Int) :
    MoveLoop (b - n) m a b (move n m a b) := by
  induction n generalizing m a b with
  | zero => exact .done m a b (by omega)
  | succ n ih =>
    apply MoveLoop.step (by omega)
    have hc : b - (n + 1 : Nat) = (b - 1) - n := by omega
    simpa only [move, hc] using ih (store m (a - 1) (m (b - 1))) (a - 1) (b - 1)

/-- Sufficient finite-memory bounds for every load/store in the loop.
Sector Lisp C's M-relative RAM range is [-16384, 16384). -/
theorem move_access_bounds (n : Nat) (a b low high : Int)
    (order : b ≤ a) (lower : low ≤ b - n) (upper : a ≤ high)
    (i : Nat) (hi : i < n) :
    (low ≤ b - (i + 1 : Nat) ∧ b - (i + 1 : Nat) < high) ∧
    (low ≤ a - (i + 1 : Nat) ∧ a - (i + 1 : Nat) < high) := by
  constructor <;> constructor <;> omega

/-- Cell i contributes two words. This exposes car/cdr locations directly. -/
theorem move_pair (n : Nat) (m : Memory) (a b : Int) (order : b ≤ a)
    (i : Nat) (hi : i < n) :
    (move (2 * n) m a b).memory (a - 2 * (i + 1 : Nat)) = m (b - 2 * (i + 1 : Nat)) ∧
    (move (2 * n) m a b).memory (a - 2 * (i + 1 : Nat) + 1) =
      m (b - 2 * (i + 1 : Nat) + 1) := by
  have car := move_word (2 * n) m a b order (2 * i + 1) (by omega)
  have cdr := move_word (2 * n) m a b order (2 * i) (by omega)
  constructor
  · have ha : a - 2 * (i + 1 : Nat) = a - (2 * i + 1 + 1 : Nat) := by omega
    have hb : b - 2 * (i + 1 : Nat) = b - (2 * i + 1 + 1 : Nat) := by omega
    simpa only [ha, hb] using car
  · have ha : a - 2 * (i + 1 : Nat) + 1 = a - (2 * i + 1 : Nat) := by omega
    have hb : b - 2 * (i + 1 : Nat) + 1 = b - (2 * i + 1 : Nat) := by omega
    simpa only [ha, hb] using cdr

end Cslib.GarbageCollection.RecursiveCopying.WordStaging
