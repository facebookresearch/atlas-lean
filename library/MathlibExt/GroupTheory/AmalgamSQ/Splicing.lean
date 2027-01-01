/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.UniqueMatches

/-!
# Splicing translates of a rigid periodic path

Insert an exceptional turn just before the beginning of each run. The change
of translate takes place at a single step. Three local distance checks prevent
backtracking, and two inequalities detect the change from either direction.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {L : ℤ} {e : Bool}

/-- A rigid periodic line with a specified translation. -/
structure Model (T : Tree V) (G : Type*) [Group G] [MulAction G V] (L : ℤ) where
  /-- Isometric action. -/
  iso : T.Isometric G
  /-- The repeating path. -/
  path : ℤ → V
  /-- The path is parametrized by integer distance. -/
  line : Line T path
  /-- A translation through one base period. -/
  move : G
  /-- The shift on the path. -/
  shift : Shifts path move L
  /-- Rigidity of every two periods. -/
  rigid : RigidPeriod G L path

namespace Model

variable (D : Model T G L)

/-- Replacing the part of a path from zero onwards by its translate is locally
geodesic and visibly changes each side of the joining step. -/
structure Break (t : G) : Prop where
  /-- The joining step has length one. -/
  step : T.dist (D.path (-1)) (t • D.path 0) = 1
  /-- No backtracking on the incoming side. -/
  left : T.dist (D.path (-2)) (t • D.path 0) = 2
  /-- No backtracking on the outgoing side. -/
  right : T.dist (D.path (-1)) (t • D.path 1) = 2
  /-- The forward continuation changes. -/
  change : t • D.path 0 ≠ D.path 0
  /-- The backward continuation changes. -/
  back : t • D.path (-1) ≠ D.path (-1)

/-- A periodic sequence of changes of translate. -/
structure Pattern (D : Model T G L) (e : Bool) where
  /-- Spacing between the changes. -/
  gap : Spacing L e
  /-- The change after each run. -/
  turn : ℤ → G
  /-- Each change makes a genuine break. -/
  valid : ∀ i, D.Break (turn i)
  /-- The changes themselves repeat every 64 runs. -/
  repeat_turn : ∀ i, turn (i + 64) = turn i

namespace Pattern

variable {D} (P : D.Pattern e)

/-- The group increment from the start of one run to the start of the next. -/
def inc (P : D.Pattern e) (i : ℤ) : G := D.move ^ copies e i * P.turn i

/-- The translates at the start of each run. -/
structure Frame (P : D.Pattern e) where
  /-- Accumulated increments. -/
  g : ℤ → G
  /-- The initial translate is trivial. -/
  zero : g 0 = 1
  /-- Transition to the next run. -/
  step : ∀ i, g (i + 1) = g i * P.inc i

theorem frame_exists (P : D.Pattern e) : Nonempty P.Frame := by
  obtain ⟨g, h, hs⟩ := exists_steps (fun i => Equiv.mulRight (P.inc i)) 1
  exact ⟨g, h, hs⟩

namespace Frame

variable {P} (F : P.Frame)

theorem period (i : ℤ) : F.g (i + 64) = F.g 64 * F.g i := by
  have he (j : ℤ) : P.inc (j + 64) = P.inc j := by rw [inc, copies_period, P.repeat_turn, inc]
  induction i using Int.inductionOn' (b := 0) with
  | zero => simp [F.zero]
  | succ i _ ih =>
    rw [show i + 1 + 64 = i + 64 + 1 by omega, F.step, he, ih, F.step, mul_assoc]
  | pred i _ ih =>
    apply mul_right_cancel (b := P.inc (i - 1))
    rw [mul_assoc, ← F.step, sub_add_cancel, ← he, ← F.step,
      show i - 1 + 64 + 1 = i + 64 by omega, ih]

/-- The full path at a parameter `k`, read in the unique run containing `k`. -/
noncomputable def path (F : P.Frame) (k : ℤ) : V :=
  let i := (P.gap.locate k).choose
  F.g i • D.path (k - P.gap.start i)

theorem at_run {i k : ℤ} (ha : P.gap.start i ≤ k) (hb : k < P.gap.start (i + 1)) :
    F.path k = F.g i • D.path (k - P.gap.start i) := by
  obtain ⟨hl, hu⟩ := (P.gap.locate k).choose_spec
  unfold path
  rw [P.gap.unique hl hu ha hb]

theorem shift : Shifts F.path (F.g 64) (P.gap.start 64) := by
  intro k
  obtain ⟨i, hi, hi'⟩ := P.gap.locate k
  rw [F.at_run hi hi', F.at_run (i := i + 64) (by rw [P.gap.period]; omega)
    (by rw [show i + 64 + 1 = i + 1 + 64 by omega, P.gap.period]; omega)]
  rw [F.period, P.gap.period, mul_smul, add_sub_add_right_eq_sub]

private theorem at_left (i k : ℤ) :
    F.g i • D.path (k - P.gap.start i) =
      (F.g i * D.move ^ copies e i) • D.path (k - P.gap.start (i + 1)) := by
  rw [mul_smul, D.shift.power, P.gap.step]
  congr 2
  omega

private theorem left_tip (i : ℤ) (j : ℤ) (h : -2 ≤ j) (h' : j < 0) :
    F.path (P.gap.start (i + 1) + j) = (F.g i * D.move ^ copies e i) • D.path j := by
  have := P.gap.bounds i
  have := P.gap.pos
  rw [F.at_run (i := i) (by omega) (by omega), F.at_left i _, add_sub_cancel_left]

private theorem right_tip (i : ℤ) (j : ℤ) (h : 0 ≤ j) (h' : j ≤ 1) :
    F.path (P.gap.start (i + 1) + j) =
      (F.g i * D.move ^ copies e i) • P.turn i • D.path j := by
  have := P.gap.bounds (i + 1)
  have := P.gap.pos
  rw [F.at_run (i := i + 1) (by omega) (by omega), add_sub_cancel_left, F.step, inc,
    ← mul_assoc, mul_smul]

private theorem local_dist (k j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ 2) :
    T.dist (F.path k) (F.path (k + j)) = j.toNat := by
  obtain ⟨i, hi, hi'⟩ := P.gap.locate k
  by_cases h : k + j < P.gap.start (i + 1)
  · rw [F.at_run hi hi', F.at_run (i := i) (by omega) h, D.iso, D.line.dist]
    omega
  have hl := F.left_tip i (k - P.gap.start (i + 1)) (by omega) (by omega)
  have hr := F.right_tip i (k + j - P.gap.start (i + 1)) (by omega) (by omega)
  rw [add_sub_cancel] at hl hr
  rw [hl, hr, D.iso]
  rcases show j = 1 ∨ j = 2 by omega with rfl | rfl
  · rw [show k - P.gap.start (i + 1) = -1 by omega,
      show k + 1 - P.gap.start (i + 1) = 0 by omega]
    exact (P.valid i).step
  · by_cases he : k + 2 = P.gap.start (i + 1)
    · rw [show k - P.gap.start (i + 1) = -2 by omega,
        show k + 2 - P.gap.start (i + 1) = 0 by omega]
      exact (P.valid i).left
    · rw [show k - P.gap.start (i + 1) = -1 by omega,
        show k + 2 - P.gap.start (i + 1) = 1 by omega]
      exact (P.valid i).right

theorem line : Line T F.path :=
  Line.of_local (fun k => F.local_dist k 1 le_rfl (by decide))
    (fun k => F.local_dist k 2 (by decide) le_rfl)

theorem run (i : ℤ) : Run G L F.path (P.gap.start i) (P.gap.start (i + 1)) := by
  have ht : RigidPeriod G L (fun k => F.g i • D.path (k - P.gap.start i)) := by
    simpa only [coord, Bool.false_eq_true, ↓reduceIte, sub_eq_add_neg, add_comm] using
      (D.rigid.reparam false (-P.gap.start i)).smul (F.g i)
  refine ⟨_, ht, fun _ => F.at_run, ?_, ?_⟩
  · have hl := F.left_tip (i - 1) (-1) (by decide) (by decide)
    rw [sub_add_cancel] at hl
    have he := F.step (i - 1)
    rw [sub_add_cancel, inc, ← mul_assoc] at he
    rw [sub_eq_add_neg (P.gap.start i) 1, hl, add_sub_cancel_left, he,
      mul_smul _ (P.turn (i - 1))]
    intro h
    exact (P.valid (i - 1)).back (smul_left_cancel _ h.symm)
  · have hr := F.right_tip i 0 le_rfl (by decide)
    rw [add_zero] at hr
    rw [hr, F.at_left i _, sub_self]
    exact fun h => (P.valid i).change (smul_left_cancel _ h)

/-- The spliced line with its period translation given by the first 64 increments. -/
noncomputable def coded (F : P.Frame) : CodedLine T G L e :=
  ⟨P.gap, F.path, F.line, F.g 64, F.shift, F.run⟩

end Frame
end Pattern
end Model
end MathlibExt.GroupTheory.AmalgamSQ
