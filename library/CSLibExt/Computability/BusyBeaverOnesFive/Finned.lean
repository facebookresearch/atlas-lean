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
# Machines that move blocks one unit at a time

In five of the machines that no search decides, a block of cells `1` grows from both sides while a
block of cells `01` is used up; then the block `01` is built again, one unit longer.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted

open Cslib.BusyBeaver Program

/-- The common pattern: `S a b c` has `a` cells `1` behind the head, `b` cells `1` and `c` blocks
`01` in front of it. -/
theorem not_halts_of_blocks {P : Program} (S : ℕ → ℕ → ℕ → Conf) (k n₀ : ℕ)
    (h₀ : P.Reach ⟨[], 0, []⟩ (S 0 (n₀ + k) n₀))
    (h₁ : ∀ a b c, P.Reach (S a (b + 1) (c + 1)) (S (a + 1) (b + 2) c))
    (h₂ : ∀ a, P.Reach₁ (S a (2 * a + k) 0) (S 0 (a + 1 + k) (a + 1)))
    {M : Machine 5} (hM : P.Fits M) : ¬ Halts M := by
  refine hM.not_halts_of_chain (fun n => S 0 (n₀ + n + k) (n₀ + n)) h₀ fun n => ?_
  rw [← Nat.add_assoc n₀ n 1]
  generalize n₀ + n = m
  have key : ∀ j c, P.Reach (S j (j + c + k + j) (c)) (S (j + c) (2 * (j + c) + k) 0) := by
    intro j c
    induction c generalizing j with
    | zero => rw [show j + 0 + k + j = 2 * (j + 0) + k by omega]; exact .refl _
    | succ c ih =>
      have := h₁ j (j + c + k + j) c
      rw [show j + c + k + j + 2 = j + 1 + c + k + (j + 1) by omega] at this
      rw [show j + (c + 1) + k + j = j + c + k + j + 1 by omega,
        show j + (c + 1) = j + 1 + c by omega]
      exact this.trans (ih (j + 1))
  have := key 0 m
  simp only [Nat.zero_add, Nat.add_zero] at this
  exact this.trans₁ (h₂ m)

/-- `1RB1LA_0LC0RE_---1LD_1LA0LC_1RA1RE` -/
def finned₁ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 0),
  some (false, false, 2), some (false, true, 4), none, some (true, false, 3), some (true, false, 0),
  some (false, false, 2), some (true, true, 0), some (true, true, 4)⟩

theorem not_halts_finned₁ {M : Machine 5} (hM : finned₁.Fits M) : ¬ Halts M := by
  have hE : ∀ n l r, finned₁.Reach ⟨l, 4, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 4, r⟩ :=
    Reach.right fun l r => .of 1 rfl
  have hA : ∀ n l r, finned₁.Reach ⟨rep n [true] ++ l, 0, true :: r⟩
      ⟨l, 0, true :: (rep n [true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 1 rfl
  have hA' : ∀ n r, finned₁.Reach ⟨rep n [true], 0, true :: r⟩
      ⟨[], 0, true :: (rep n [true] ++ r)⟩ := fun n r => by simpa using hA n [] r
  have hC : ∀ n l r, finned₁.Reach ⟨rep n [true, true] ++ l, 2, true :: r⟩
      ⟨l, 2, true :: (rep n [false, true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 2 rfl
  refine not_halts_of_blocks (P := finned₁)
    (fun a b c => ⟨rep a [true], 0, false :: (rep b [true] ++ rep c [false, true])⟩) 2 0
    ((Reach.of 4 rfl).trans (.blank [] [false, true, true] 0)) (fun a b c => ?_) (fun a => ?_) hM
  · refine (Reach.of 2 rfl).trans ((hE b _ _).trans ((Reach.of 2 rfl).trans ((hA b _ _).trans
      ((Reach.of 1 rfl).trans ?_))))
    tape
    exact .refl _
  · refine (Reach₁.of 1 rfl).trans ((hE (2 * a + 1) _ []).trans ?_)
    refine (Reach.of 3 (d := ⟨rep (a + 1) [true, true] ++ false :: rep (a + 1) [true], 2,
      [true, false]⟩) (by rw [rep_pair]; rfl)).trans ((hC (a + 1) _ _).trans ?_)
    refine (Reach.of 2 rfl).trans ((hA' a _).trans ((Reach.of 1 rfl).trans ?_))
    have := Reach.blank (P := finned₁) []
      (false :: (rep (a + 1 + 2) [true] ++ rep (a + 1) [false, true])) 0
    tape
    exact this

/-- `1RB1LA_0LC0RE_---1LD_1RA0LC_1RA1RE` -/
def finned₂ : Program := Ten.at ⟨some (true, true, 1), some (true, false, 0),
  some (false, false, 2), some (false, true, 4), none, some (true, false, 3), some (true, true, 0),
  some (false, false, 2), some (true, true, 0), some (true, true, 4)⟩

theorem not_halts_finned₂ {M : Machine 5} (hM : finned₂.Fits M) : ¬ Halts M := by
  have hE : ∀ n l r, finned₂.Reach ⟨l, 4, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 4, r⟩ :=
    Reach.right fun l r => .of 1 rfl
  have hA : ∀ n l r, finned₂.Reach ⟨rep n [true] ++ l, 0, true :: r⟩
      ⟨l, 0, true :: (rep n [true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 1 rfl
  have hA' : ∀ n r, finned₂.Reach ⟨rep n [true], 0, true :: r⟩
      ⟨[], 0, true :: (rep n [true] ++ r)⟩ := fun n r => by simpa using hA n [] r
  have hC : ∀ n l r, finned₂.Reach ⟨rep n [true, true] ++ l, 2, true :: r⟩
      ⟨l, 2, true :: (rep n [false, true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 2 rfl
  refine not_halts_of_blocks (P := finned₂)
    (fun a b c => ⟨rep a [true], 0, false :: (rep b [true] ++ rep c [false, true])⟩) 2 0
    ((Reach.of 6 rfl).trans (.blank [] [false, true, true] 0)) (fun a b c => ?_) (fun a => ?_) hM
  · refine (Reach.of 2 rfl).trans ((hE b _ _).trans ((Reach.of 2 rfl).trans ((hA b _ _).trans
      ((Reach.of 1 rfl).trans ?_))))
    tape
    exact .refl _
  · refine (Reach₁.of 1 rfl).trans ((hE (2 * a + 1) _ []).trans ?_)
    refine (Reach.of 3 (d := ⟨rep (a + 1) [true, true] ++ false :: rep (a + 1) [true], 2,
      [true, false]⟩) (by rw [rep_pair]; rfl)).trans ((hC (a + 1) _ _).trans ?_)
    refine (Reach.of 3 rfl).trans ((hA' (a + 1) _).trans ((Reach.of 1 rfl).trans ?_))
    have := Reach.blank (P := finned₂) []
      (false :: (rep (a + 1 + 2) [true] ++ rep (a + 1) [false, true])) 0
    tape
    exact this

/-- `1RB1RA_1RC1LB_0LD0RA_1RA1LE_---0LD` -/
def finned₃ : Program := Ten.at ⟨some (true, true, 1), some (true, true, 0), some (true, true, 2),
  some (true, false, 1), some (false, false, 3), some (false, true, 0), some (true, true, 0),
  some (true, false, 4), none, some (false, false, 3)⟩

theorem not_halts_finned₃ {M : Machine 5} (hM : finned₃.Fits M) : ¬ Halts M := by
  have hE : ∀ n l r, finned₃.Reach ⟨l, 0, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 0, r⟩ :=
    Reach.right fun l r => .of 1 rfl
  have hA : ∀ n l r, finned₃.Reach ⟨rep n [true] ++ l, 1, true :: r⟩
      ⟨l, 1, true :: (rep n [true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 1 rfl
  have hA' : ∀ n r, finned₃.Reach ⟨rep n [true], 1, true :: r⟩
      ⟨[], 1, true :: (rep n [true] ++ r)⟩ := fun n r => by simpa using hA n [] r
  have hC : ∀ n l r, finned₃.Reach ⟨rep n [true, true] ++ l, 3, true :: r⟩
      ⟨l, 3, true :: (rep n [false, true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 2 rfl
  refine not_halts_of_blocks (P := finned₃)
    (fun a b c => ⟨rep a [true], 1, false :: (rep b [true] ++ rep c [false, true])⟩) 3 0
    ((Reach.of 10 rfl).trans (.blank [] [false, true, true, true] 1)) (fun a b c => ?_)
    (fun a => ?_) hM
  · refine (Reach.of 2 rfl).trans ((hE b _ _).trans ((Reach.of 2 rfl).trans ((hA b _ _).trans
      ((Reach.of 1 rfl).trans ?_))))
    tape
    exact .refl _
  · refine (Reach₁.of 1 rfl).trans ((hE (2 * a + 2) _ []).trans ?_)
    refine (Reach.of 3 (d := ⟨rep (a + 1) [true, true] ++ true :: false :: rep (a + 1) [true], 3,
      [true, false]⟩) (by rw [rep_pair, rep_cons]; rfl)).trans ((hC (a + 1) _ _).trans ?_)
    refine (Reach.of 5 rfl).trans ((hA' (a + 2) _).trans ((Reach.of 1 rfl).trans ?_))
    have := Reach.blank (P := finned₃) []
      (false :: (rep (a + 1 + 3) [true] ++ rep (a + 1) [false, true])) 1
    tape
    exact this

/-- `1RB0LE_1RC1RB_1RD1LC_0LE0RB_---1LA` -/
def finned₄ : Program := Ten.at ⟨some (true, true, 1), some (false, false, 4), some (true, true, 2),
  some (true, true, 1), some (true, true, 3), some (true, false, 2), some (false, false, 4),
  some (false, true, 1), none, some (true, false, 0)⟩

theorem not_halts_finned₄ {M : Machine 5} (hM : finned₄.Fits M) : ¬ Halts M := by
  have hE : ∀ n l r, finned₄.Reach ⟨l, 1, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 1, r⟩ :=
    Reach.right fun l r => .of 1 rfl
  have hA : ∀ n l r, finned₄.Reach ⟨rep n [true] ++ l, 2, true :: r⟩
      ⟨l, 2, true :: (rep n [true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 1 rfl
  have hA' : ∀ n r, finned₄.Reach ⟨rep n [true], 2, true :: r⟩
      ⟨[], 2, true :: (rep n [true] ++ r)⟩ := fun n r => by simpa using hA n [] r
  have hC : ∀ n l r, finned₄.Reach ⟨rep n [true, true] ++ l, 4, true :: r⟩
      ⟨l, 4, true :: (rep n [false, true] ++ r)⟩ := Reach.left (s := [true]) fun l r => .of 2 rfl
  refine not_halts_of_blocks (P := finned₄)
    (fun a b c => ⟨rep a [true], 2, false :: (rep b [true] ++ rep c [false, true])⟩) 4 0
    ((Reach.of 14 rfl).trans (.blank [] [false, true, true, true, true] 2)) (fun a b c => ?_)
    (fun a => ?_) hM
  · refine (Reach.of 2 rfl).trans ((hE b _ _).trans ((Reach.of 2 rfl).trans ((hA b _ _).trans
      ((Reach.of 1 rfl).trans ?_))))
    tape
    exact .refl _
  · refine (Reach₁.of 1 rfl).trans ((hE (2 * a + 3) _ []).trans ?_)
    refine (Reach.of 3 (d := ⟨rep (a + 2) [true, true] ++ false :: rep (a + 1) [true], 4,
      [true, false]⟩) (by rw [rep_pair]; rfl)).trans ((hC (a + 2) _ _).trans ?_)
    refine (Reach.of 5 rfl).trans ((hA' (a + 3) _).trans ((Reach.of 1 rfl).trans ?_))
    have := Reach.blank (P := finned₄) []
      (false :: (rep (a + 1 + 4) [true] ++ rep (a + 1) [false, true])) 2
    tape
    exact this

/-- `1RB1RE_1LC1RB_0RA0LD_1LB1LD_---0RA` -/
def finned₅ : Program := Ten.at ⟨some (true, true, 1), some (true, true, 4), some (true, false, 2),
  some (true, true, 1), some (false, true, 0), some (false, false, 3), some (true, false, 1),
  some (true, false, 3), none, some (false, true, 0)⟩

theorem not_halts_finned₅ {M : Machine 5} (hM : finned₅.Fits M) : ¬ Halts M := by
  have hD : ∀ n l r, finned₅.Reach (back (rep n [true] ++ l) 3 r) (back l 3 (rep n [true] ++ r)) :=
    Reach.back fun l r => .of 1 rfl
  have hB : ∀ n l r, finned₅.Reach ⟨l, 1, rep n [true] ++ r⟩ ⟨rep n [true] ++ l, 1, r⟩ :=
    Reach.right fun l r => .of 1 rfl
  have hB' : ∀ n l, finned₅.Reach ⟨l, 1, rep n [true]⟩ ⟨rep n [true] ++ l, 1, []⟩ :=
    fun n l => by simpa using hB n l []
  have hA : ∀ n l r, finned₅.Reach ⟨l, 0, rep n [true, true] ++ r⟩
      ⟨rep n [false, true] ++ l, 0, r⟩ := Reach.right fun l r => .of 2 rfl
  refine not_halts_of_blocks (P := finned₅)
    (fun a b c => ⟨rep b [true] ++ rep c [false, true], 1, false :: rep a [true]⟩) 1 0
    ((Reach.of 1 rfl).trans (.unblank _ [] 1)) (fun a b c => ?_) (fun a => ?_) hM
  · refine (Reach.of 2 rfl).trans ((hD b _ _).trans ((Reach.of 2 rfl).trans
      ((hB (b + 1) _ _).trans ?_)))
    tape
    exact .refl _
  · refine (Reach₁.of 1 rfl).trans ((hD (2 * a) [] _).trans ((Reach.of 3 rfl).trans ?_))
    have h := hA (a + 1) [false] (false :: rep (a + 1) [true])
    rw [rep_pair] at h
    refine h.trans ((Reach.of 1 rfl).trans ((hB' (a + 1) _).trans
      ((Reach.unblank _ [] 1).trans ?_)))
    have := Reach.blank' (P := finned₅)
      (rep (a + 1 + 1) [true] ++ rep (a + 1) [false, true]) [false] 1
    tape
    exact this

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted
