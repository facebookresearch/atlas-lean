/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Foundations.Semantics.LinearLoop.TwoPieceTermination

/-!
# Tests for the undecidability of termination from a polyhedral set

* The sets, the property and the code that the theorem writes out, and the undecidability stated
  with names for them.
* A loop that keeps every state `x ≥ 0` forever. It terminates from the integer points of
  `x ≤ -1`, but not from those of `x ≤ 0`. So the answer depends on the inequalities.
* The integers listed for an input with fractions, and the code of an input with no inequalities.
-/

open Cslib.Decidability Cslib.Semantics.LinearLoop
open scoped Matrix

namespace CSLibExtTest.Foundations.Semantics.LinearLoop.TwoPieceTermination

private def starts (L : TwoPieceLoop) {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ)
    (d : Fin m → ℚ) : Set L.State :=
  {x | C *ᵥ (fun k ↦ (x k : ℚ)) ≤ d}

private def Terminates (L : TwoPieceLoop) (S : Set L.State) : Prop :=
  ∀ r, L.InfiniteExecution r → r 0 ∉ S

private def integers (L : TwoPieceLoop) {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ)
    (d : Fin m → ℚ) : List ℤ :=
  L.fields ++ (m : ℤ) :: ((List.finRange m).flatMap (fun j ↦ List.ofFn (C j)) ++
    List.ofFn d).flatMap fun q ↦ [q.num, (q.den : ℤ)]

private def code (L : TwoPieceLoop) {m : ℕ} (C : Matrix (Fin m) (Fin L.n.val) ℚ)
    (d : Fin m → ℚ) : ℕ :=
  Nat.ofDigits 2 (1 :: (integers L C d).flatMap TwoPieceLoop.block).reverse

/-- The undecidability, with names for what the theorem writes out. -/
example : ¬TM2Decidable fun c : ℕ ↦ ∃ (L : TwoPieceLoop) (m : ℕ)
    (C : Matrix (Fin m) (Fin L.n.val) ℚ) (d : Fin m → ℚ),
      code L C d = c ∧ Terminates L (starts L C d) :=
  TwoPieceLoop.not_tm2Decidable_termination_from_polyhedron.1

/-- With no inequalities, every state is allowed as a start. -/
example (L : TwoPieceLoop) (C : Matrix (Fin 0) (Fin L.n.val) ℚ) (d : Fin 0 → ℚ) :
    starts L C d = Set.univ :=
  (TwoPieceLoop.not_tm2Decidable_termination_from_polyhedron.2 L 0 C d).2.2.2 rfl

-- In dimension one, the guard `x ≥ 0` and two updates that keep the state.
private def keep : TwoPieceLoop where
  n := 1
  p := 1
  i := 0
  B := fun _ _ ↦ 1
  b := fun _ ↦ 0
  A₀ := fun _ _ ↦ 1
  A₁ := fun _ _ ↦ 1

-- The inequality `x ≤ e` in dimension one.
private def atMost (e : ℚ) : Set keep.State :=
  starts keep (fun (_ : Fin 1) _ ↦ 1) fun _ ↦ e

private theorem step_keep (x : keep.State) :
    keep.step x = if 0 ≤ x (0 : Fin 1) then some x else none := by
  change Fin 1 → ℤ at x
  have h : (fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x = x := by
    funext j
    simp [Matrix.mulVec, dotProduct, Subsingleton.elim j 0]
  change (if ∀ j : Fin 1, 0 ≤ ((fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x) j then
    some (if x 0 ≤ 0 then (fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x else
      (fun _ _ ↦ 1 : Matrix (Fin 1) (Fin 1) ℤ) *ᵥ x) else none) = _
  simp only [h, Fin.forall_fin_one, ite_self]
  split_ifs <;> rfl

private theorem mem_atMost (e : ℚ) (x : keep.State) :
    x ∈ atMost e ↔ (x (0 : Fin 1) : ℚ) ≤ e := by
  change (∀ _ : Fin 1, ∑ k : Fin 1, (1 : ℚ) * ((x : Fin 1 → ℤ) k : ℚ) ≤ e) ↔ _
  simp

/-- No execution from `x ≤ -1` makes a step, so all of them are finite. -/
example : Terminates keep (atMost (-1)) := by
  intro r hr h
  have h₁ := hr 0
  rw [step_keep] at h₁
  split_ifs at h₁ with h₀
  have h₂ : ((r 0 (0 : Fin 1) : ℤ) : ℚ) ≤ -1 := (mem_atMost _ _).1 h
  have h₃ : (r 0 (0 : Fin 1) : ℤ) ≤ -1 := by exact_mod_cast h₂
  omega

/-- The state `0` satisfies `x ≤ 0` and repeats forever. -/
example : ¬Terminates keep (atMost 0) := fun h ↦
  h (fun _ _ ↦ 0) (fun _ ↦ (step_keep _).trans (ite_eq_left le_rfl)) ((mem_atMost _ _).2 (by simp))

/-- Each fraction is listed in lowest terms, after the loop and the number of inequalities. -/
example : integers keep (fun (_ : Fin 1) _ ↦ mkRat 2 4) (fun _ ↦ mkRat (-2) 3) =
    [1, 1, 1, 1, 0, 1, 1] ++ [1, 1, 2, -2, 3] := by
  decide

-- The leading one precedes the blocks of the eight integers `1, 1, 1, 1, 0, 1, 1` and `0`.
example : code keep (m := 0) (fun j ↦ j.elim0) (fun j ↦ j.elim0) = 5726618964 := by decide

end CSLibExtTest.Foundations.Semantics.LinearLoop.TwoPieceTermination
