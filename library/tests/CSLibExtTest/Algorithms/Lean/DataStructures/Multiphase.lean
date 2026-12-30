/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.Multiphase
import Mathlib.Analysis.Asymptotics.Basic

/-!
# Multiphase problem tests
-/

namespace Cslib.Algorithms.Lean.CellProbe

open scoped NNReal

-- For one-bit sets, store the first set and clear it if the second set is empty.
example : IsMultiphaseSolution (n := 1) (k := 1) (s := 1) (w := 1)
    (fun x y => x 0 && y 0) 1 1 (fun x _ => if x 0 0 then 1 else 0)
    (fun y => if y 0 then .pure () else .write 0 0 (.pure ()))
    (fun _ => .read 0 fun v => .pure (v == 1)) := by
  intro x y
  constructor
  · cases hy : y 0 <;> simp [hy, Program.run]
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    cases hy : y 0 <;> cases hx : x 0 0 <;> simp [hi, hy, hx, Program.run]

-- Even without a query index, an empty batch cannot pay for a write.
example : ¬ IsMultiphaseSolution (n := 0) (k := 0) (s := 1) (w := 1)
    (fun _ _ => false) 1 0 (fun _ _ => 0) (fun _ => .write 0 0 (.pure ()))
    (fun _ => .pure false) := by
  intro h
  have hu := (h (fun _ _ => false) (fun _ => false)).1
  simp [Program.run] at hu

-- Two successive one-probe updates to one cell: the final bit determines the sign.
example : IsKoMultiphaseSolution (n := 2) (m := 1) (s := 1) (w := 1)
    (fun _ y => if y 1 then 1 else -1) 1 (fun _ _ _ => 1) (fun _ _ => 0)
    (fun _ b => .write 0 (if b then 1 else 0) (.pure ()))
    (fun _ => .read 0 fun v => .pure (if v = 1 then 1 else -1)) := by
  intro x y
  cases hy : y 1 <;> simp [show List.finRange 2 = [0, 1] from rfl, hy, Program.run]

-- The same total of two probes is too expensive if both occur on the first bit.
example : ¬ IsKoMultiphaseSolution (n := 2) (m := 1) (s := 1) (w := 1)
    (fun _ _ => 1) 1 (fun _ _ _ => 0) (fun _ _ => 0)
    (fun j _ => if j = 0 then .read 0 fun _ => .read 0 fun _ => .pure () else .pure ())
    (fun _ => .pure 1) := by
  intro h
  have hu := (h (fun _ _ => false) (fun _ => false)).1
  change ((2 : ℕ) : ℝ≥0) ≤ 1 at hu
  simp at hu

-- The query total records the actual run, not a possibly loose upper bound.
example : ¬ IsKoMultiphaseSolution (n := 0) (m := 1) (s := 0) (w := 0)
    (fun _ _ => 1) 0 (fun _ _ _ => 1) (fun _ _ => 0) (fun _ _ => .pure ())
    (fun _ => .pure 1) := by
  intro h
  exact Nat.zero_ne_one ((h (fun _ _ => false) (fun _ => false)).2 0).1

-- Taking the three times to be the budget functions themselves satisfies the bounds.
example {ι : Type*} (L : Filter ι) (n k : ι → ℕ) (τ : ι → ℝ≥0) :
    HasMultiphaseTimeBounds L n k τ (fun j => (n j : ℝ≥0) * k j * τ j)
      (fun j => n j * τ j) τ := by
  simp only [HasMultiphaseTimeBounds, NNReal.coe_mul, NNReal.coe_natCast]
  exact ⟨Asymptotics.isBigO_refl _ _, Asymptotics.isBigO_refl _ _, Asymptotics.isBigO_refl _ _⟩

end Cslib.Algorithms.Lean.CellProbe
