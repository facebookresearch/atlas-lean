/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CleanLatticeParallelogramCleanHullIffFib
import Mathlib.Tactic.NormNum

/-!
# Examples of clean and nonclean interior hulls

Both allowed slopes occur at height five. At height four the middle of the vertical
three-point column is a boundary lattice point, but not a vertex.
-/

open MetaMathlibExt

example : let H := convexHull ℝ (interior (stdCleanParallelogram 3 5) ∩ latticePoints)
    frontier H ∩ latticePoints = Set.extremePoints ℝ H :=
  (interiorHull_stdCleanParallelogram_clean_iff_fib (a := 3) (n := 5) (ha := by decide)
    (han := by decide) (hcop := by decide)).2 ⟨5, rfl, Or.inl rfl⟩

example : let H := convexHull ℝ (interior (stdCleanParallelogram 2 5) ∩ latticePoints)
    frontier H ∩ latticePoints = Set.extremePoints ℝ H :=
  (interiorHull_stdCleanParallelogram_clean_iff_fib (a := 2) (n := 5) (ha := by decide)
    (han := by decide) (hcop := by decide)).2 ⟨5, rfl, Or.inr rfl⟩

example : let H := convexHull ℝ (interior (stdCleanParallelogram 1 4) ∩ latticePoints)
    frontier H ∩ latticePoints ≠ Set.extremePoints ℝ H := by
  dsimp only
  intro h
  obtain ⟨k, hk, _⟩ := (interiorHull_stdCleanParallelogram_clean_iff_fib (a := 1) (n := 4)
    (ha := by decide) (han := by decide) (hcop := by decide)).1 h
  by_cases h₅ : 5 ≤ k
  · have hb := Nat.fib_mono h₅
    change 5 ≤ Nat.fib k at hb
    omega
  · have hb := Nat.fib_mono (show k ≤ 4 by omega)
    change Nat.fib k ≤ 3 at hb
    omega
