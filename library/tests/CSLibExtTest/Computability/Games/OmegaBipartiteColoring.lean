/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Games.OmegaBipartiteColoring
import Mathlib.Data.Finset.Basic

/-!
# The ω bipartite coloring problem: tests

The one-color constraint that allows its color initially and forbids no pattern is a yes-instance,
witnessed by the constant coloring; the two-color constraint that allows no initial color is a
no-instance; and the two-color constraint that allows color `0` initially and forbids the
horizontal patterns `(0, 0)` and `(1, 1)` is a yes-instance, witnessed by the coloring that
alternates along each row. The proofs unfold the definitions only through
`mem_omegaBipartiteColoringProblem_iff` and `ColoringConstraint.isSatisfiedBy_iff`.
-/

set_option autoImplicit false

namespace Cslib.Games

/-- One color, allowed initially, and no forbidden pattern. -/
private def permissive : ColoringConstraint (Fin 1) := ⟨{0}, ∅, ∅, ∅⟩

example : (⟨1, permissive⟩ : Σ k : ℕ, ColoringConstraint (Fin k)) ∈
    omegaBipartiteColoringProblem := by
  rw [mem_omegaBipartiteColoringProblem_iff]
  refine ⟨fun _ _ => 0, ?_⟩
  rw [ColoringConstraint.isSatisfiedBy_iff]
  exact ⟨Finset.mem_singleton_self 0, fun _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _,
    Finset.notMem_empty _⟩⟩

/-- Two colors, no allowed initial color. -/
private def noStart : ColoringConstraint (Fin 2) := ⟨∅, ∅, ∅, ∅⟩

example : (⟨2, noStart⟩ : Σ k : ℕ, ColoringConstraint (Fin k)) ∉
    omegaBipartiteColoringProblem := by
  rw [mem_omegaBipartiteColoringProblem_iff]
  rintro ⟨f, hf⟩
  rw [ColoringConstraint.isSatisfiedBy_iff] at hf
  exact Finset.notMem_empty _ hf.1

/-- Two colors, color `0` allowed initially, and the horizontal patterns `(0, 0)` and `(1, 1)`
forbidden. -/
private def alternateRows : ColoringConstraint (Fin 2) := ⟨{0}, ∅, {(0, 0), (1, 1)}, ∅⟩

/-- The coloring that is `0` at odd `x` and `1` at even `x`, on every row. -/
private def alternating (x _ : ℕ+) : Fin 2 := if (x : ℕ) % 2 = 1 then 0 else 1

example : (⟨2, alternateRows⟩ : Σ k : ℕ, ColoringConstraint (Fin k)) ∈
    omegaBipartiteColoringProblem := by
  rw [mem_omegaBipartiteColoringProblem_iff]
  refine ⟨alternating, ?_⟩
  rw [ColoringConstraint.isSatisfiedBy_iff]
  refine ⟨by decide, fun x y => ⟨Finset.notMem_empty _, ?_, Finset.notMem_empty _⟩⟩
  have hx : ((x + 1 : ℕ+) : ℕ) = (x : ℕ) + 1 := PNat.add_coe x 1
  simp only [alternateRows, alternating, hx, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, not_or]
  constructor <;> split_ifs <;> omega

end Cslib.Games
