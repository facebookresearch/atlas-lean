/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinearProgramming

/-!
# Mixed-integer linear programs

A mixed-integer program restricts some coordinates of a standard inequality linear program
to integer values. Its LP relaxation drops exactly those restrictions. The objective and
the linear constraints are the ones already stored in the underlying linear program.

## Reference

* S. P. Bradley, A. C. Hax and T. L. Magnanti, *Applied Mathematical Programming*,
  ch. 9, opening formulation and §9.6. [Chapter 9](https://web.mit.edu/15.053/www/AMP-Chapter-09.pdf).
-/

@[expose] public section

namespace MathlibExt.Geometry

open LinearProgrammingWanted.ConvexGeometry

/-- **Mixed-integer linear program.** A real linear program in standard inequality form with
integrality required on the specified coordinates. The other coordinates remain real.
An empty integral set gives an ordinary LP; selecting every coordinate gives a pure integer LP.
The objective to maximize is `relaxation.objective` in all cases. -/
structure MixedIntegerLinearProgram (m n : ℕ) where
  /-- The underlying LP, with the same objective and linear constraints. -/
  relaxation : LinearProgram m n
  /-- The coordinates that must take integer values. -/
  integralCoordinates : Finset (Fin m)

namespace MixedIntegerLinearProgram

variable {m n : ℕ}

/-- A feasible vector satisfies the LP's constraints, including nonnegativity, and each selected
coordinate is the real cast of an integer. -/
def feasible (p : MixedIntegerLinearProgram m n) : Set (Fin m → ℝ) :=
  {x | x ∈ p.relaxation.feasible ∧ ∀ j ∈ p.integralCoordinates, ∃ z : ℤ, (z : ℝ) = x j}

/-- Feasibility consists of ordinary LP feasibility and integrality on exactly the selected
coordinates, with no integrality restriction on any other coordinate. -/
theorem mem_feasible_iff (p : MixedIntegerLinearProgram m n) {x : Fin m → ℝ} :
    x ∈ p.feasible ↔
      x ∈ p.relaxation.feasible ∧ ∀ j ∈ p.integralCoordinates, ∃ z : ℤ, (z : ℝ) = x j :=
  Iff.rfl

/-- Dropping the integrality requirements can only enlarge the feasible region. -/
theorem feasible_subset_relaxation (p : MixedIntegerLinearProgram m n) :
    p.feasible ⊆ p.relaxation.feasible := fun _ h ↦ (p.mem_feasible_iff.mp h).1

/-- With no selected coordinates, the feasible region is unchanged from the LP relaxation. -/
@[simp] theorem feasible_empty (lp : LinearProgram m n) :
    (⟨lp, ∅⟩ : MixedIntegerLinearProgram m n).feasible = lp.feasible := by
  ext x
  simp [feasible]

/-- If every coordinate is selected, a feasible vector is an LP-feasible real vector that is
obtained by casting an entire integer vector coordinatewise. -/
theorem mem_feasible_univ_iff (lp : LinearProgram m n) {x : Fin m → ℝ} :
    x ∈ (⟨lp, Finset.univ⟩ : MixedIntegerLinearProgram m n).feasible ↔
      x ∈ lp.feasible ∧ ∃ z : Fin m → ℤ, ∀ j, (z j : ℝ) = x j := by
  rw [mem_feasible_iff]
  constructor
  · rintro ⟨hx, hz⟩
    have h : ∀ j : Fin m, ∃ z : ℤ, (z : ℝ) = x j := fun j ↦ hz j (Finset.mem_univ j)
    exact ⟨hx, fun j ↦ Classical.choose (h j), fun j ↦ Classical.choose_spec (h j)⟩
  · rintro ⟨hx, z, hz⟩
    exact ⟨hx, fun j _ ↦ ⟨z j, hz j⟩⟩

end MixedIntegerLinearProgram
end MathlibExt.Geometry
