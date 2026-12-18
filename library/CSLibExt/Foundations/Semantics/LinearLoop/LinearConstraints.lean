/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Lattice.Indexed

/-!
# Linear-constraint loops

A path consists of a rational linear guard on the current state and rational linear constraints
on the pair of current and next states. The condition polyhedron uses only the guard; the
transition polyhedron stacks the guard, padded with zero columns for the next state, above the
update constraints. A finite list of paths allows a step when at least one path allows it. A
singleton list gives a single-path loop. Over the integers both states are embedded coordinatewise
in the rationals, so the same polyhedra select only their integer points.

All inequalities are non-strict and componentwise. Empty blocks of inequalities are vacuous
(equivalent to padding with a tautological row), and an empty list has no transitions. No
determinism or affine assignment is assumed.

## References

* Amir M. Ben-Amram and Samir Genaim, *Ranking Functions for Linear-Constraint Loops*,
  Journal of the ACM 61(4), Article 26, 2014, §2.2, equations (4) and (6).
  https://doi.org/10.1145/2629488
-/

@[expose] public section

namespace Cslib.Semantics.LinearLoop

open scoped Matrix

/-- **A single linear-constraint path.** Over `n` variables, the data are a rational guard
`B x ≤ b` and a rational update `A (x, x') ≤ c`. The guard sees only the current state `x`;
the update's columns are indexed by `Fin n ⊕ Fin n`, current coordinates first and next
coordinates second. Each matrix has its own finite number of rows, possibly zero (no constraint).
This is the data of Ben-Amram and Genaim, §2.2, equation (4), allowing empty row blocks. -/
structure LinearConstraintPath (n : ℕ) where
  guardRows : ℕ
  updateRows : ℕ
  B : Matrix (Fin guardRows) (Fin n) ℚ
  b : Fin guardRows → ℚ
  A : Matrix (Fin updateRows) (Fin n ⊕ Fin n) ℚ
  c : Fin updateRows → ℚ

namespace LinearConstraintPath

variable {n : ℕ}

/-- **Condition polyhedron.** The rational states satisfying `B x ≤ b` componentwise.
With no guard rows, every rational state belongs. See Ben-Amram and Genaim, §2.2. -/
def conditionPolyhedron (P : LinearConstraintPath n) : Set (Fin n → ℚ) :=
  {x | P.B *ᵥ x ≤ P.b}

/-- **Transition polyhedron.** The rational vectors `z = (x, x')` satisfying the componentwise
inequalities with `(B 0)` stacked above `A` and `b` stacked above `c`. Thus an empty guard
or update block imposes no inequalities of its own. See Ben-Amram and Genaim, §2.2,
the block system following equation (5). -/
def transitionPolyhedron (P : LinearConstraintPath n) : Set (Fin n ⊕ Fin n → ℚ) :=
  {z | Matrix.fromRows (Matrix.fromCols P.B 0) P.A *ᵥ z ≤ Sum.elim P.b P.c}

/-- **Condition polyhedron as an intersection.** The condition polyhedron is the intersection
of the rational halfspaces given by the individual guard rows. -/
theorem conditionPolyhedron_eq_iInter (P : LinearConstraintPath n) :
    P.conditionPolyhedron = ⋂ i, {x | P.B i ⬝ᵥ x ≤ P.b i} := by
  ext x
  simp only [conditionPolyhedron, Set.mem_ofPred_eq, Set.mem_iInter]
  rfl

/-- **Membership in the transition polyhedron.** The concatenation of the current state `x`
and the next state `x'` belongs exactly when `x` is in the condition polyhedron and the
concatenation satisfies the componentwise update inequalities. -/
theorem mem_transitionPolyhedron_iff (P : LinearConstraintPath n) (x x' : Fin n → ℚ) :
    Sum.elim x x' ∈ P.transitionPolyhedron ↔
      x ∈ P.conditionPolyhedron ∧ P.A *ᵥ Sum.elim x x' ≤ P.c := by
  simp only [transitionPolyhedron, conditionPolyhedron, Set.mem_ofPred_eq, Matrix.fromRows_mulVec,
    Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec, add_zero]
  constructor
  · intro h
    exact ⟨fun i ↦ h (Sum.inl i), fun i ↦ h (Sum.inr i)⟩
  · rintro ⟨hguard, hupdate⟩ (i | i)
    · exact hguard i
    · exact hupdate i

end LinearConstraintPath

variable {n : ℕ}

/-- **Rational linear-constraint step.** Between two rational states there is a step exactly
when their concatenation belongs to the transition polyhedron of some path in the finite list.
A singleton list gives a single-path step; an empty list gives no steps. See Ben-Amram and
Genaim, §2.2, equations (4) and (6). -/
def RationalStep (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℚ) : Prop :=
  ∃ P ∈ paths, Sum.elim x x' ∈ P.transitionPolyhedron

/-- **Integer linear-constraint step.** Embed both integer states in the rationals coordinatewise
and allow the step exactly when the resulting pair is a rational step. This selects the integer
points of the transition polyhedra, without changing their rational coefficients. A singleton
list gives a single-path step; an empty list gives no steps. See Ben-Amram and Genaim, §2.2. -/
def IntegerStep (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℤ) : Prop :=
  RationalStep paths (fun i ↦ (x i : ℚ)) (fun i ↦ (x' i : ℚ))

/-- **Rational step by guard and update.** A rational step exists exactly when some listed path
has the current state in its condition polyhedron and the pair satisfies that path's update. -/
theorem rationalStep_iff (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℚ) :
    RationalStep paths x x' ↔
      ∃ P ∈ paths, x ∈ P.conditionPolyhedron ∧ P.A *ᵥ Sum.elim x x' ≤ P.c := by
  simp only [RationalStep, LinearConstraintPath.mem_transitionPolyhedron_iff]

/-- **Integer step by guard and update.** An integer step exists exactly when some listed path
has the embedded current state in its condition polyhedron and its update holds on the
concatenation of the embedded current and next states. -/
theorem integerStep_iff (paths : List (LinearConstraintPath n)) (x x' : Fin n → ℤ) :
    IntegerStep paths x x' ↔
      ∃ P ∈ paths, (fun i ↦ (x i : ℚ)) ∈ P.conditionPolyhedron ∧
        P.A *ᵥ Sum.elim (fun i ↦ (x i : ℚ)) (fun i ↦ (x' i : ℚ)) ≤ P.c :=
  rationalStep_iff paths _ _

end Cslib.Semantics.LinearLoop
