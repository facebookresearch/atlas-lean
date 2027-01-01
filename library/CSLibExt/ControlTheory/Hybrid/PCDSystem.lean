/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SemilinearInvariantProblem
public import MathlibExt.ControlTheory.Hybrid.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Rational point reachability for piecewise-constant derivative systems

The input uses rational data, but the field acts on real points and a trajectory runs in
real time. The partition specifies the velocity even on its boundaries. Uniqueness of
trajectories is a separate condition, not part of the reachability question.
-/

@[expose] public section

namespace ControlTheory.Hybrid

open Cslib.SemilinearInvariant Set

/-- A linear constraint in dimension `d` with rational coefficients: the dot product of
`normal` with the point must exceed `threshold` if `strict` is true, and otherwise must be
at least `threshold`. -/
structure PCDConstraint (d : ℕ) where
  /-- The coefficients of the linear form. -/
  normal : Fin d → ℚ
  /-- The lower bound on the value of the form. -/
  threshold : ℚ
  /-- Whether equality is excluded. -/
  strict : Bool

variable {d : ℕ}

/-- The real points satisfying every constraint in `cs`, with no restriction for an empty list. -/
def PCDConstraint.region (cs : List (PCDConstraint d)) : Set (Fin d → ℝ) :=
  ⋂ c ∈ cs, (HalfSpace.mk (fun i ↦ (c.normal i : ℝ)) c.threshold c.strict).carrier

/-- A rational piecewise-constant derivative system in dimension `d`. There are finitely many
nonempty regions, and each point of real `d`-space belongs to exactly one of them, even at a
boundary. Each region is cut out by finitely many strict or non-strict rational linear
inequalities and has one rational velocity vector.

Source: [S. N. Krishna and A. Trivedi, *Hybrid Automata for Formal Modeling and Verification
of Cyber-Physical Systems* (§IV-C, p. 15 of arXiv:1503.04928v1)][krishna2013hybrid] for the
partition model. -/
structure PCDSystem (d : ℕ) where
  /-- The number of regions. -/
  count : ℕ
  /-- The linear constraints defining each region. -/
  constraints : Fin count → List (PCDConstraint d)
  /-- The velocity assigned to each region. -/
  velocity : Fin count → Fin d → ℚ
  /-- Each region contains a point. -/
  nonempty : ∀ i, (PCDConstraint.region (constraints i)).Nonempty
  /-- Each real point belongs to exactly one region. -/
  partition : ∀ x, ∃! i, x ∈ PCDConstraint.region (constraints i)

namespace PCDSystem

variable (S : PCDSystem d)

/-- The velocity at `x`, in real coordinates, of the unique region of `S` containing `x`. -/
noncomputable def field (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ (S.velocity (S.partition x).exists.choose j : ℝ)

/-- A trajectory of `S` is continuous on a time interval `I` with least element zero.
At each time in `I` strictly before its stop, the right derivative equals the velocity at
the current point. There is no derivative condition at an included final time.

Source: [E. Asarin, O. Maler and A. Pnueli, *Reachability analysis of dynamical systems having
piecewise-constant derivatives* (§2, Definitions 1–2, pp. 8–9 of the November 10, 1994
version)][asarin1995reachability]. Here the field is total. -/
def IsTrajectory (I : TimeInterval) (ξ : ℝ → Fin d → ℝ) : Prop :=
  IsLeast I.times 0 ∧ ContinuousOn ξ I.times ∧
    ∀ t ∈ I.times, (t : WithTop ℝ) < I.stop → HasDerivWithinAt ξ (S.field (ξ t)) (Ici t) t

/-- `S` is deterministic if trajectories with the same initial point agree on the intersection
of their time intervals. This does not require existence from every point. -/
def IsDeterministic : Prop :=
  ∀ (I J : TimeInterval) (ξ η : ℝ → Fin d → ℝ),
    S.IsTrajectory I ξ → S.IsTrajectory J η → ξ 0 = η 0 → EqOn ξ η (I.times ∩ J.times)

/-- Rational point reachability for a rational PCD system `S` and rational points `x` and `y`:
some trajectory begins at `x` and equals `y` at a time in its interval, possibly zero. A limit
at an excluded endpoint does not count as a visit. No determinism hypothesis is imposed.

Source: [E. Asarin, O. Maler and A. Pnueli, *Reachability analysis of dynamical systems having
piecewise-constant derivatives* (§2, point reachability, pp. 8–9; Corollary 19, p. 37, for
rational endpoints, November 10, 1994 version)][asarin1995reachability]. -/
def RationalPointReachable (x y : Fin d → ℚ) : Prop :=
  ∃ (I : TimeInterval) (ξ : ℝ → Fin d → ℝ), S.IsTrajectory I ξ ∧
    ξ 0 = (fun i ↦ (x i : ℝ)) ∧ ∃ t ∈ I.times, ξ t = (fun i ↦ (y i : ℝ))

end PCDSystem

end ControlTheory.Hybrid
