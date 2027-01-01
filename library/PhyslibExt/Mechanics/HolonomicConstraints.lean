/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Position, velocity and acceleration constraints

## i. Overview

A holonomic constraint without explicit time dependence is given by a $C^2$ map
$g : \mathbb R^n \to \mathbb R^m$ with Jacobian $G(q) = Dg(q)$. For a position $q$, velocity $v$
and acceleration $a$ in $\mathbb R^n$, its three levels are $g(q) = 0$, $G(q) v = 0$ and
$G(q) a + D^2 g(q)[v, v] = 0$, and a position–velocity pair is consistent when it satisfies the
first two. Each predicate takes the $C^2$ hypothesis on $g$ as an argument.

## ii. Key results

* `PositionConstraint`, `VelocityConstraint`, `AccelerationConstraint`: the three levels.
* `IsConsistent`: consistency of a position–velocity pair.

## iii. Table of contents

* A. The three levels of a holonomic constraint
* B. Consistent position–velocity pairs

## iv. References

* [L. R. Petzold and F. A. Potra, *ODAE methods for the numerical solution of Euler-Lagrange
  equations* (§2, p. 399, (2.1b)–(2.3), and p. 400, paragraph after (2.7) on initial position
  and velocity)][petzold1992odae] (not read; unverified)
* [M. Arnold, *DAE aspects of multibody system dynamics* (numbering follows the author's
  preliminary version, Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11,
  (19))][arnold2017dae] (not read; unverified)
-/

@[expose] public section

namespace PhyslibExt.Mechanics.HolonomicConstraints

open MetaMathlibExt
open scoped Matrix

/-! ## A. The three levels of a holonomic constraint -/

/-- **Position constraint.** Let $g : \mathbb R^n \to \mathbb R^m$ be a constraint map with no
explicit time dependence. A position $q \in \mathbb R^n$ satisfies the position level of the
constraint when

$$
g(q) = 0.
$$

Here $\mathbb R^n$ is `Fin n → ℝ`, as for main's `MetaMathlibExt.jacobianMatrix`. The page
assumes $g$ is $C^2$; this is the argument `_hg`, which the formula does not use.

Source: as defined on the repository page `graph/roadmap/Analysis/ordinary-differential-equations/`
`mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/`
`holonomic-constraint-levels.md`, which credits [L. R. Petzold and F. A. Potra, *ODAE methods for
the numerical solution of Euler-Lagrange equations* (§2, p. 399, (2.1b)–(2.3), and p. 400,
paragraph after (2.7) on initial position and velocity)][petzold1992odae] (not read; unverified)
and [M. Arnold, *DAE aspects of multibody system dynamics* (numbering follows the author's
preliminary version, Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11,
(19))][arnold2017dae] (not read; unverified). -/
def PositionConstraint {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) (_hg : ContDiff ℝ 2 g)
    (q : Fin n → ℝ) : Prop :=
  g q = 0

/-- **Velocity constraint.** Let $g : \mathbb R^n \to \mathbb R^m$ be a constraint map with no
explicit time dependence and Jacobian $G(q) = Dg(q)$, the $m \times n$ matrix
`MetaMathlibExt.jacobianMatrix g q`. A velocity $v \in \mathbb R^n$ at the position $q$
satisfies the velocity level of the constraint when

$$
G(q) v = 0.
$$

The page assumes $g$ is $C^2$; this is the argument `_hg`, which the formula does not use.

Source: as defined on the repository page `graph/roadmap/Analysis/ordinary-differential-equations/`
`mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/`
`holonomic-constraint-levels.md`, which credits [L. R. Petzold and F. A. Potra, *ODAE methods for
the numerical solution of Euler-Lagrange equations* (§2, p. 399, (2.1b)–(2.3), and p. 400,
paragraph after (2.7) on initial position and velocity)][petzold1992odae] (not read; unverified)
and [M. Arnold, *DAE aspects of multibody system dynamics* (numbering follows the author's
preliminary version, Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11,
(19))][arnold2017dae] (not read; unverified). -/
def VelocityConstraint {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) (_hg : ContDiff ℝ 2 g)
    (q v : Fin n → ℝ) : Prop :=
  jacobianMatrix g q *ᵥ v = 0

/-- **Acceleration constraint.** Let $g : \mathbb R^n \to \mathbb R^m$ be a constraint map with
no explicit time dependence and Jacobian $G(q) = Dg(q)$, the matrix
`MetaMathlibExt.jacobianMatrix g q`. An acceleration $a \in \mathbb R^n$ at the position $q$ and
velocity $v$ satisfies the acceleration level of the constraint when

$$
G(q) a + D^2 g(q)[v, v] = 0,
$$

where $D^2 g(q)[v, v]$ is the vector obtained by evaluating the second derivative of each
component of $g$ on the pair $(v, v)$: its $i$-th entry is the second Fréchet derivative of
$g_i$ at $q$, applied to $v$ and then to $v$. The page assumes $g$ is $C^2$; this is the
argument `_hg`, which the formula does not use. On that domain the second derivative exists, so
the formula never falls back on the zero value `fderiv` takes at a point of
non-differentiability.

Source: as defined on the repository page `graph/roadmap/Analysis/ordinary-differential-equations/`
`mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/`
`holonomic-constraint-levels.md`, which credits [L. R. Petzold and F. A. Potra, *ODAE methods for
the numerical solution of Euler-Lagrange equations* (§2, p. 399, (2.1b)–(2.3), and p. 400,
paragraph after (2.7) on initial position and velocity)][petzold1992odae] (not read; unverified)
and [M. Arnold, *DAE aspects of multibody system dynamics* (numbering follows the author's
preliminary version, Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11,
(19))][arnold2017dae] (not read; unverified). -/
def AccelerationConstraint {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) (_hg : ContDiff ℝ 2 g)
    (q v a : Fin n → ℝ) : Prop :=
  jacobianMatrix g q *ᵥ a + (fun i => fderiv ℝ (fderiv ℝ fun x => g x i) q v v) = 0

/-! ## B. Consistent position–velocity pairs -/

/-- **Consistent position–velocity pair.** Let $g : \mathbb R^n \to \mathbb R^m$ be a constraint
map with no explicit time dependence. A position–velocity pair $(q, v)$ is consistent if it
satisfies the first two levels of the constraint: $g(q) = 0$ (`PositionConstraint`) and
$G(q) v = 0$ (`VelocityConstraint`). The page assumes $g$ is $C^2$; the argument `hg` records
it and is passed on to both levels.

Source: as defined on the repository page `graph/roadmap/Analysis/ordinary-differential-equations/`
`mechanical-and-engineering-models/holonomically-constrained-mechanical-systems/`
`holonomic-constraint-levels.md`, which credits [L. R. Petzold and F. A. Potra, *ODAE methods for
the numerical solution of Euler-Lagrange equations* (§2, p. 399, (2.1b)–(2.3), and p. 400,
paragraph after (2.7) on initial position and velocity)][petzold1992odae] (not read; unverified)
and [M. Arnold, *DAE aspects of multibody system dynamics* (numbering follows the author's
preliminary version, Halle Report 01 (2016), §2.2, pp. 8–9, (8)–(14), and p. 11,
(19))][arnold2017dae] (not read; unverified). -/
def IsConsistent {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ)) (hg : ContDiff ℝ 2 g)
    (q v : Fin n → ℝ) : Prop :=
  PositionConstraint g hg q ∧ VelocityConstraint g hg q v

end PhyslibExt.Mechanics.HolonomicConstraints
