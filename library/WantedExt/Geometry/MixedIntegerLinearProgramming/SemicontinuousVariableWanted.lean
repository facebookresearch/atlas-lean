/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.MixedIntegerLinearProgramming
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A binary formulation for a semicontinuous variable

For real numbers $0 < a \le b$, the statement below says that a real number $x$ lies in
$\{0\} \cup [a, b]$ exactly when some $z \in \{0, 1\}$ satisfies $a z \le x \le b z$, and that the
same set is the set of first coordinates of the feasible points of the two-variable
mixed-integer linear program with these constraints, written in the standard form of
`MathlibExt.Geometry.MixedIntegerLinearProgram`.

## References

* [MOSEK, *Modeling Cookbook*, version 3.4.0][mosek-cookbook-v3-4-0] (not read; unverified)
* [I. R. de Farias Jr., *Semi-Continuous Cuts for Mixed-Integer
  Programming*][defarias2003semicontinuous]
-/

namespace MathlibExt.Geometry.MixedIntegerLinearProgram

/-- **A binary formulation for a semicontinuous variable.** Let $a$ and $b$ be real numbers with
$0 < a \le b$, and write $[a, b]$ for the closed interval of the real numbers $t$ with
$a \le t \le b$. Then the following two statements hold.

1. A real number $x$ lies in $\{0\} \cup [a, b]$ if and only if there is a real number
   $z \in \{0, 1\}$ with $a z \le x$ and $x \le b z$.
2. Let $c = (c_1, c_2)$ be any vector of $\mathbb{R}^2$, and consider the mixed-integer linear
   program that maximizes $c_1 x + c_2 z$ over pairs $(x, z)$ of real numbers subject to the
   constraints $a z - x \le 0$, $x - b z \le 0$, $z \le 1$, $x \ge 0$ and $z \ge 0$, with $z$
   required to be an integer. Its feasible points are the pairs $(x, z)$ that satisfy all of
   these conditions, and their first coordinates $x$ form exactly the set $\{0\} \cup [a, b]$.

Sources:
- [MOSEK, *Modeling Cookbook*, version 3.4.0 (chapter 9, §9.1.2, equation (9.4) and its
  formulation)][mosek-cookbook-v3-4-0] (not read; unverified).
- [I. R. de Farias Jr., *Semi-Continuous Cuts for Mixed-Integer Programming* (§1, p. 2,
  constraints (4) and (5), in the case where the first interval of constraint (2) is the single
  point 0)][defarias2003semicontinuous], for statement 1. -/
public theorem_wanted binary_formulation_semicontinuous_variable {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ b) :
    (∀ x : ℝ, x ∈ ({0} ∪ Set.Icc a b : Set ℝ) ↔
      ∃ z ∈ ({0, 1} : Set ℝ), a * z ≤ x ∧ x ≤ b * z) ∧
    ∀ c : Fin 2 → ℝ,
      (fun v : Fin 2 → ℝ ↦ v 0) ''
          ({ relaxation := { c := c, b := ![0, 0, 1], A := !![-1, a; 1, -b; 0, 1] }
             integralCoordinates := {1} } : MixedIntegerLinearProgram 2 3).feasible =
        {0} ∪ Set.Icc a b

end MathlibExt.Geometry.MixedIntegerLinearProgram
