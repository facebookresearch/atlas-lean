/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace MathlibExt.Algebra.SolvableIdealSubalgebraSumWanted

/-- **The sum of a solvable ideal and a solvable subalgebra is solvable.** Let $k$ be a field,
$\mathfrak g$ a finite-dimensional Lie algebra over $k$, $\mathfrak n$ an ideal of $\mathfrak g$,
and $\mathfrak h$ a Lie subalgebra of $\mathfrak g$. If $\mathfrak n$ and $\mathfrak h$ are
solvable, then their join has underlying set
$\mathfrak h + \mathfrak n = \{y + z : y \in \mathfrak h,\ z \in \mathfrak n\}$ and is solvable.

Source: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (2013),
Chapter I, §3, Proposition 3.4(c), p. 34 (https://www.jmilne.org/math/CourseNotes/LAG.pdf).
The finite-dimensional hypothesis follows the convention at the start of §3;
Proposition 1.14, p. 15, shows that the elementwise sum is a Lie subalgebra. -/
public theorem_wanted solvable_ideal_subalgebra_sum
    (k g : Type*) [Field k] [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
    (n : LieIdeal k g) (h : LieSubalgebra k g)
    (hn : LieAlgebra.IsSolvable n) (hh : LieAlgebra.IsSolvable h) :
    ((h ⊔ n.toLieSubalgebra : LieSubalgebra k g) : Set g) =
        {x | ∃ y ∈ h, ∃ z ∈ n, y + z = x} ∧
      LieAlgebra.IsSolvable (h ⊔ n.toLieSubalgebra : LieSubalgebra k g)

end MathlibExt.Algebra.SolvableIdealSubalgebraSumWanted
