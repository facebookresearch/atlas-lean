/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Complex.BoundedOnComplexLines

@[expose] public section

namespace MathlibExt.Analysis.ComplexLines

/-- **Boundedness on infinitely many complex lines in two variables.** Let
$f:\mathbb C^2\to\mathbb C$ be entire. If there are infinitely many distinct complex lines
through the origin on each of which $f$ is bounded, then $f(x)=f(0)$ for every
$x\in\mathbb C^2$. Each line is the complex span of a nonzero vector, and the bound is allowed
to depend on the line.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §1.2, Exercise 1.2.14(b), p. 26, posed as an exercise)][lebl2026scv]. -/
theorem_wanted eq_at_zero_of_entire_bounded_on_infinitely_many_lines_two
    (f : (Fin 2 → ℂ) → ℂ) (hf : Differentiable ℂ f)
    (h : {L : Submodule ℂ (Fin 2 → ℂ) | IsOriginLine L ∧ BoundedOnLine f L}.Infinite) :
    ∀ x, f x = f 0

end MathlibExt.Analysis.ComplexLines
