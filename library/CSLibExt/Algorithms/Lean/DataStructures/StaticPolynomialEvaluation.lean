/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Lagrange

/-!
# The static polynomial evaluation problem

The static polynomial evaluation problem over a finite field $\mathbb{F}$ takes as input a
polynomial $P \in \mathbb{F}[X]$ of degree at most $n$ and answers each query $x \in \mathbb{F}$
with $P(x)$. It is written as a function on input-query pairs, the form of a static data structure
problem that `Cslib.Algorithms.Lean.CellProbe.staticCellProbeStructure` takes. Two inputs that
agree at $n + 1$ distinct points are equal.

## References

* [K. G. Larsen, *Higher Cell Probe Lower Bounds for Evaluating Polynomials*][larsen2012polynomial]
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

open Polynomial

universe u

/-- **Static polynomial evaluation problem.** Let $\mathbb{F}$ be a finite field and $n \ge 1$.
The static polynomial evaluation problem is the static data structure problem whose inputs are the
polynomials $P \in \mathbb{F}[X]$ of degree at most $n$ (the elements of `degreeLE F n`, so the
zero polynomial is an input), whose queries are the elements $x \in \mathbb{F}$, and whose answer
to the query $x$ on the input $P$ is $P(x)$. It is the function
$(P, x) \mapsto P(x)$ from input-query pairs to $\mathbb{F}$, the form `D × Q → A` that
`staticCellProbeStructure` takes. The finiteness of $\mathbb{F}$ and the bound $n \ge 1$ are the
problem's setting; the formula does not use them. The source gives the input by its coefficients
$a_0, \dots, a_n \in \mathbb{F}$, each arbitrary, and does not state the bound $n \ge 1$.

Source: [K. G. Larsen, *Higher Cell Probe Lower Bounds for Evaluating Polynomials*
(§I)][larsen2012polynomial]. -/
noncomputable def staticPolynomialEvaluation (F : Type u) [Field F] [_hF : Finite F] (n : ℕ)
    (_hn : 1 ≤ n) : degreeLE F (n : WithBot ℕ) × F → F :=
  fun input => input.1.1.eval input.2

/-- **Evaluations at $n + 1$ distinct points determine the input.** Let $\mathbb{F}$ be a finite
field and $n \ge 1$, and let $P$ and $P'$ be inputs of the static polynomial evaluation problem,
polynomials over $\mathbb{F}$ of degree at most $n$. If a set $s \subseteq \mathbb{F}$ of exactly
$n + 1$ points satisfies $P(x) = P'(x)$ for every $x \in s$, then $P = P'$.

The proof, derived here, applies Mathlib's `Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq` to
$P - P'$, whose degree is at most $n < n + 1$.

Source: [K. G. Larsen, *Higher Cell Probe Lower Bounds for Evaluating Polynomials*
(§II, discussion after Lemma 1)][larsen2012polynomial], where the fact is recalled
as standard. -/
theorem eq_of_staticPolynomialEvaluation_eq_on (F : Type u) [Field F] [Finite F] (n : ℕ)
    (hn : 1 ≤ n) {P P' : degreeLE F (n : WithBot ℕ)} (s : Finset F) (hs : s.card = n + 1)
    (h : ∀ x ∈ s, staticPolynomialEvaluation F n hn (P, x) =
      staticPolynomialEvaluation F n hn (P', x)) :
    P = P' := by
  apply Subtype.ext
  apply eq_of_degree_sub_lt_of_eval_finset_eq s
  · have hdeg : (P.1 - P'.1).degree ≤ n :=
      mem_degreeLE.1 ((degreeLE F (n : WithBot ℕ)).sub_mem P.2 P'.2)
    refine lt_of_le_of_lt hdeg ?_
    rw [hs]
    exact_mod_cast Nat.lt_succ_self n
  · exact h

end Cslib.Algorithms.Lean.CellProbe
