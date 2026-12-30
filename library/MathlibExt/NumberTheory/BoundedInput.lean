/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Defs

/-!
# Bounded-universal Diophantine inputs

`BoundedInput.accepts` is the truth predicate for two polynomial bounds and a four-variable
equation. The inputs are lists, so repeated monomials contribute with multiplicity.
-/

@[expose] public section

namespace BoundedInput

/-- A list of integer coefficients and exponent quadruples denotes the sum of the corresponding
monomials in the variables $u,x,y,z$, in that order. The empty list denotes zero. -/
noncomputable def equation (f : List (ℤ × (Fin 4 → ℕ))) : MvPolynomial (Fin 4) ℤ :=
  (f.map fun t => MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm t.2) t.1).sum

/-- Evaluation at an integer tuple $v$ sums $c\prod_i v_i^{e_i}$ over all entries $(c,e)$,
by `map_list_sum`, `MvPolynomial.eval_monomial`, and `Finsupp.prod_fintype`. -/
theorem equation_eval (f : List (ℤ × (Fin 4 → ℕ))) (v : Fin 4 → ℤ) :
    MvPolynomial.eval v (equation f) = (f.map fun t => t.1 * ∏ i, v i ^ t.2 i).sum := by
  rw [equation, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [Function.comp_apply, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  rfl

/-- A polynomial bound in $u$ is the sum of $c u^e$ over the listed pairs $(c,e)$ of an integer
coefficient and a natural exponent. The empty list denotes zero. -/
noncomputable def poly (L : List (ℤ × ℕ)) : Polynomial ℤ :=
  (L.map fun t => Polynomial.monomial t.2 t.1).sum

/-- Evaluation of a bound at an integer sums the values of its terms, by
`Polynomial.eval_listSum` and `Polynomial.eval_monomial`. -/
theorem bound_eval (L : List (ℤ × ℕ)) (u : ℤ) :
    (poly L).eval u = (L.map fun t => t.1 * u ^ t.2).sum := by
  simp only [poly, Polynomial.eval_listSum, List.map_map, Function.comp_def,
    Polynomial.eval_monomial]

variable (L U : List (ℤ × ℕ)) (f : List (ℤ × (Fin 4 → ℕ)))

/-- **Bounded-universal Diophantine inputs.** The lists $L,U$ encode polynomials in $u$ and $f$
encodes a polynomial in $u,x,y,z$, all with integer coefficients and natural exponents. The input
is true if some $u \in \mathbb N$ has the following property: for every $x \in \mathbb N$ with
$L(u) \le x \le U(u)$, there are $y,z \in \mathbb N$ such that $f(u,x,y,z) = 0$.
Here $0 \in \mathbb N$. Both bounds are inclusive and evaluated in $\mathbb Z$. If no natural
$x$ lies in the interval, the condition is vacuous. Only $x$ is bounded, and the witnesses
$y,z$ may depend on $x$.

Source: [W. Gasarch, *Hilbert’s Tenth Problem: Refinements and Variants* (arXiv:2104.07220v1,
§7.1, Notation 7.1, pp. 15–16, polynomial bounds in prior variables)][gasarch2021refinements]
(not read; unverified)

Source: [Z.-W. Sun, *Mixed quantifier prefixes over Diophantine equations with integer variables*
(arXiv:2103.08302v3, §1, p. 1, the natural numbers, and p. 5, the interval starting at zero
and the variable order)][sun2025mixed] (not read; unverified) -/
def accepts : Prop :=
  ∃ u : ℕ, ∀ x : ℕ, (poly L).eval (u : ℤ) ≤ (x : ℤ) → (x : ℤ) ≤ (poly U).eval (u : ℤ) →
    ∃ y z : ℕ, MvPolynomial.eval ![(u : ℤ), x, y, z] (equation f) = 0

/-- The truth predicate uses the closed integer interval `Set.Icc` by `Set.mem_Icc`.
Its universally quantified argument and the two subsequent witnesses are natural numbers. -/
theorem rules :
    accepts L U f ↔ ∃ u : ℕ, ∀ x : ℕ,
      (x : ℤ) ∈ Set.Icc ((poly L).eval (u : ℤ)) ((poly U).eval (u : ℤ)) →
        ∃ y z : ℕ, MvPolynomial.eval ![(u : ℤ), x, y, z] (equation f) = 0 := by
  simp only [accepts, Set.mem_Icc, and_imp]

/-- If at some natural $u$ the upper bound is below the lower bound or negative, the input is
true for every equation. -/
theorem accepts_of_empty (u : ℕ) (h : (poly U).eval (u : ℤ) < (poly L).eval (u : ℤ) ∨
    (poly U).eval (u : ℤ) < 0) : accepts L U f :=
  ⟨u, fun x hL hU => by omega⟩

end BoundedInput
