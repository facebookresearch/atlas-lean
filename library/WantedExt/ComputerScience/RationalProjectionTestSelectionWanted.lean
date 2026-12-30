/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Card

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.RationalProjectionTestSelectionWanted

/-- **Formal tests for rational projection.** The set of formal test tags for eliminating the
variable $x$ from $\phi$ is the disjoint union of the equality tests $e$, one for each term
$e$ with an atom $x = e$ occurring in $\phi$; the right-infinitesimal tests $\ell + \varepsilon$,
one for each term $\ell$ with an atom $\ell < x$ occurring in $\phi$; and the single test
$-\infty$. These tags select branches of the projection; they are not values assigned to $x$. -/
inductive ProjectionTest (Term : Type*) (E L : Finset Term) where
  | eqTest (e : Term) (h : e ∈ E) : ProjectionTest Term E L
  | lowerTest (l : Term) (h : l ∈ L) : ProjectionTest Term E L
  | negInf : ProjectionTest Term E L

/-- **Model-guided test selection for rational projection.** Let $T$ be the first-order theory of
$\mathbb Q$ in the ordered linear-arithmetic language with rational constants and rational scalar
multiplication. Let $\mathbf y$ be a finite tuple of distinct variables, $x$ a variable not in it,
and $\phi(x, \mathbf y)$ a quantifier-free formula in negation normal form with no other free
variables, in which every literal containing $x$ is a positive atom $x = e$, $\ell < x$ or
$x < u$ with $e$, $\ell$, $u$ affine terms in $\mathbf y$ with rational coefficients. Fix a strict
total order on the syntactically distinct such terms. For every model $M$ of $T$ and valuation
$\nu$ of $x$ and $\mathbf y$ satisfying $\phi$ in $M$, the selection is the formal test picked by
the following rule, evaluating atoms and comparing term values in $M$ under $\nu$: if some
equality atom $x = e$ occurring in $\phi$ is true, the equality test $e$ for the least such $e$;
otherwise, if some lower-bound atom $\ell < x$ occurring in $\phi$ is true, the test
$\ell + \varepsilon$ for a true one whose term value is greatest, breaking ties by the least term;
otherwise $-\infty$. The terms occurring in $\phi$ are finitely many. The rule uses the truth of
equality and lower-bound atoms, comparisons of true lower-bound term values, and the fixed
syntactic order.

Source: A. Komuravelli, A. Gurfinkel, and S. Chaki, *SMT-based Model Checking for Recursive
Programs*, CAV (2014), arXiv:1405.4028v2, Section 5, p. 12, test-selection rule following
equation (2). -/
def_wanted rationalProjectionTestSelection
    {Term M : Type*} [LinearOrder Term] [LinearOrder M]
    (E L : Finset Term) (val : Term → M) (x : M) :
    { t : ProjectionTest Term E L //
      ((∃ e ∈ E, x = val e) →
        ∃ e₀ : Term, ∃ h₀ : e₀ ∈ E,
          t = ProjectionTest.eqTest e₀ h₀ ∧ x = val e₀ ∧
          ∀ e ∈ E, x = val e → e₀ ≤ e) ∧
      ((¬ ∃ e ∈ E, x = val e) → (∃ l ∈ L, val l < x) →
        ∃ l₀ : Term, ∃ h₀ : l₀ ∈ L,
          t = ProjectionTest.lowerTest l₀ h₀ ∧ val l₀ < x ∧
          (∀ l ∈ L, val l < x → val l ≤ val l₀) ∧
          (∀ l ∈ L, val l < x → val l = val l₀ → l₀ ≤ l)) ∧
      ((¬ ∃ e ∈ E, x = val e) → (¬ ∃ l ∈ L, val l < x) →
        t = ProjectionTest.negInf) }

end WantedExt.ComputerScience.RationalProjectionTestSelectionWanted
