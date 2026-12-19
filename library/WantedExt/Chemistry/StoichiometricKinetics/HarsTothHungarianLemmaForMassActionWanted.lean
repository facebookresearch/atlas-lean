/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Hárs–Tóth Hungarian lemma characterizing mass-action polynomial ODEs

A polynomial vector field $P = (P_1, \dots, P_n)$ on the nonnegative orthant is the mass-action
vector field of some reaction network exactly when, for every $i$, every monomial with a
negative coefficient in $P_i$ contains the variable $x_i$ (no negative cross-effects).

Here a reaction network on species $X_1, \dots, X_n$ is a finite set $R$ of reactions
$y \to y'$, each a pair of complexes $y \ne y'$ in $\mathbb N^n$ that occurs at most once, with
a rate constant $\kappa_{y \to y'} > 0$ for each reaction. Its mass-action vector field is

$$f(x) = \sum_{(y \to y') \in R} \kappa_{y \to y'}\, x^{y}\, (y' - y), \qquad
  x^{y} = \prod_{j=1}^{n} x_j^{y_j},$$

with $0^0 = 1$, and $P$ is mass-action realizable when $P(x) = f(x)$ for every
$x \in [0, \infty)^n$ for some reaction network. The statements also hold, trivially, for
$n = 0$.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6 and Lemma 1 (the
Hungarian lemma), which credit the lemma to V. Hárs and J. Tóth, *On the inverse problem of reaction
kinetics*, in: Qualitative Theory of Differential Equations (Szeged, 1979), Colloquia Mathematica
Societatis János Bolyai 30, North-Holland, Amsterdam, 1981, 363–379 (not read; unverified).
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Domains.Biology.Dynamics.ComplexDetailedBalance

/-- **The Hungarian lemma.** Let $P = (P_1, \dots, P_n)$ be polynomials with real coefficients
in $x_1, \dots, x_n$. Then $P$ is mass-action realizable, that is, there are a finite set $R$ of
reactions $y \to y'$ with $y \ne y'$ in $\mathbb N^n$ and rate constants
$\kappa_{y \to y'} > 0$ such that for every $x \in [0, \infty)^n$ and every $i$

$$P_i(x) = \sum_{(y \to y') \in R} \kappa_{y \to y'}\, x^{y}\, (y'_i - y_i), \qquad
  x^{y} = \prod_{j} x_j^{y_j} \ (0^0 = 1),$$

if and only if, for every $i$ and every exponent $\alpha \in \mathbb N^n$ whose coefficient in
$P_i$ is negative, $\alpha_i \ge 1$.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6 and Lemma 1 (the
Hungarian lemma), which credit the lemma to V. Hárs and J. Tóth, *On the inverse problem of reaction
kinetics*, in: Qualitative Theory of Differential Equations (Szeged, 1979), Colloquia Mathematica
Societatis János Bolyai 30, North-Holland, Amsterdam, 1981, 363–379 (not read; unverified). The
source writes the equations for positive concentrations. -/
public theorem_wanted harsToth_massActionRealizable_iff {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    (∃ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x (P i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ))) ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i

/-- **The substitution form of the no-negative-cross-effect condition.** For polynomials
$P_1, \dots, P_n$ with real coefficients in $x_1, \dots, x_n$, the following are equivalent:
for every $i$, every exponent $\alpha \in \mathbb N^n$ whose coefficient in $P_i$ is negative
has $\alpha_i \ge 1$; and for every $i$, the polynomial
$P_i(x_1, \dots, x_{i-1}, 0, x_{i+1}, \dots, x_n)$, obtained from $P_i$ by substituting $0$ for
$x_i$, has only nonnegative coefficients.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Definition 6, which states the
first form of the condition. The source does not state the substitution form. -/
public theorem_wanted harsToth_noNegativeCrossEffect_iff_substitution {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    (∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i) ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ),
        0 ≤ (MvPolynomial.aeval
          (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0)
          (P i)).coeff α

/-- **The zero vector field is mass-action realizable.** For every $n$, there are a finite set
$R$ of reactions $y \to y'$ with $y \ne y'$ in $\mathbb N^n$ and rate constants
$\kappa_{y \to y'} > 0$ whose mass-action vector field
$\sum_{(y \to y') \in R} \kappa_{y \to y'}\, x^{y}\, (y' - y)$ vanishes at every
$x \in [0, \infty)^n$; the empty network is one.

Source: G. Craciun, M. D. Johnston, G. Szederkényi, E. Tonello, J. Tóth and P. Y. Yu, *Realizations
of kinetic differential equations*, arXiv:1907.07266v2 (2019), §3, Lemma 1 (the Hungarian lemma),
which credits the lemma to V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, in:
Qualitative Theory of Differential Equations (Szeged, 1979), Colloquia Mathematica Societatis János
Bolyai 30, North-Holland, Amsterdam, 1981, 363–379 (not read; unverified). The source does not state
this case. -/
public theorem_wanted harsToth_massActionRealizable_zero (n : ℕ) :
    ∃ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
      (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
      ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
        ∀ i, MvPolynomial.eval x ((0 : Fin n → MvPolynomial (Fin n) ℝ) i) =
          ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ))

end WantedExt.Chemistry.StoichiometricKinetics
