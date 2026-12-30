/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The several-variable sine sign dichotomy without $\pi$ (wanted)

Laczkovich's variant of Richardson's theorem, as Poonen states it: some fixed integer polynomial
$P(t, x_1, \ldots, x_n, y_1, \ldots, y_n)$ gives, for each integer $a$, a function
$G_a(x) = P(a, x_1, \ldots, x_n, \sin x_1, \ldots, \sin x_n)$ on $\mathbb{R}^n$ that is either
greater than $1$ everywhere or takes values below $-1$ and above $1$, and no algorithm decides,
given $a$, which case holds. Theorem 9.2 of Poonen's survey, a variant of Richardson's theorem,
uses $\sin \pi x_i$ instead of $\sin x_i$.

The polynomial is a `MvPolynomial` over $\mathbb{Z}$ whose variables are indexed by
`Option (Fin n ⊕ Fin n)`: `none` is $t$, `some (Sum.inl i)` is $x_i$ and `some (Sum.inr i)` is
$y_i$. Undecidability is stated with `Cslib.Decidability.TM2Decidable`, for the integers encoded
by Mathlib's standard encoding of $\mathbb{Z}$ by natural numbers.

## Main statements

* `exists_polynomial_sin_sign_dichotomy_not_tm2Decidable`: the dichotomy and its undecidability.

## References

* M. Laczkovich, "The removal of π from some undecidable problems involving elementary
  functions", Proceedings of the American Mathematical Society 131(7) (2003), 2235–2240,
  doi:10.1090/S0002-9939-02-06753-9 (not read; unverified).
* [B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
  Cambridge University Press, 2014, pp. 211–241][poonen2014undecidable] (not read; unverified),
  read in arXiv:1204.0299v2: §9.1.3, Theorem 9.2 (p. 14) and the paragraph before Theorem 9.4
  (p. 15).
-/

public section

namespace WantedExt.Analysis.LaczkovichSineSignDichotomyWanted

open Cslib.Decidability

/-- **Laczkovich's sign dichotomy for integer polynomials in the variables and their sines.**
There are a positive integer $n$ and a polynomial
$P \in \mathbb{Z}[t, x_1, \ldots, x_n, y_1, \ldots, y_n]$ with the two properties below, where, for
each integer $a$, $G_a : \mathbb{R}^n \to \mathbb{R}$ is the function
$G_a(x_1, \ldots, x_n) = P(a, x_1, \ldots, x_n, \sin x_1, \ldots, \sin x_n)$.

1. For every integer $a$, either $G_a(x) > 1$ for every $x \in \mathbb{R}^n$, or $G_a(x) < -1$ for
   some $x \in \mathbb{R}^n$ and $G_a(x') > 1$ for some $x' \in \mathbb{R}^n$.
2. No algorithm decides, given an integer $a$, which of the two cases holds: the set of integers
   $a$ with $G_a(x) > 1$ for every $x \in \mathbb{R}^n$ is not decidable by a multi-stack Turing
   machine, the integers being given to the machine by Mathlib's standard encoding of
   $\mathbb{Z}$ by natural numbers.

The variables of $P$ are indexed by `Option (Fin n ⊕ Fin n)`: `none` is $t$, `some (Sum.inl i)` is
$x_i$ and `some (Sum.inr i)` is $y_i$.

Source: M. Laczkovich, "The removal of π from some undecidable problems involving elementary
functions", Proceedings of the American Mathematical Society 131(7) (2003), 2235–2240,
doi:10.1090/S0002-9939-02-06753-9 (not read; unverified), as stated by
[B. Poonen, *Undecidable problems: a sampler*, in *Interpreting Gödel: Critical Essays*,
Cambridge University Press, 2014, pp. 211–241][poonen2014undecidable] (not read; unverified),
read in arXiv:1204.0299v2: §9.1.3, Theorem 9.2 (p. 14), with $\sin \pi x_i$, and the paragraph
before Theorem 9.4 (p. 15), which states without proof that Laczkovich found the variant with
$\sin x_i$ in place of $\sin \pi x_i$ for every $i$. -/
public theorem_wanted exists_polynomial_sin_sign_dichotomy_not_tm2Decidable :
    ∃ (n : ℕ) (P : MvPolynomial (Option (Fin n ⊕ Fin n)) ℤ), 0 < n ∧
      let G : ℤ → (Fin n → ℝ) → ℝ := fun a x ↦
        MvPolynomial.aeval (fun v ↦ v.elim (a : ℝ) (Sum.elim x fun i ↦ Real.sin (x i))) P
      (∀ a : ℤ, (∀ x, 1 < G a x) ∨ ((∃ x, G a x < -1) ∧ ∃ x, 1 < G a x)) ∧
        ¬TM2Decidable fun a : ℤ ↦ ∀ x, 1 < G a x

end WantedExt.Analysis.LaczkovichSineSignDichotomyWanted
