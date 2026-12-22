/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# Linear-regular terms and equations

A term in context is linear-regular when each variable of its context occurs in it exactly once,
and an equation in context is linear-regular when both of its sides are.

## Main definitions

* `FirstOrder.Language.Term.occurrences`: the number of occurrences of a variable in a term.
* `FirstOrder.Language.Term.IsLinearRegular`: a linear-regular term in context.
* `FirstOrder.Language.IsLinearRegularEquation`: a linear-regular equation in context.

## Implementation notes

A term in context `t : x⃗ₙ`, with `x⃗ₙ = ⟨x₁, …, xₙ⟩` a list of distinct variables, is a term of
Mathlib's type `L.Term (Fin n)`: its variables are indexed by `Fin n`, so the context is carried
by the type, and `Tr(L, x⃗ₙ)` is `L.Term (Fin n)`. An equation in context is a pair of such terms.
The page's convention that a term given without a context has as its context the variables
occurring in it (Mathlib's `FirstOrder.Language.Term.varFinset`) is not formalized separately:
every term here is given with its context. The languages are Mathlib's `FirstOrder.Language`,
whose function symbols of each arity form their own type; terms do not use the relation symbols.

Main's `MathlibExt.Logic.KnuthBendixOrderingWanted.occurrenceCount`, in the WantedExt module
`WantedExt/Logic/KnuthBendixOrderingWanted.lean`, is the same count; MathlibExt cannot import
WantedExt, so the count is defined here.

## References

* [M. Bojańczyk, S. Szawiel and M. Zawadowski, *Rigidity is undecidable* (Section 1, p. 1, and
  Section 2, pp. 1–2, paged as in arXiv:1204.4906v1) (not read;
  unverified)][bojanczyk2014rigidity]
-/

@[expose] public section

open scoped BigOperators

namespace FirstOrder.Language

universe u v w

variable {L : Language.{u, v}}

namespace Term

/-- **Occurrences of a variable in a term.** Let $L$ be a first-order language, $t$ a term of $L$
over variables from a type $\alpha$ with decidable equality, and $x \in \alpha$ a variable. The
number of occurrences of $x$ in $t$ is $1$ if $t$ is the variable $x$, $0$ if $t$ is another
variable, and, if $t = f(t_1, \dots, t_l)$ for an $l$-ary function symbol $f$, the sum of the
numbers of occurrences of $x$ in $t_1, \dots, t_l$, which is $0$ when $f$ is a constant
($l = 0$).

Source: derived here. -/
def occurrences {α : Type w} [DecidableEq α] (x : α) : L.Term α → ℕ
  | var y => if y = x then 1 else 0
  | func _ ts => ∑ i, occurrences x (ts i)

/-- **Linear-regular term in context.** Let $L$ be a first-order language, $n$ a natural number
and $\vec x_n = \langle x_1, \dots, x_n \rangle$ a list of distinct variables, indexed by
$0, \dots, n - 1$. A term in context $t : \vec x_n$ is a term of $L$ over the variables
$x_1, \dots, x_n$; when no context is given, the context of a term consists of the variables
occurring in it, and here every term is given with its context. It is linear-regular when each
of the variables $x_1, \dots, x_n$ occurs in $t$ exactly once. For $n = 0$ there is no variable
to check, so every term in the empty context is linear-regular.

Source: [M. Bojańczyk, S. Szawiel and M. Zawadowski, *Rigidity is undecidable* (Section 2,
pp. 1–2, paged as in arXiv:1204.4906v1) (not read; unverified)][bojanczyk2014rigidity]. -/
def IsLinearRegular {n : ℕ} (t : L.Term (Fin n)) : Prop :=
  ∀ i : Fin n, t.occurrences i = 1

end Term

/-- **Linear-regular equation in context.** Let $L$ be a first-order language, $n$ a natural
number and $\vec x_n = \langle x_1, \dots, x_n \rangle$ a list of distinct variables, indexed by
$0, \dots, n - 1$. An equation in context $s = t : \vec x_n$ is a pair of terms in context
$s : \vec x_n$ and $t : \vec x_n$, that is, of terms of $L$ over the variables $x_1, \dots, x_n$.
It is linear-regular when its two sides are linear-regular: each of $x_1, \dots, x_n$ occurs
exactly once in $s$ and exactly once in $t$. For $n = 0$ every equation in the empty context is
linear-regular.

Source: [M. Bojańczyk, S. Szawiel and M. Zawadowski, *Rigidity is undecidable* (Section 2,
pp. 1–2, paged as in arXiv:1204.4906v1) (not read; unverified)][bojanczyk2014rigidity]. -/
def IsLinearRegularEquation {n : ℕ} (e : L.Term (Fin n) × L.Term (Fin n)) : Prop :=
  e.1.IsLinearRegular ∧ e.2.IsLinearRegular

end FirstOrder.Language
