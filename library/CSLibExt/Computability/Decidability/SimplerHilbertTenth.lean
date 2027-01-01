/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.Notation

/-!
# The simpler Hilbert's tenth problem

The simpler Hilbert's tenth problem SHTP asks whether a finite system of equations, each of the
form $u = 1$, $u = v + w$ or $u = v \cdot w$ in pairwise distinct variables, has a solution in the
natural numbers.

## Implementation notes

The variables are $z_0, z_1, z_2, \dots$, and the variable $z_i$ is written as the natural number
$i$. An entry is a term of `ℕ ⊕ ℕ × ℕ × ℕ ⊕ ℕ × ℕ × ℕ`: the entry $z_u = 1$ is `Sum.inl u`, the
entry $z_u = z_v + z_w$ is `Sum.inr (Sum.inl (u, v, w))` and the entry $z_u = z_v \cdot z_w$ is
`Sum.inr (Sum.inr (u, v, w))`. A system is a list of entries, so systems are coded by natural
numbers through Mathlib's `Primcodable` instances on sums, products and lists, whose encoding and
decoding are computable. A solution is an assignment of natural numbers to all variables; only its
values on the variables occurring in the system matter.

Main also states Hilbert's tenth problem over rings (`Cslib.Decidability.HilbertTenth`), Diophantine
sets (`MetaMathlibExt.IsDiophantine`) and the DPRM theorem
(`MathlibExt.NumberTheory.DPRMWanted.dprm_theorem`), and Mathlib has Diophantine sets of natural
numbers (`Dioph`); their inputs are polynomials, and none restricts to the three equation forms
of SHTP, so SHTP is stated here on its own.

## References

* [B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, *On Classical Decidable Logics Extended
  with Percentage Quantifiers and Arithmetics*][bednarczyk2021percentage] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Decidability.SimplerHilbertTenth

/-- **Entries of SHTP.** An entry is an equation of one of the forms $u = 1$, $u = v + w$ and
$u = v \cdot w$, in variables from $\mathrm{Var} = \{z_0, z_1, z_2, \dots\}$. The variable $z_i$ is
written as the natural number $i$, and an entry is an element of the disjoint union of $\mathbb N$
and two copies of $\mathbb N^3$: $u$ in the first summand stands for $z_u = 1$, $(u, v, w)$ in the
second for $z_u = z_v + z_w$, and $(u, v, w)$ in the third for $z_u = z_v \cdot z_w$.

Source: [B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, *On Classical Decidable Logics
Extended with Percentage Quantifiers and Arithmetics* (§3.1, Definition 2, p. 36:6) (not read;
unverified)][bednarczyk2021percentage]. -/
abbrev Entry := ℕ ⊕ ℕ × ℕ × ℕ ⊕ ℕ × ℕ × ℕ

/-- **Inputs of SHTP.** An input of SHTP is a finite system $\varepsilon$ of equations
$\varepsilon_1, \dots, \varepsilon_n$, its entries, each of the form $u = 1$, $u = v + w$ or
$u = v \cdot w$, in which the variables $u, v, w$ of each entry are pairwise distinct. A list of
entries is an input exactly when this holds for each of its entries; the number of entries
$|\varepsilon| = n$ is the length of the list, and the empty system is an input.

Source: [B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, *On Classical Decidable Logics
Extended with Percentage Quantifiers and Arithmetics* (§3.1, Definition 2, p. 36:6) (not read;
unverified)][bednarczyk2021percentage]. -/
def IsInput (ε : List Entry) : Prop :=
  ∀ e ∈ ε, match e with
    | .inl _ => True
    | .inr (.inl (u, v, w)) => u ≠ v ∧ u ≠ w ∧ v ≠ w
    | .inr (.inr (u, v, w)) => u ≠ v ∧ u ≠ w ∧ v ≠ w

/-- **The simpler Hilbert's tenth problem SHTP.** SHTP asks, for an input $\varepsilon$, whether
$\varepsilon$ has a solution over $\mathbb N$: a map $S$ from the variables to $\mathbb N$ such that
every entry holds when each variable $u$ is replaced by $S(u)$, that is, $S(u) = 1$ for an entry
$u = 1$, $S(u) = S(v) + S(w)$ for an entry $u = v + w$ and $S(u) = S(v) \cdot S(w)$ for an entry
$u = v \cdot w$. Only the values of $S$ on the set $\mathrm{Var}(\varepsilon)$ of variables
occurring in $\varepsilon$ matter, so this is the existence of a solution
$S : \mathrm{Var}(\varepsilon) \to \mathbb N$. The definition does not need the variables of an
entry to be pairwise distinct, and it applies to every finite system of entries; the empty system
has a solution.

Source: [B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, *On Classical Decidable Logics
Extended with Percentage Quantifiers and Arithmetics* (§3.1, Definition 2, p. 36:6) (not read;
unverified)][bednarczyk2021percentage]. -/
def HasSolution (ε : List Entry) : Prop :=
  ∃ S : ℕ → ℕ, ∀ e ∈ ε, match e with
    | .inl u => S u = 1
    | .inr (.inl (u, v, w)) => S u = S v + S w
    | .inr (.inr (u, v, w)) => S u = S v * S w

end Cslib.Decidability.SimplerHilbertTenth
