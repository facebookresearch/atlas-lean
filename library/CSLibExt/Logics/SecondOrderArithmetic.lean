/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.FirstOrder.Arithmetic
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Second-order arithmetic and its standard model

`Formula n m q` has $n$ number variables and $m$ set variables in scope. Number terms use
zero, successor, addition and multiplication, with syntax and interpretation from
`Cslib.Logic.FOL.ArithmeticLanguage`. Atoms compare two number terms for equality or strict
order, or assert membership of a term in a set variable. Falsity and implication generate
the Boolean connectives. Both sorts admit universal and existential quantification.

The index `q` records whether a set quantifier occurs anywhere. Thus `Formula n m false`
consists exactly of the arithmetical formulas. For instance, `Formula 1 1 false` allows
one free number variable and one free set variable.

## References

- [W. Dean and A. Naibo, *Recursive Functions* (Spring 2025, §3.6.2,
  Definitions 3.17–3.18)][dean2025recursive] (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.SecondOrderArithmetic

open FOL

inductive Formula : ℕ → ℕ → Bool → Type where
  | bot {n m : ℕ} : Formula n m false
  | equal {n m : ℕ} (s t : ArithmeticLanguage.Term (Fin n)) : Formula n m false
  | lt {n m : ℕ} (s t : ArithmeticLanguage.Term (Fin n)) : Formula n m false
  | mem {n m : ℕ} (t : ArithmeticLanguage.Term (Fin n)) (i : Fin m) : Formula n m false
  | imp {n m : ℕ} {p q : Bool} : Formula n m p → Formula n m q → Formula n m (p || q)
  | allNat {n m : ℕ} {q : Bool} : Formula (n + 1) m q → Formula n m q
  | exNat {n m : ℕ} {q : Bool} : Formula (n + 1) m q → Formula n m q
  | allSet {n m : ℕ} {q : Bool} : Formula n (m + 1) q → Formula n m true
  | exSet {n m : ℕ} {q : Bool} : Formula n (m + 1) q → Formula n m true

/-- **Satisfaction in the full standard model of second-order arithmetic.** Given assignments
of $n$ natural numbers and $m$ subsets of $\mathbb N$, interpret zero, successor, addition,
multiplication, equality and strict order on $\mathbb N$ as usual, and membership as belonging
to the assigned subset. Number quantifiers range over all of $\mathbb N$ and set quantifiers
over all of $\mathcal P(\mathbb N)$. Each binder inserts its value at index zero of its own
sort, leaving the other assignment unchanged. This includes arithmetical formulas, whose
set variables can be free but never quantified.

Source: [W. Dean and A. Naibo, *Recursive Functions* (Spring 2025, §3.6.2,
Definitions 3.17–3.18)][dean2025recursive] (not read; unverified). -/
def Formula.Realize {n m : ℕ} {q : Bool} : Formula n m q → (Fin n → ℕ) → (Fin m → Set ℕ) → Prop
  | .bot, _, _ => False
  | .equal s t, a, _ => s.realize a = t.realize a
  | .lt s t, a, _ => s.realize a < t.realize a
  | .mem t i, a, X => t.realize a ∈ X i
  | .imp φ ψ, a, X => φ.Realize a X → ψ.Realize a X
  | .allNat φ, a, X => ∀ x, φ.Realize (Fin.cons x a) X
  | .exNat φ, a, X => ∃ x, φ.Realize (Fin.cons x a) X
  | .allSet φ, a, X => ∀ S, φ.Realize a (Fin.cons S X)
  | .exSet φ, a, X => ∃ S, φ.Realize a (Fin.cons S X)

end Cslib.Logic.SecondOrderArithmetic
