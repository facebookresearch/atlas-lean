/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.ModelTheory.Syntax

/-!
# The language of second-order arithmetic with constants zero and one

The two-sorted language $\mathcal L_2$ has number variables and set variables. Its number terms
use the constants $0,1$, addition and multiplication. `CSLibExt.Logics.SecondOrderArithmetic`
instead has a successor symbol and no constant $1$, and gives formulas their meaning in the full
standard model.

A formula of `Formula n m` has $n$ number variables and $m$ set variables in scope. As in that
module, a quantifier adds a variable of its sort at index zero.

## References

- [B. Eastaugh, *Reverse Mathematics* (Fall 2025, §2.1)][eastaugh2025reverse]
  (not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.SecondOrderArithmetic.L2

open FirstOrder

/-- **Number-function symbols of second-order arithmetic.** The symbols that build number terms
in the language $\mathcal L_2$: the constants $0$ and $1$, and the binary symbols $+$ and
$\times$. The index is the number of arguments. -/
inductive NumberFunction : ℕ → Type
  /-- The constant $0$. -/
  | zero : NumberFunction 0
  /-- The constant $1$. -/
  | one : NumberFunction 0
  /-- Addition. -/
  | add : NumberFunction 2
  /-- Multiplication. -/
  | mul : NumberFunction 2

/-- **Number terms of second-order arithmetic.** The one-sorted language whose terms are the
number terms of $\mathcal L_2$: they are built from number variables and the constants $0,1$ by
addition and multiplication. It has no relation symbols; the atomic formulas of $\mathcal L_2$
are given with its two-sorted formulas. -/
def numberLanguage : Language where
  Functions := NumberFunction
  Relations := fun _ => Empty

/-- **Language of second-order arithmetic.** The formulas of the two-sorted language
$\mathcal L_2$ whose free variables are among $n$ number variables and, separately, $m$ set
variables. A number term is built from number variables and the constants $0,1$ by addition and
multiplication. A set term is just a set variable.

For number terms $s,t$ and a set variable $X$, the atomic formulas are $s=t$, $s<t$ and $s\in X$.
Formulas are built from these by negation, conjunction, disjunction, implication and
equivalence, and by universal and existential quantification over number variables and over set
variables. Equality of two set variables is not an atomic formula.

Variables are given by their index within their own sort. The variable bound by a quantifier has
index zero, and the indices of the other variables of that sort go up by one inside the
quantifier. Hence formulas that differ only in the names of bound variables are the same formula.

Source: [B. Eastaugh, *Reverse Mathematics* (Fall 2025, §2.1)][eastaugh2025reverse]
(not read; unverified). -/
inductive Formula : ℕ → ℕ → Type where
  /-- The atomic formula $s=t$ for number terms. -/
  | equal {n m : ℕ} (s t : numberLanguage.Term (Fin n)) : Formula n m
  /-- The atomic formula $s<t$ for number terms. -/
  | lt {n m : ℕ} (s t : numberLanguage.Term (Fin n)) : Formula n m
  /-- The atomic formula $s\in X$ for a number term and a set variable. -/
  | mem {n m : ℕ} (s : numberLanguage.Term (Fin n)) (X : Fin m) : Formula n m
  /-- Negation. -/
  | not {n m : ℕ} (φ : Formula n m) : Formula n m
  /-- Conjunction. -/
  | and {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  /-- Disjunction. -/
  | or {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  /-- Implication. -/
  | imp {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  /-- Equivalence. -/
  | iff {n m : ℕ} (φ ψ : Formula n m) : Formula n m
  /-- Universal quantification over a number variable. -/
  | allNat {n m : ℕ} (φ : Formula (n + 1) m) : Formula n m
  /-- Existential quantification over a number variable. -/
  | exNat {n m : ℕ} (φ : Formula (n + 1) m) : Formula n m
  /-- Universal quantification over a set variable. -/
  | allSet {n m : ℕ} (φ : Formula n (m + 1)) : Formula n m
  /-- Existential quantification over a set variable. -/
  | exSet {n m : ℕ} (φ : Formula n (m + 1)) : Formula n m

/-- **Equality of set variables in second-order arithmetic.** For set variables $X,Y$ of
$\mathcal L_2$, the formula $X=Y$ abbreviates $\forall n\,(n\in X\leftrightarrow n\in Y)$, where
$n$ is a new number variable.

Source: [B. Eastaugh, *Reverse Mathematics* (Fall 2025, §2.1)][eastaugh2025reverse]
(not read; unverified). -/
def Formula.setEq {n m : ℕ} (X Y : Fin m) : Formula n m :=
  .allNat (.iff (.mem (.var 0) X) (.mem (.var 0) Y))

end Cslib.Logic.SecondOrderArithmetic.L2
