/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Nominal.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.List.OfFn
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.GroupTheory.GroupAction.Hom

/-!
# Nominal datatypes and simultaneous substitution in psi-calculi

`NominalDatatype` equips a nominal set with equivariant operations.
`NominalDatatype.Substitution` gives substitution on one such datatype by elements of another.
-/

public section

namespace Cslib.PsiCalculus

open Nominal

/-- **Nominal datatype.** Over a countably infinite set of names, a nominal datatype is a
nominal set $S$ with a family of operations. Each operation has a set $I$ of argument positions
and maps $S^I$ to $S$, commuting with finite permutations of names acting pointwise on inputs.

Source: [J. Bengtson, M. Johansson, J. Parrow and B. Victor, *Psi-calculi: a framework for
mobile processes with nominal data and logic* (§2.1, pp. 3–4)][bengtson2011psi]
(not read; unverified). -/
structure NominalDatatype (Atom : Type*) [Countable Atom] [Infinite Atom] [DecidableEq Atom]
    (S : Type*) [MulAction (FinPerm Atom) S] [NominalSet Atom S] where
  Symbol : Type*
  arity : Symbol → Type*
  op : ∀ i : Symbol, (arity i → S) →[FinPerm Atom] S

variable {Atom : Type*} [Countable Atom] [Infinite Atom] [DecidableEq Atom]
variable {S U : Type*} [MulAction (FinPerm Atom) S] [NominalSet Atom S]
  [MulAction (FinPerm Atom) U] [NominalSet Atom U]

/-- **Nominal datatype with substitution.** For nominal datatypes $S$ and $U$ over the same
countably infinite set of names, substitution assigns an element $X[a:=Y]$ of $S$ to $X$ in $S$,
a tuple $a$ of distinct names and an equally long tuple $Y$ in $U$, including empty tuples.
It commutes with finite permutations of names acting componentwise. If all the names in $a$
belong to the least support of $X$, the result's least support contains that of every entry of
$Y$. For any tuple $b$ of equally many distinct names fresh for $X$ and disjoint from $a$,
$X[a:=Y]=(\pi \cdot X)[b:=Y]$, where $\pi$ swaps each $a_i$ with $b_i$ and fixes all other names.

Source: [J. Bengtson, M. Johansson, J. Parrow and B. Victor, *Psi-calculi: a framework for
mobile processes with nominal data and logic* (§2.1, pp. 3–4)][bengtson2011psi]
(not read; unverified). -/
structure NominalDatatype.Substitution (_s : NominalDatatype Atom S)
    (_u : NominalDatatype Atom U) where
  subst : ∀ {k : ℕ}, S → (Fin k ↪ Atom) → (Fin k → U) → S
  equivariant : ∀ {k : ℕ} (π : FinPerm Atom) (x : S) (a : Fin k ↪ Atom) (y : Fin k → U),
    subst (π • x) (π • a) (π • y) = π • subst x a y
  supp_subset : ∀ {k : ℕ} (x : S) (a : Fin k ↪ Atom) (y : Fin k → U),
    (∀ i, a i ∈ supp (Atom := Atom) x) →
      ∀ i, supp (Atom := Atom) (y i) ⊆ supp (Atom := Atom) (subst x a y)
  rename : ∀ {k : ℕ} (x : S) (a b : Fin k ↪ Atom) (y : Fin k → U),
    (∀ i, Fresh (b i) x) → (∀ i j, b i ≠ a j) →
      subst x a y = subst ((List.ofFn fun i => swap (a i) (b i)).prod • x) b y

end Cslib.PsiCalculus
