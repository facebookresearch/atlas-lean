/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.List.OfFn

/-!
# Group knapsack and exponent equations

`GroupKnapsack.NatSolvable` and `GroupKnapsack.IntSolvable` ask whether an
ordered product of powers equals a given target. Each input position has its own
exponent. `GroupKnapsack.ExponentSystemSolvable` allows constant factors and
repeated variables, with one natural-number assignment for a finite list of
equations to the identity.

For the word-input problems, fix a finite alphabet `A` and an interpretation
`s : A → G` whose range generates `G` as a subgroup. A word `w : List (A × Bool)`
uses `true` for a generator and `false` for its inverse. Its value is
`FreeGroup.lift s (FreeGroup.mk w)`. Use these values for the bases and target
of a knapsack instance, or for every constant and powered base in an exponent
system. The predicates take these group elements directly; they do not require
a generating set or a solvable word problem.

## References

* P. Bergsträßer, M. Ganardi and G. Zetzsche, *A characterization of wreath
  products where knapsack is decidable*, STACS 2021, LIPIcs 187, article 11,
  §2 ([arXiv:2101.06132v1](https://arxiv.org/abs/2101.06132v1)) for natural
  exponents and systems of exponent equations.
* A. Mishchenko and A. Treier, *Knapsack problem for nilpotent groups*,
  Groups Complexity Cryptology 9 (2017), no. 1, introduction
  ([arXiv:1606.08584v1](https://arxiv.org/abs/1606.08584v1)) for integer exponents.
-/

@[expose] public section

namespace GroupKnapsack

variable {G : Type*} {ι : Type*} {n : ℕ}

/-- The natural-exponent knapsack instance is solvable if the bases, raised to
one natural power per position and multiplied in index order, give the target. -/
def NatSolvable [Group G] (bases : Fin n → G) (target : G) : Prop :=
  ∃ x : Fin n → ℕ, (List.ofFn fun i => bases i ^ x i).prod = target

/-- The integer-exponent knapsack instance is solvable if the bases, raised to
one integer power per position and multiplied in index order, give the target.
A negative exponent uses a power of the inverse. -/
def IntSolvable [Group G] (bases : Fin n → G) (target : G) : Prop :=
  ∃ x : Fin n → ℤ, (List.ofFn fun i => bases i ^ x i).prod = target

/-- A factor of an exponent equation over `G` with variable names in `ι`. -/
inductive ExponentFactor (G : Type*) (ι : Type*) where
  /-- A constant group element. -/
  | const (g : G)
  /-- A fixed base raised to the exponent assigned to a variable. -/
  | pow (base : G) (index : ι)

variable [Group G]

/-- Evaluate a factor under a natural-number assignment to the variables. -/
def ExponentFactor.eval (x : ι → ℕ) : ExponentFactor G ι → G
  | .const g => g
  | .pow g i => g ^ x i

/-- A finite system of exponent equations is solvable if a single assignment
makes the ordered product of factors in each equation equal to `1`. The same
variable name has the same exponent within and across equations. Only the
finitely many names appearing in the system constrain the assignment. -/
def ExponentSystemSolvable (equations : List (List (ExponentFactor G ι))) : Prop :=
  ∃ x : ι → ℕ, ∀ equation ∈ equations, (equation.map (ExponentFactor.eval x)).prod = 1

end GroupKnapsack
