/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.BooleanFormula
public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Karchmer–Raz–Wigderson composition conjecture

The depth is minimised over formula trees, but the density is taken over truth tables:
each function counts once, regardless of how many formulas represent it.
-/

@[expose] public section

namespace Cslib.Complexity.BooleanFunctions

/-- Least depth of a De Morgan formula computing `f` on every assignment. Input and constant
leaves have depth zero; each binary AND, binary OR or unary NOT adds one to the maximum depth
of its children. -/
noncomputable def minFormulaDepth {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {d : ℕ | ∃ F : BooleanFormula n, (∀ x, F.eval x = f x) ∧ F.depth = d}

/-- Block composition of Boolean functions: apply the same `g` to each of `m` consecutive
blocks of `n` bits, then apply `f` to the `m` results in order. -/
def blockCompose {m n : ℕ} (f : (Fin m → Bool) → Bool) (g : (Fin n → Bool) → Bool)
    (x : Fin (m * n) → Bool) : Bool :=
  f fun i => g fun j => x (finProdFinEquiv (i, j))

/-- **Karchmer–Raz–Wigderson conjecture for formula depth.** There is an absolute constant `C`
such that the minimum De Morgan formula depth of the block composition is at least the sum of
both minimum depths minus `C` for almost all pairs of Boolean functions. That is, for every
positive rational `ε`, once both arities are sufficiently large, the fraction of ordered pairs
of truth tables violating this bound is less than `ε`. The arities need not grow at the same rate.

Source: [J. Cook and I. Mertz, *Tree Evaluation Is in Space O(log n · log log n)*
(ECCC TR23-174, §6.1, Conjecture 1)][cook2023tree] (not read; unverified). -/
def KarchmerRazWigdersonConjecture : Prop :=
  ∃ C : ℕ, ∀ ε : ℚ≥0, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
    (Finset.univ.filter fun p : ((Fin m → Bool) → Bool) × ((Fin n → Bool) → Bool) =>
      minFormulaDepth (blockCompose p.1 p.2) + C <
        minFormulaDepth p.1 + minFormulaDepth p.2).dens < ε

/-- **Karchmer–Raz–Wigderson conjecture.** For one fixed additive loss, the proportion of pairs
of Boolean functions whose block composition has minimum formula depth at least the sum of
both minimum depths minus that loss tends to one as both arities tend to infinity.

Source: [J. Cook and I. Mertz, *Tree Evaluation Is in Space O(log n · log log n)*
(ECCC TR23-174, §6.1, Conjecture 1)][cook2023tree] (not read; unverified). -/
public theorem_wanted karchmer_raz_wigderson_conjecture_holds : KarchmerRazWigdersonConjecture

end Cslib.Complexity.BooleanFunctions
