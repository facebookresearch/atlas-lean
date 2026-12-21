/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

open scoped BigOperators

/-!
# Erdős Problem #948

Is there a bound `f` and a number of colors `k` such that every
`k`-coloring of the integers admits a slow-growing sequence whose
finite sums miss a color?
-/

namespace MathlibExt.Combinatorics.ErdosProblem948Wanted

/-- Erdős Problem #948 (EP-948) [Erdős Problems]: existence of a bound `f`
and a number of colors `k` such that every `k`-coloring of the integers
admits a strictly increasing integer sequence `a` with `a n < f n` for
infinitely many `n` whose finite sums miss at least one color.
UnsolvedMath record `EP-948`, dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0. -/
def Statement : Prop :=
  ∃ (k : ℕ), 0 < k ∧ ∃ (f : ℕ → ℤ), ∀ (c : ℤ → Fin k),
    ∃ (a : ℕ → ℤ), StrictMono a ∧ Set.Infinite { n : ℕ | a n < f n } ∧
      ∃ (miss : Fin k), ∀ (S : Finset ℕ), S.Nonempty → c (∑ i ∈ S, a i) ≠ miss

/--
Claimed not to hold (unrefereed): Negative answer, machine-checked. The pinned Lean file proves theorem `finite`:
for every f : N -> N and k>0 there is a colouring c : Z -> Fin k such that every strictly
increasing a : N -> Z with a n < f n infinitely often hits every colour as a sum over a NONEMPTY
finite index set. Our Statement allows f : N -> Z. Given f, put f' = toNat o f; then a n < f n
implies a n < f' n, so the infinitely-often set only grows, and `finite f' k` refutes Statement
for that k and f. Our 'miss' quantifies over nonempty S only, exactly what `finite` supplies.
The file has no sorry; its axioms were not re-run locally. This records external mathematics; no
external Lean proof was replayed or imported by this migration. Source: plby/lean-proofs
Erdos948.lean at 8822f7d: theorems countable (L790), finite (L856), not_erdos_948 (L971),
https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos948.lean;
Erdos Problems #948, https://www.erdosproblems.com/948. Moved from
`OpenConjectures/Combinatorics/ErdosProblem948`.
-/
public theorem_wanted Statement_refuted : ¬ Statement

end MathlibExt.Combinatorics.ErdosProblem948Wanted
