/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.WordRAM
public import Mathlib.Data.Nat.Notation

/-!
# Queries on a stored memory of the word RAM

* `AnswersWithin`: a word-RAM program answers one query on a given memory within `T` steps and
  leaves the memory as it was.

The machine is that of `CSLibExt.Computability.Machines.WordRAM`.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.SuccinctRankSelect

open Cslib.Computability.Machines.WordRAM (Instruction State runExact)

/-- **Answering a query within a number of word-RAM steps.** Let $P$ be a word-RAM program, let
$M$ be the contents of $S$ memory cells of $w$ bits each, and let $T$, $q$ and $v$ be natural
numbers. Then $P$ answers the argument $q$ with the value $v$ within $T$ steps on $M$ when the
following holds. Start $P$ at its first instruction with memory $M$, the word $q \bmod 2^w$ in
register $0$ and zero in every other register. After some number $t \le T$ of instructions, each
counted as one step, the program halts. Register $0$, read as an unsigned number, then equals $v$,
and the memory is $M$ again, so the next query can use it. The other registers may hold anything.

This query convention for the machine of `CSLibExt.Computability.Machines.WordRAM` is fixed
here. -/
def AnswersWithin {w S : ℕ} (P : List Instruction) (T : ℕ) (M : Fin S → BitVec w) (q v : ℕ) :
    Prop :=
  ∃ t ≤ T, ∃ s : State w S,
    runExact P t ⟨0, Function.update (fun _ => 0) 0 (BitVec.ofNat w q), M⟩ = some s ∧
      (s.reg 0).toNat = v ∧ s.mem = M

end Cslib.Algorithms.Lean.SuccinctRankSelect
