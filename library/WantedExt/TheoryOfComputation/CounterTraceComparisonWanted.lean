/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.CounterTraceComparison
public import Mathlib.Computability.Partrec

/-!
# From two-counter zero-halting to discounted-sum comparison

The target asks for one computable function from command lists to pairs of automaton
tables. For every two-counter program with in-range jumps and guarded decrements, the same
pair must work on nonempty finite words and on infinite words.
-/

public section

namespace Cslib.Automata.MultiDiscountedSum.CounterTrace

/-- **Reduction to comparison of integral discounted-sum automata.** One computable function
on command lists produces two finite tables. Its guarantees apply to each list of `n` commands
on two counters with all jump targets in range and each decrement guarded by the preceding
test of that counter: the test loops on zero and jumps to the decrement otherwise, and no
other jump targets the decrement. The empty list has no halt.

The tables give an integral deterministic automaton `A` and an integral nondeterministic
automaton `B` on the `5 * n + 5` letters for counter updates, unconditional jumps, jumps
marked with the tested register and outcome, and halt. Starting at the first command with
both counters zero, the machine reaches a halt with both zero if and only if some nonempty
finite word has `A`-value at most its `B`-value, and also if and only if some nonempty
finite word has strictly smaller `A`-value. On infinite words the same automata have a
witness to strict inequality `A < B` in the zero-halting case; otherwise `B ≤ A` everywhere.

Source: ATLAS, *Reduction from 0-halting two-counter machines to comparison of discounted-sum
automata*, lemma, items 1 and 2. The page credits U. Boker and G. Hefetz, *On the Comparison
of Discounted-Sum Automata with Multiple Discount Factors*, FoSSaCS 2023, arXiv:2301.04086v2,
§§2 and 3.1, Lemma 2 and the proof of Theorem 2 (not read; unverified). -/
theorem_wanted exists_computable_comparison :
    ∃ f : List Command → IntegralTable × IntegralTable, Computable f ∧
      ∀ M : List Command, IsMachine M →
        let A := (f M).1.toAutomaton (Letter M.length)
        let B := (f M).2.toAutomaton (Letter M.length)
        A.IsIntegral ∧ A.IsDeterministic ∧ B.IsIntegral ∧
          (ZeroHalts M ↔ ∃ w, w ≠ [] ∧ A.finiteValue w ≤ B.finiteValue w) ∧
          (ZeroHalts M ↔ ∃ w, w ≠ [] ∧ A.finiteValue w < B.finiteValue w) ∧
          (ZeroHalts M → ∃ w, A.infiniteValue w < B.infiniteValue w) ∧
          (¬ ZeroHalts M → ∀ w, B.infiniteValue w ≤ A.infiniteValue w)

end Cslib.Automata.MultiDiscountedSum.CounterTrace
