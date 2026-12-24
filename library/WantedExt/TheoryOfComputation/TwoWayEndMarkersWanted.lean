/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.TwoWayNA.EndMarkers
public import CSLibExt.Computability.OneTapeMachine

/-!
# Removing two-way motion from end-marked finite automata

The translation is a single algorithm on tables, not an independent choice of an equivalent
machine for each language. The running time concerns the bit input; the state bound counts
only states. Numbering the alphabet and state sets does not require either to have a
particular order in the original automata.
-/

public section

namespace Cslib.Automata.TwoWayNA

open CSLibExt.Computability.OneTapeMachine

/-- **Exponential-time conversion of end-marked two-way automata.** One deterministic
one-tape machine computes a bit-string function in at most $2^{C(s+1)^d}$ steps for input
length $s$. For every finite alphabet (possibly empty) and every $n$-state nondeterministic
two-way automaton with one start state, no stationary steps and no outward moves at the
markers, it maps the input table to the table of a one-way nondeterministic automaton
with one start state over the same alphabet. The latter accepts precisely the words on
which a run from the left marker reaches the right marker in a final state, without a
halting requirement. Its state count is $2^{O(n \log n)}$: for $n$ at least a fixed
threshold it is at most $2^{K n \lfloor \log_2 n \rfloor}$. All constants are uniform.
No particular output is prescribed for malformed inputs.

Source: [T. Chen, M. Hague, A. W. Lin, P. Rümmer and Z. Wu, *Decision procedures for path
feasibility of string-manipulating programs with complex operations* (Definitions 2.2 and
4.1 and Proposition 4.2, arXiv:1811.03167v1)][chen2019path] (not read; unverified).
The roadmap records Proposition 4.2 as stated without proof (not read; unverified). -/
public theorem_wanted exists_exponential_time_oneWay :
    ∃ (M : Machine) (f : List Bool → List Bool) (C d K n₀ : ℕ),
      ComputesWithin M f (fun s => 2 ^ (C * (s + 1) ^ d)) ∧
      ∀ (k n : ℕ) (A : TwoWayNA (Fin n) (Fin k ⊕ Fin 2)), A.IsEndMarked →
        ∃ (m : ℕ) (B : NFA (Fin k) (Fin m)), (∃ q, B.start = {q}) ∧
          f A.markedCode = oneWayCode B ∧ B.accepts = A.markedLanguage ∧
          (n₀ ≤ n → m ≤ 2 ^ (K * n * n.log2))

end Cslib.Automata.TwoWayNA
