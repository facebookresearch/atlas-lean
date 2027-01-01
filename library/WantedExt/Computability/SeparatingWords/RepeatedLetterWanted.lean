/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Computability.DFA
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Repeating one letter in a finite automaton

In a complete deterministic automaton with $m$ states, reading a letter $m - 1$ times or
$m - 1 + \operatorname{lcm}(1, \dots, m)$ times from the same state leads to the same state.

## References

* [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating
  words*][demaine2011separating]
-/

public section

namespace Cslib.SeparatingWordsWanted

/-- **Repeating one letter in a finite automaton.** Let $m \ge 1$ be an integer and put
$L_m = \operatorname{lcm}(1, \dots, m)$. In a complete deterministic automaton `M` with $m$
states (Mathlib's `DFA`, whose transition function is total, on a state type `σ` with
`Fintype.card σ = m`), fix any state $q$ and any input letter $a$. The state reached from $q$
after reading $a^{m-1}$ is the same as after reading $a^{m-1+L_m}$. Here $a^r$ denotes $r$
copies of $a$ (`List.replicate r a`), with $a^0$ the empty word, `M.evalFrom q w` is the state
reached from $q$ after reading $w$, and $L_m$ is `(Finset.Icc 1 m).lcm id`. The state $q$
makes $m \ge 1$.

Source: [E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, *Remarks on separating words*
(§4, proof of Theorem 1, p. 4)][demaine2011separating], for an arbitrary starting state and
letter. -/
theorem_wanted repeated_letter {α σ : Type*} [Fintype σ] (M : DFA α σ) (q : σ) (a : α) :
    M.evalFrom q (List.replicate (Fintype.card σ - 1) a) =
      M.evalFrom q
        (List.replicate (Fintype.card σ - 1 + (Finset.Icc 1 (Fintype.card σ)).lcm id) a)

end Cslib.SeparatingWordsWanted
