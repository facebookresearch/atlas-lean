/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.MeanPayoff
public import Mathlib.Computability.Halting

/-!
# Quantitative nonemptiness of nondeterministic mean-payoff automata

States that quantitative nonemptiness is decidable for nondeterministic mean-payoff automata, for
the limit inferior and for the limit superior of the averages. It reuses the automata, their
quantitative languages, the threshold problem and the bitstring encoding of
`CSLibExt.Computability.Automata.NA.MeanPayoff`.

## References

* [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou,
  *Mean-Payoff Automaton Expressions* (arXiv:1006.1492v1: §1, Table 1, p. 3; §2,
  pp. 4–5)][chatterjee2010meanpayoffArxiv], CONCUR 2010, LNCS 6269, 269–283 (not read;
  unverified).
-/

public section

namespace Cslib.Automata.MeanPayoff

/-- **Quantitative nonemptiness of nondeterministic mean-payoff automata is decidable.** The
following problem is decidable: some algorithm answers every instance. Given a weighted automaton
`A` with rational weights (`Automaton`), whose transitions need not be deterministic, together
with a choice of the limit inferior or the limit superior of the averages of the weights
(`Mode`), and a threshold `ν ∈ ℚ`, does some infinite word `w` satisfy `ν ≤ L_A(w)`, where `L_A`
is the quantitative language of `A` for that choice (`Automaton.language`,
`QuantitativeLanguage.ThresholdNonemptyAtLeast`)? Transition weights and thresholds are rational
numbers, given as pairs of integers written in binary. Over an empty alphabet there is no infinite
word, and every instance is a no-instance.

In Lean, decidability is `ComputablePred` on bitstrings. The instance `(A, mode, ν)` is the
bitstring `A.encode ++ [b] ++ encodeWeight (some ν)`, where the bit `b` is `true` for the limit
superior and `false` for the limit inferior: `Automaton.encode` writes the number of states, the
number of letters, the initial state and the transition table, each weight by a presence bit, the
sign of its numerator, and the absolute value of its numerator and its denominator in a
self-delimiting binary code, and the threshold is written like a present weight
(`encodeWeight`). A bitstring that is not the code of an instance is a no-instance. An automaton
has `q + 1` states, so at least one, and `a` letters, possibly none.

Source: [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff
Automaton Expressions* (arXiv:1006.1492v1: §1, Table 1, p. 3, the row of nondeterministic automata
and the column of emptiness; §2, pp. 4–5, the encoding of rational numbers, the quantitative
emptiness problem and its decidability for nondeterministic mean-payoff
automata)][chatterjee2010meanpayoffArxiv], CONCUR 2010, LNCS 6269, 269–283 (not read;
unverified). The source credits the decidability to [K. Chatterjee, L. Doyen and T. A. Henzinger,
*Quantitative Languages*][chatterjee2008quantitative], CSL 2008, LNCS 5213, 385–400 (not read;
unverified). -/
theorem_wanted computablePred_thresholdNonemptyAtLeast :
    ComputablePred fun x : List Bool ↦ ∃ (q a : ℕ) (A : Automaton q a) (mode : Mode) (ν : ℚ),
      x = A.encode ++ [decide (mode = Mode.limSupAvg)] ++ encodeWeight (some ν) ∧
        (A.language mode).ThresholdNonemptyAtLeast ν

end Cslib.Automata.MeanPayoff
