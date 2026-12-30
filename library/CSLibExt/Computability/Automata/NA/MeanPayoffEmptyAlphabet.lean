/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.NA.MeanPayoff

/-!
# Quantitative decision problems over the empty alphabet

Over the empty alphabet there is no infinite word. So for quantitative languages $L$ and $L'$
over it and every threshold $\nu$, quantitative nonemptiness at $\nu$ fails, quantitative
universality at $\nu$ holds, and $L$ is included in and equivalent to $L'$
(`QuantitativeLanguage.decisionProblems_of_isEmpty_alphabet`). In particular this holds for the
quantitative languages of mean-payoff automata with no letters.

## References

The ATLAS roadmap page on the decision problems of deterministic mean-payoff automata notes these
answers for the empty alphabet; they are derived here from the definitions. The decision problems
are those of the source.

* [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton
  Expressions*, arXiv:1006.1492v1][chatterjee2010meanpayoffArxiv], Section 2, the four quantitative
  decision problems, p. 5; published in CONCUR 2010, LNCS 6269, pp. 269–283 (not read;
  unverified).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Automata.MeanPayoff

namespace QuantitativeLanguage

/-- **Quantitative decision problems over the empty alphabet.** Let $L$ and $L'$ be quantitative
languages over the empty alphabet, maps from the infinite words over `Fin 0` to the reals, and let
$\nu$ be a rational threshold. Since there is no infinite word over the empty alphabet, no word
$w$ satisfies $\nu \le L(w)$ (quantitative nonemptiness at $\nu$ fails), every word satisfies it
(quantitative universality at $\nu$ holds), and $L(w) \le L'(w)$ and $L(w) = L'(w)$ hold for every
word $w$.

Source: the ATLAS roadmap page *Quantitative decision problems of deterministic mean-payoff
automata are decidable*, on the four problems of [K. Chatterjee, L. Doyen, H. Edelsbrunner,
T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton Expressions* (§2,
p. 5)][chatterjee2010meanpayoffArxiv]; derived here from the definitions. -/
theorem decisionProblems_of_isEmpty_alphabet (L L' : QuantitativeLanguage 0) (ν : ℚ) :
    ¬ L.ThresholdNonemptyAtLeast ν ∧ L.UniversalAt ν ∧ (∀ w, L w ≤ L' w) ∧
      (∀ w, L w = L' w) :=
  ⟨fun ⟨w, _⟩ => (w 0).elim0, fun w => (w 0).elim0, fun w => (w 0).elim0,
    fun w => (w 0).elim0⟩

end QuantitativeLanguage

end Cslib.Automata.MeanPayoff
