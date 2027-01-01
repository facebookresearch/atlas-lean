/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Automata.NA.MeanPayoff
public import CSLibExt.Computability.Decidability.Basic

/-!
# Decision problems of deterministic mean-payoff automata are decidable (wanted statement)

For deterministic mean-payoff automata (`Cslib.Automata.MeanPayoff.Automaton` whose control is
deterministic), with either limit mode, four questions about their quantitative languages are
each decided by a multi-stack machine on the binary codes of their instances: nonemptiness and
universality at a rational threshold, and inclusion and equivalence of two such languages
(`Cslib.Automata.MeanPayoff.deterministic_decisionProblems_tm2Decidable`).

An automaton is coded by `Automaton.encode` (its state count, alphabet size, initial state and
weight table, with each rational weight given by its sign and the binary codes of its numerator
and denominator), followed by one bit for its mode (`true` for the upper limit); a threshold is
coded as a rational weight by `encodeWeight`. The two automata of an inclusion or equivalence
instance share their alphabet and may have different modes. Over the empty alphabet the answers
are fixed (`QuantitativeLanguage.decisionProblems_of_isEmpty_alphabet`).

## References

* [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff Automaton
  Expressions*, arXiv:1006.1492v1][chatterjee2010meanpayoffArxiv], whose numbering and pages are
  used: Section 1, Table 1 (deterministic row), p. 3; Section 2, deterministic automata, the binary
  input convention for rationals, p. 4, and the decision problems, p. 5; Section 5, Theorem 4,
  p. 13, each deterministic automaton being an expression; published in CONCUR 2010, LNCS 6269,
  pp. 269–283 (not read; unverified).
* [K. Chatterjee, L. Doyen and T. A. Henzinger, *Quantitative Languages*, CSL 2008, LNCS 5213,
  pp. 385–400][chatterjee2008quantitative], cited by the source for this result for deterministic
  automata (not read; unverified).
-/

set_option autoImplicit false

namespace Cslib.Automata.MeanPayoff

open Cslib.Decidability

/-- **Quantitative decision problems of deterministic mean-payoff automata are decidable.** For
mean-payoff automata `A : Automaton q a` whose control is deterministic (each state and letter
have exactly one successor), each with a limit mode `mode` and quantitative language
`A.language mode`, each of the following four problems is decided by a multi-stack machine
(`TM2Decidable`) on the binary codes of its instances: there is a predicate `p` on bit strings,
decidable by a multi-stack machine, that holds on the code of every instance exactly when the
answer is yes.

1. **Nonemptiness**: given `A`, `mode` and a rational `ν`, is there an infinite word `w` with
   `ν ≤ A.language mode w`?
2. **Universality**: given `A`, `mode` and a rational `ν`, does every infinite word `w` satisfy
   `ν ≤ A.language mode w`?
3. **Inclusion**: given `A₁` and `A₂` over the same alphabet with modes `m₁` and `m₂`, does
   every infinite word `w` satisfy `A₁.language m₁ w ≤ A₂.language m₂ w`?
4. **Equivalence**: given the same data, does every infinite word `w` satisfy
   `A₁.language m₁ w = A₂.language m₂ w`?

An automaton is coded by `Automaton.encode` followed by the bit `decide (mode = .limSupAvg)`, and
a threshold `ν` by `encodeWeight (some ν)`, its sign and the binary codes of its numerator and
denominator; an instance of 1 or 2 is the code of the automaton followed by that of the
threshold, and an instance of 3 or 4 is the code of `A₁` followed by that of `A₂`.

Source: [K. Chatterjee, L. Doyen, H. Edelsbrunner, T. A. Henzinger and P. Rannou, *Mean-Payoff
Automaton Expressions* (§1, Table 1, deterministic row, p. 3; §2, p. 5; §5, Theorem 4,
p. 13)][chatterjee2010meanpayoffArxiv]; published in CONCUR 2010 (not read; unverified).
[K. Chatterjee, L. Doyen and T. A. Henzinger, *Quantitative Languages*][chatterjee2008quantitative],
cited by the source for this result (not read; unverified). -/
public theorem_wanted deterministic_decisionProblems_tm2Decidable :
    (∃ p : List Bool → Prop, TM2Decidable p ∧
      ∀ (q a : ℕ) (A : Automaton q a), A.toNA.toLTS.Deterministic → ∀ (mode : Mode) (ν : ℚ),
        (p (A.encode ++ [decide (mode = Mode.limSupAvg)] ++ encodeWeight (some ν)) ↔
          (A.language mode).ThresholdNonemptyAtLeast ν)) ∧
    (∃ p : List Bool → Prop, TM2Decidable p ∧
      ∀ (q a : ℕ) (A : Automaton q a), A.toNA.toLTS.Deterministic → ∀ (mode : Mode) (ν : ℚ),
        (p (A.encode ++ [decide (mode = Mode.limSupAvg)] ++ encodeWeight (some ν)) ↔
          (A.language mode).UniversalAt ν)) ∧
    (∃ p : List Bool → Prop, TM2Decidable p ∧
      ∀ (q₁ q₂ a : ℕ) (A₁ : Automaton q₁ a) (A₂ : Automaton q₂ a),
        A₁.toNA.toLTS.Deterministic → A₂.toNA.toLTS.Deterministic → ∀ m₁ m₂ : Mode,
        (p (A₁.encode ++ [decide (m₁ = Mode.limSupAvg)] ++
            (A₂.encode ++ [decide (m₂ = Mode.limSupAvg)])) ↔
          ∀ w, A₁.language m₁ w ≤ A₂.language m₂ w)) ∧
    (∃ p : List Bool → Prop, TM2Decidable p ∧
      ∀ (q₁ q₂ a : ℕ) (A₁ : Automaton q₁ a) (A₂ : Automaton q₂ a),
        A₁.toNA.toLTS.Deterministic → A₂.toNA.toLTS.Deterministic → ∀ m₁ m₂ : Mode,
        (p (A₁.encode ++ [decide (m₁ = Mode.limSupAvg)] ++
            (A₂.encode ++ [decide (m₂ = Mode.limSupAvg)])) ↔
          ∀ w, A₁.language m₁ w = A₂.language m₂ w))

end Cslib.Automata.MeanPayoff
