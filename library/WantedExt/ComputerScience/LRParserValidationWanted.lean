/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Languages.LRParsing

/-!
# Soundness and safety of validated LR(1) parsers

Jourdan, Pottier and Leroy's two correctness theorems for the interpreter of an LR(1) automaton
with semantic actions (`Cslib.Language.LRParsing.Automaton.parse`): every parse it returns is
justified by a derivation of the grammar, whatever the automaton, and it never runs into an
internal error when the automaton passes the safety validator
(`Cslib.Language.LRParsing.Automaton.SafetyConditions`).

## References

* [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers* (§3.1, Theorem 1, and
  §3.2, Theorem 2) (not read; unverified)][jourdan2012validating]
-/

namespace Cslib.Language.LRParsing

variable {T N P Q : Type} {g : Grammar T N P}

/-- **Soundness and safety validation of LR(1) automata.** Let $G$ be a context-free grammar with
semantic actions and start symbol $S$, over terminals and nonterminals with decidable equality,
not necessarily finite (`Grammar`), and let $A$ be an LR(1) automaton for $G$ with its annotations,
on a set of states that need not be finite (`Automaton`). Write
$\mathrm{parse}(\omega, n)$ for the result of the interpreter of $A$ on the stream of tokens
$\omega$ with fuel $n$ (`Automaton.parse`), where `none` is an internal error. Then:

1. (soundness) if $\mathrm{parse}(\omega, n) = \mathrm{parsed}(v, \omega')$, then
   $\omega = w\,\omega'$ for a finite word of tokens $w$ with $S \xrightarrow{v} w$, that is, $S$
   derives $w$ producing the semantic value $v$ (`Grammar.Derives`);
2. (safety) if $A$ satisfies the conditions checked by the safety validator
   (`Automaton.SafetyConditions`), then $\mathrm{parse}(\omega, n)$ is not an internal error, for
   every stream of tokens $\omega$ and every fuel $n$.

In the safety conditions, the condition on the annotations of states along a transition from a
state $\sigma$ to a state $q$ is the suffix ordering up to superset (`IsSupersetSuffix`), not a
literal suffix: writing $\mathrm{pastStates}(q) = \Sigma_m \cdots \Sigma_1$ and
$\mathrm{pastStates}(\sigma)\,\{\sigma\} = \Sigma'_n \cdots \Sigma'_1$ (read as the one-term
sequence $\{\mathrm{init}\}$ when $\sigma = \mathrm{init}$), it requires $m \le n$ and
$\Sigma_i \supseteq \Sigma'_i$ for every $i \le m$.

Source: [J.-H. Jourdan, F. Pottier and X. Leroy, *Validating LR(1) Parsers* (§3.1, Theorem 1, and
§3.2, Theorem 2 and, p. 10 of the author copy, the suffix ordering between sequences of sets of
states up to pointwise superset ordering) (not read; unverified)][jourdan2012validating], with
finite alphabets of terminals, nonterminals, productions and states.

Source claims: The conditions checked by the safety validator do not involve lookahead, so an
LR(1) automaton satisfies them exactly when the nondeterministic LR(0) automaton underlying it
does, whatever method built the automaton (§3.2) (not read; unverified). -/
theorem_wanted Automaton.parse_sound_and_safe [DecidableEq T] [DecidableEq N]
    (A : Automaton g Q) :
    (∀ (ω ω' : Stream' g.Token) (n : ℕ) (v : g.Sem (.nonterminal g.start)),
      A.parse ω n = some (.parsed v ω') →
        ∃ w : List g.Token, ω = w ++ₛ ω' ∧ g.Derives (.nonterminal g.start) w v) ∧
    (A.SafetyConditions → ∀ (ω : Stream' g.Token) (n : ℕ), A.parse ω n ≠ none)

end Cslib.Language.LRParsing
