# Regular languages are definable in the basic subword logic over an enlarged alphabet

Let $L\subseteq A^*$ be regular over a finite alphabet $A$. There is a finite alphabet $A'\supseteq A$ and a $\Sigma_2\cap\mathrm{FO}^3$ formula $\varphi(x)$ in the basic logic over $A'^*$ such that for every $u\in A'^*$, the formula holds at $x=u$ exactly when $u\in L$. In particular, it is false at every word containing a letter in $A'\setminus A$.

Given a nondeterministic finite automaton for $L$ with state set $Q$, one can take $A'$ to be $A$ together with a disjoint copy of $Q$, and compute $\varphi$ from the automaton.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)
- [Regular languages](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)
- [Nondeterministic automata on words](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/nfa.md)

## Proof depends on

- [Subalphabet projections are definable in the basic subword logic](subword-projection-definability.md)
- [End letters, adjacent letters and counts in the basic subword logic](subword-tests-for-automaton-runs.md)

## Sources

- P. Karandikar and P. Schnoebelen, “Decidability in the logic of subsequences and supersequences”, FSTTCS 2015, LIPIcs 45, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; arXiv:1510.03994v1, Lemma 3.3, pp. 5–6 (read 23 December 2026).
