# Sakoda-Sipser Conjecture (2DFA vs. 2NFA State Complexity)

Must the conversion of $n$-state two-way nondeterministic finite automata into equivalent two-way deterministic finite automata cost superpolynomially many states in the worst case? Sakoda and Sipser conjectured so; neither a superpolynomial lower bound nor a polynomial-size simulation is known.

A two-way nondeterministic finite automaton (2NFA) with state set $Q$ reads its input $w \in \Sigma^*$ written between endmarkers $\vdash w \dashv$, starting in its initial state on $\vdash$; in each step its transition relation, depending on the current state and scanned symbol, chooses a next state and a head move of one cell left or right (never past an endmarker). It accepts $w$ when some computation enters an accepting state. A two-way deterministic finite automaton (2DFA) has at most one transition from each state and symbol. Its number of states is $|Q|$. Both models accept exactly the regular languages.

**Conjecture.** There is no polynomial $p$ such that every 2NFA with $n$ states has an equivalent 2DFA with at most $p(n)$ states.

Equivalently, for every polynomial $p$ there are infinitely many $n$ such that some 2NFA with $n$ states has no equivalent 2DFA with at most $p(n)$ states; the passage from one such $n$ to infinitely many uses that each fixed $n$ has a finite worst-case conversion cost, by the exponential upper bound surveyed by Pighizzini. The input alphabet of $L_n$ is allowed to depend on $n$, as in Sakoda and Sipser's complete family "two-way liveness"; the conjecture for alphabets of fixed size is a separate, stronger form.

## Depends on

- [A deterministic two-way automaton as a nondeterministic one](../automata-and-expressions/two-way-finite-automata/to-two-way-na.md)
- [Language of a deterministic two-way automaton](../automata-and-expressions/two-way-finite-automata/language.md)

## Proof depends on

- [Finite two-way nondeterministic automata accept regular languages](../automata-and-expressions/two-way-finite-automata/language-is-regular-2.md)
- [Regular languages are accepted by two-way nondeterministic automata](../automata-and-expressions/two-way-finite-automata/exists-two-way-na-of-is-regular.md)

## What would settle it

A proof is a family $L_n$ with $n$-state 2NFAs and a superpolynomial lower bound on 2DFA size, for instance for two-way liveness. A refutation is a construction converting every $n$-state 2NFA into an equivalent 2DFA with polynomially many states. Lower bounds for restricted deterministic models, such as sweeping automata, and simulations valid only on inputs of bounded length do not settle it.

## Status

As of 2026-12-12, the source poses the conjecture as open in the version cited; this page does not certify its present status. Pighizzini surveys exponential upper bounds for the conversion, superpolynomial separations for restricted models, and the connection with the L versus NL question, under which polynomial simulations restricted to polynomially long inputs would follow from $\mathrm{L} = \mathrm{NL}$.

## Sources

- W. J. Sakoda and M. Sipser, "Nondeterminism and the size of two way finite automata", *Proceedings of the 10th ACM STOC*, 1978, doi:10.1145/800133.804357.
- G. Pighizzini, "Two-way finite automata: old and recent results", survey, arXiv:1208.2755v1.
