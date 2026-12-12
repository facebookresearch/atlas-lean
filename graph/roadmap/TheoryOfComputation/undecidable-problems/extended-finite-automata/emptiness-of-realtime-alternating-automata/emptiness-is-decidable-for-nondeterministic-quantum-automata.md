# Emptiness is decidable for nondeterministic quantum automata

A [nondeterministic quantum finite automaton](quantum-finite-automata.md) (NQFA) is a quantum finite automaton $M$
read as accepting the words of positive acceptance probability, $\{w : f_M(w) > 0\}$, so its
language is empty exactly when every word is accepted with probability $0$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness problem for
nondeterministic quantum finite automata whose operation elements have algebraic entries is
decidable, and with the entries restricted to rational numbers the decision can be made in
polynomial time (Theorem 4.1).

For rational amplitudes the argument compares the given automaton with a fixed one-state
automaton that accepts every word with probability $0$: the two have the same acceptance
probability function exactly when the given automaton's language is empty, and equivalence of
rational-amplitude quantum finite automata is decidable in polynomial time. For algebraic
amplitudes the source instead minimises the given automaton, which is possible for algebraic
amplitudes, and tests whether the minimal equivalent automaton has a single state.

## Depends on

- [Quantum finite automata](quantum-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

The decidability of equivalence of quantum finite automata with rational amplitudes, in
polynomial time, and the computability of a minimal equivalent automaton for algebraic
amplitudes; the source cites both from earlier work rather than proving them.

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Theorem 4.1 with its proof and the paragraph after it on algebraic amplitudes.
