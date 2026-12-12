# Emptiness of universal quantum finite automata is undecidable

No algorithm decides, given a quantum finite automaton with rational amplitudes, whether some
input word is accepted with probability exactly $1$.

**Theorem (Demirci, Hirvensalo, Reinhardt, Say and Yakaryılmaz).** The emptiness problem for
universal quantum finite automata (UQFAs, see [quantum finite automata](quantum-finite-automata.md)) whose operation
elements have rational entries is undecidable: no algorithm decides, given such a quantum
finite automaton $M$, whether there is a word $w$ with $f_M(w) = 1$ (Corollary 4.2).

A universal quantum automaton accepts the words of acceptance probability $1$, so its emptiness
problem asks whether the value $1$ is attained; the result is the case $p = 1$ of the
undecidability of [attaining a given acceptance probability](exact-acceptance-probability-of-a-rational-quantum-automaton.md).

By contrast, emptiness is [decidable for nondeterministic quantum automata](emptiness-is-decidable-for-nondeterministic-quantum-automata.md), which
accept the words of positive acceptance probability, already for algebraic amplitudes.

## Depends on

- [Quantum finite automata](quantum-finite-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Attaining a given acceptance probability is undecidable for rational quantum automata](exact-acceptance-probability-of-a-rational-quantum-automaton.md)

## Sources

- H. Gökalp Demirci, Mika Hirvensalo, Klaus Reinhardt, A. C. Cem Say and Abuzer Yakaryılmaz, "Alternating, private alternating, and quantum alternating realtime automata", *Logical Methods in Computer Science* 15(3), 2019, paper 22, doi:[10.23638/LMCS-15(3:22)2019](https://doi.org/10.23638/LMCS-15(3:22)2019); numbering of arXiv:1407.0334v5 ([arXiv](https://arxiv.org/abs/1407.0334v5)): Corollary 4.2 and the paragraph before it, with Theorem 4.1 for the contrast.
