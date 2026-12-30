# Regular separability of one-counter automata

Can a regular language contain every word of one automaton while excluding every word of another? For one-counter automata with zero tests, no algorithm decides this question. Even replacing the regular languages by any fixed class containing all the definite languages gives an undecidable problem.

- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)
- [Separation by a class of languages](language-separation.md)
- [Definite languages](definite-languages.md)
- [Definite languages are regular](definite-languages-are-regular.md)
- [Undecidability of separation by any class containing the definite languages](oca-separation-undecidable.md)
- [Regular separability of one-counter automata is undecidable](regular-oca-separation-undecidable.md)

## The reduction

Czerwiński and Lasota use an idea they credit to Hunt. Instead of starting with a single undecidable problem, they consider a family of decidable ones. Each machine in the family gives two automata that read the same instructions but check different counters. Acceptance gives a word in both languages. After rejection, a bounded prefix suffices to distinguish the languages, even though the reduction need not compute the length of the rejecting run.

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [Simulating a binary decider on encoded counter inputs](encoded-two-counter-simulation.md)
- [The two one-counter projections](counter-projections.md)
- [Common accepted words are exactly accepting computations](common-accepted-words.md)
- [Rejection bounds common prefixes](common-prefix-bound.md)
- [A definite separator after rejection](definite-separator-on-rejection.md)
- [Polynomial reduction from two-counter rejection to separability](polynomial-separation-reduction.md)

The two input conventions matter. A binary word $w$ with numerical code $n(w)$ is represented in the simulation by $k=2^{n(w)}$. Proposition 31 measures the reduction in the binary length of $k$, not in the length of $w$. In §7 the authors suppose that one algorithm decides separability within a space-constructible bound $f$. For each fixed total two-counter decider, they would then have a space bound $f(p(m))$ for deciding its language on $m$-bit inputs, with a polynomial $p$ depending on the decider. They use the space hierarchy theorem to rule out such a bound across the family.

## The contrast with nets

Without zero tests, regular separability is decidable and $\mathsf{PSPACE}$-complete for binary-encoded integers. The $\mathsf{PSPACE}$ lower bound holds for every separator class containing the definite languages. Regularity asks a different question: is the language of one given net regular? The authors report that net languages are not closed under complement and that regularity is undecidable even for nets. Thus the decidable separability problem for nets cannot decide their regularity problem.

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), doi:10.23638/LMCS-15(2:20)2019. See §1, Theorems 1 and 2 and the discussion between them (p. 20:3); §6, Theorem 27 (p. 20:21); §7, including footnote 2 and Proposition 31 (pp. 20:23–20:25); and §8 on regularity (p. 20:25).
