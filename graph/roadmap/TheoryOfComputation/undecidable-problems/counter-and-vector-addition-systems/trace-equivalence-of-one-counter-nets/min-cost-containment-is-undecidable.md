# Containment of complete min-cost automata is undecidable

Consider two nondeterministic weighted finite automata $A,B$ over the same finite alphabet $S$. Each has a nonempty set of initial states, every state is final, and there are no initial or final costs. From each state there is at least one transition for each letter. Each transition costs $0$, $1$ or $2$. For $w\in S^*$, let $C_A(w)$ be the minimum total transition cost among runs of $A$ on $w$ starting in an initial state, and define $C_B(w)$ likewise. The empty word costs zero in both automata.

There is no algorithm that, given the two finite descriptions, decides whether $C_A(w)\ge C_B(w)$ for every $w\in S^*$. The comparison is in this direction because a smaller cost is better.

## Proof idea

Almagor, Boker and Kupferman compare an integer-weighted automaton with the automaton giving every word cost zero. They then add one to each transition cost in both automata: each run on $w$ gains exactly $|w|$, so the comparison is unchanged and the costs $-1,0,1$ become $0,1,2$.

## Depends on

- [Weighted automata over a semiring](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/weighted-automata-over-a-semiring.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of min-plus weighted automata over the integers is undecidable](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/tropical-automata-and-matrices/universality-of-min-plus-integer-automata.md)

## Sources

- S. Almagor, U. Boker and O. Kupferman, [“What’s decidable about weighted automata?”](https://doi.org/10.1007/978-3-642-24372-1_37), ATVA 2011, pp. 482–491; [authors’ version](https://www.cs.huji.ac.il/~ornak/publications/atva11c.pdf), §2 and the proof of Theorem 4.
- S. Almagor, U. Boker and O. Kupferman, [journal version](https://doi.org/10.1016/j.ic.2020.104651), *Information and Computation* 282 (2022), 104651; [authors’ text](https://faculty.runi.ac.il/udiboker/files/abk20.pdf), Theorem 3.1 (initial and final weights and completeness) and the proof of Theorem 4.2 (the comparison with zero and the shift to natural costs).
