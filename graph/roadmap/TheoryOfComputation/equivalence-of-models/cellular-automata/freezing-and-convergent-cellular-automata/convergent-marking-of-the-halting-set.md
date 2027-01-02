# A convergent automaton that marks the halting set in its limit

There is a one-dimensional convergent cellular automaton, started on a computable configuration, whose limit configuration marks, at computable positions, exactly the elements of the halting set.

**Theorem (Ollinger and Theyssier).** There are a one-dimensional [convergent](convergent-cellular-automata.md) cellular automaton $F$ on $Q^{\mathbb Z}$, a set $M\subseteq Q$ of marked states, a computable configuration $c\in Q^{\mathbb Z}$ and a computable map $p:\mathbb N\to\mathbb Z$ such that, for every $n\in\mathbb N$, $F^\omega(c)_{p(n)}\in M$ if and only if $n$ is in the [halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md).

## Depends on

- [Convergent cellular automata](convergent-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Halting set](../../../degrees-and-hierarchies/turing-reducibility/halting-set.md)

## Proof depends on

- [Enumerating a predicate](../../../computability/enumerators/enumerates.md)
- [The first projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-fst.md)
- [The second projection of the pairing function is computable](../../../degrees-and-hierarchies/arithmetical-hierarchy/computable-unpair-snd.md)
- [Bounded evaluation of partial recursive codes](../../../computability/kleene-s-recursion-theorem/bounded-evaluation-of-partial-recursive-codes.md)
- [Bounded evaluation is primitive recursive](../../../computability/kleene-s-recursion-theorem/bounded-evaluation-is-primitive-recursive.md)
- [Finite witnesses for partial recursive evaluation](../../../computability/kleene-s-recursion-theorem/finite-witnesses-for-partial-recursive-evaluation.md)

## Expansion

- The one-dimensional local rule for an arbitrary Turing component, including the marker, address, head and error states.
- Convergence on every configuration in the cases of finitely and infinitely many head-state changes.
- The correspondence between codes evaluated at zero and machines run on empty input.
- The computable initial configuration and the positions of the rightmost cells of the successive zigzags.
- Correctness of the final marks for the halting-set enumeration.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, “Freezing, Bounded-Change and Convergent Cellular Automata”, *DMTCS* 24(1) (2022), doi:10.46298/dmtcs.5734, arXiv:1908.06751v4, Section 5.2, pp. 27–33: the construction, Lemmas 5 and 6, and the claim in the proof of Theorem 9 (not read; unverified).
