# A convergent automaton that marks the halting set in its limit

There is a one-dimensional convergent cellular automaton, started on a computable configuration, whose limit configuration marks, at computable positions, exactly the Turing machines that halt on the empty input.

**Theorem (Ollinger and Theyssier).** Fix a standard enumeration of Turing machines. There are a one-dimensional [convergent](convergent-cellular-automata.md) cellular automaton $F$ on $Q^{\mathbb Z}$, a set $M\subseteq Q$ of marked states, a computable configuration $c\in Q^{\mathbb Z}$ and a computable map $p$ from the positive integers to $\mathbb Z$ such that, for every $i\ge1$, $F^\omega(c)_{p(i)}\in M$ if and only if machine $i$ halts on the empty input.

## Expansion

The proof of Theorem 9 builds $F$ in four components: a Turing component simulating machines in a working zone that moves right, a marker component (the marked states are those whose marker component is $1$), an addressing component that is a conveyor belt with zigzags of three layers plus a passage counter, and a global head component whose states $\leftarrow$, $\rightarrow$, $\mathrm{Preparing}_x$, $\mathrm{Marking}_x$ and $\mathrm{Return}$ alternate Turing steps with marking cycles; a spreading error state enforces validity. When a simulated machine $i$ halts, the head writes a unary address of length $2i$ and carries it along the belt until a zigzag of width $i$, where it writes a mark; each zigzag's counter bounds how often it is crossed. A good expansion separates the definition of this automaton for an arbitrary Turing component; its convergence for every Turing component and every configuration (Lemmas 5 and 6, which treat finitely and infinitely many changes of the head state); and the correctness of the marking for the enumerating machine and the configuration $c$ of the proof, with zigzags of widths $1,2,3,\dots$ and the source's positions $p(i)$.

## Depends on

- [Convergent cellular automata](convergent-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- Nicolas Ollinger and Guillaume Theyssier, [“Freezing, Bounded-Change and Convergent Cellular Automata”](https://doi.org/10.46298/dmtcs.5734), *DMTCS* 24(1) (2022), [arXiv:1908.06751v4](https://arxiv.org/abs/1908.06751v4), Section 5.2, pp. 27–33: the construction, Lemmas 5 and 6, and the claim in the proof of Theorem 9.
