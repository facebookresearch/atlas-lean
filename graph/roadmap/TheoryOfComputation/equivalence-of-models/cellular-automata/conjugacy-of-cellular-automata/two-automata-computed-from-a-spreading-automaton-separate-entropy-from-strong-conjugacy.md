# Two automata computed from a spreading automaton have an entropy gap or are strongly conjugate

**Statement.** There is a single algorithm that, given the local rule of any one-sided [cellular automaton](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) $H$ on $B^{\mathbb N}$ with neighborhood $\{0, 1\}$ and a spreading state $q$, computes two one-sided cellular automata $F$ and $G$ on a common configuration space $(A \times B)^{\mathbb N}$, where the finite alphabet $A$ depends only on $|B|$, such that:

- if $H$ is not nilpotent, then $h(F) > h(G)$;
- if $H$ is nilpotent, then $F$ and $G$ are strongly conjugate and $h(F) = h(G) = 0$.

Here $q$ being *spreading* means that the local rule of $H$ gives $q$ on every neighborhood pattern containing $q$; $h$ is the topological entropy; and $H$ is *nilpotent* if every configuration $c$ satisfies $H^n(c) = q^\omega$ for some $n \in \mathbb N$, where $q^\omega$ is the constant configuration.

## Expansion

A good expansion adds, from a settling source, pages for:

- the additivity of the entropy over direct products, which the source derives from its definition (pp. 4–5);
- the vanishing of the entropy of the identity automaton and of nilpotent automata (pp. 10–11);
- the reversibility of direct products of reversible one-sided automata whose inverses have neighborhood $\{0, 1\}$, with inverses of the same kind (pp. 7 and 9);
- the bijectivity of injective one-sided automata, for which the source cites Hedlund (pp. 4 and 10).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)

## Proof depends on

- [A reversible one-sided automaton with entropy one half](a-reversible-one-sided-automaton-with-entropy-one-half.md): the automaton $Z$, whose direct products drive one track of $F$.
- [The entropy of a one-sided automaton of radius r is the growth rate of its trace of width r](entropy-of-a-one-sided-automaton-from-its-trace.md): the entropy bounds for automata with neighborhood $\{0, 1\}$.
- [A non-nilpotent one-sided automaton has an orbit that never shows its spreading state](a-non-nilpotent-automaton-has-an-orbit-avoiding-its-spreading-state.md): a configuration whose orbit under a non-nilpotent $H$ never shows $q$.
- [Factors and subsystems of cellular automata do not increase entropy](factors-and-subsystems-do-not-increase-entropy.md): conjugate automata have the same entropy.
- [Nilpotent one-sided automata are uniformly nilpotent](nilpotent-one-sided-automata-are-uniformly-nilpotent.md): a uniform number of steps after which a nilpotent $H$ reaches $q^\omega$.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: the construction of $F$ and $G$ and the proof of the two cases, in the proof of Theorem 2 (pp. 9–11); Section 2.2 on reversibility (p. 4).
- G. A. Hedlund, *Endomorphisms and automorphisms of the shift dynamical system*, Mathematical Systems Theory 3(4) (1969), 320–375 (not read; unverified), which Jalonen and Kari cite for the bijectivity of injective automata (pp. 4 and 10).
