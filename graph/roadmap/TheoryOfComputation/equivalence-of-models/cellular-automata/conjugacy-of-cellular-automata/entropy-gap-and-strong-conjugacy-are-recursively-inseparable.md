# Higher entropy and strong conjugacy of one-sided automata are recursively inseparable

This node covers the recursive inseparability on which the undecidability of [conjugacy of one-dimensional cellular automata](conjugacy-of-cellular-automata-is-undecidable.md) rests.

**Statement.** Consider pairs $(F, G)$ of one-sided [cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) in dimension one, given by their local rules. Let $P$ be the set of pairs with $h(F) > h(G)$, and $Q$ the set of pairs in which $F$ and $G$ are strongly conjugate and $h(F) = h(G) = 0$, with $h$ the topological entropy. The sets $P$ and $Q$ are recursively inseparable: no set $R$ with $P \subseteq R$ and $R \cap Q = \emptyset$ is [decidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Expansion

A good expansion adds, from a settling source, pages for:

- the undecidability of nilpotency for one-sided one-dimensional automata of radius $1$ with a spreading state, the problem that the proof reduces, which the source states as its Theorem 1 and credits to Kari's 1992 paper and to Aanderaa and Lewis (p. 9);
- a fixed reversible one-sided automaton on $\{0, 1, 2\}^{\mathbb N}$ whose inverse has radius $1$ and whose entropy is $\tfrac12$ (source Section 3.2 and Proposition 5);
- the additivity of entropy under direct products (pp. 4–5);
- the uniform nilpotency of nilpotent one-sided automata (Proposition 3, which the source credits to Culik, Pachl and Yu);
- for a non-nilpotent automaton with a spreading state, a configuration whose orbit never shows that state (Proposition 4);
- the reversibility of injective one-sided automata, which the source credits to Hedlund;
- the two automata built from a nilpotency instance in the proof of Theorem 2, and their entropy gap or strong conjugacy in the two cases (pp. 9–11);
- the two-sided version, which the source says follows from the one-sided one (pp. 5 and 11).

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Theorem 2 with its proof, and Theorem 1 (pp. 9–11); Section 3.1 with Propositions 3 and 4 (pp. 5–6); Section 3.2 with Proposition 5 (pp. 6–7); the entropy of direct products (pp. 4–5).
