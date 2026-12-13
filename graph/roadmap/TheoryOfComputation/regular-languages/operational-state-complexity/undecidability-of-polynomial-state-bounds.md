# Undecidability of polynomial state bounds for intersection and marked concatenation

There is an effective sequence $C_1,C_2,\ldots$ of language operations with the following property. Each $C_i$ is an expression in $n_i\geq 2$ language variables: it concatenates at least two blocks, each the intersection of one or more distinct variables, using one fresh letter as the separator. Effective means that an algorithm, given $i\geq 1$, outputs the expression $C_i$.

No algorithm, given both $i$ and a polynomial $P$ with positive integer coefficients in $n_i$ variables, always halts and answers correctly whether

$$
\mathrm{sc}\bigl(C_i(L_1,\ldots,L_{n_i})\bigr)
\leq P\bigl(\mathrm{sc}(L_1),\ldots,\mathrm{sc}(L_{n_i})\bigr)
$$

holds for every tuple of regular languages $L_1,\ldots,L_{n_i}$. Here $\mathrm{sc}(L)$ counts the states of the smallest complete deterministic finite automaton accepting $L$. The decision is about an upper bound, not about equality with the worst-case state count.

## Proof idea

Salomaa, Salomaa and Yu use a reduction from Hilbert’s tenth problem: a decision procedure for the state-bound test would decide solvability of Diophantine equations. The negative solution of Hilbert’s tenth problem rules out that procedure.

## Depends on

- [Compositions of intersections and marked concatenation](intersection-and-marker-compositions.md)
- [Deterministic state complexity upper bound for a language operation](state-complexity-upper-bound.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Diophantine reduction for polynomial state bounds](diophantine-reduction-for-state-bounds.md)
- [Davis–Putnam–Robinson–Matiyasevich theorem](../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md), for the negative solution of Hilbert’s tenth problem.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, “Descriptional Complexity of Finite Automata – Selected Highlights”, *Fundamenta Informaticae* 191 (2024), 231–237, [doi:10.46298/fi.10876](https://doi.org/10.46298/fi.10876), [§4, Theorem 4.2, p. 235](https://arxiv.org/pdf/2301.03708v4#page=5), using Definition 4.1.
- Arto Salomaa, Kai Salomaa and Sheng Yu, “Undecidability of state complexity”, *International Journal of Computer Mathematics* 90 (2013), 1310–1320, [doi:10.1080/00207160.2012.704994](https://doi.org/10.1080/00207160.2012.704994), the original result; its [abstract](https://research.utu.fi/converis/portal/detail/Publication/3808860?lang=en_GB) identifies the arithmetic proof input.
- Yuan Gao, Nelma Moreira, Rogério Reis and Sheng Yu, “A Survey on Operational State Complexity”, *Journal of Automata, Languages and Combinatorics* 21, 251–310, [§5, pp. 37–38 of the author version](https://arxiv.org/pdf/1509.03254v1#page=37), for the reduction from Hilbert’s tenth problem.
- Jochen Koenigsmann, “Undecidability in number theory”, *Lecture Notes in Mathematics* 2111 (2014), 159–195, [§3.3, Theorem 3.6 and Corollary 3.7](https://arxiv.org/pdf/1309.0441v1#page=24), for the implication from the DPRM theorem to the unsolvability of Hilbert’s tenth problem.
