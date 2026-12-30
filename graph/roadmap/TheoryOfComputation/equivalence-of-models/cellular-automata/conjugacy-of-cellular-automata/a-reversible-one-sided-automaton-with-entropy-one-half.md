# A reversible one-sided automaton with entropy one half

Let $Z$ be the one-sided [cellular automaton](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md) on $\{0, 1, 2\}^{\mathbb N}$ given by $Z(c)_i = \rho_{c_{i+1}}(c_i)$, where $\rho_0 = \rho_2$ is the permutation of $\{0, 1, 2\}$ that fixes $0$ and exchanges $1$ and $2$, and $\rho_1$ is the cyclic permutation $0 \mapsto 1 \mapsto 2 \mapsto 0$. Then $Z$ is reversible: its inverse is the automaton $c \mapsto \bigl(\pi_{c_{i+1}}(c_i)\bigr)_{i \in \mathbb N}$, where $\pi_0 = \pi_1 = \rho_0$ and $\pi_2$ is the cyclic permutation $0 \mapsto 2 \mapsto 1 \mapsto 0$, so that both $Z$ and $Z^{-1}$ have neighborhood $\{0, 1\}$. Its topological entropy is

$$
h\bigl(\{0, 1, 2\}^{\mathbb N}, Z\bigr) = \frac12 .
$$

## Depends on

- [Homomorphisms, conjugacy and entropy of cellular automata](homomorphisms-conjugacy-and-entropy-of-cellular-automata.md)

## Proof depends on

- [The entropy of a one-sided automaton of radius r is the growth rate of its trace of width r](entropy-of-a-one-sided-automaton-from-its-trace.md): the entropy of $Z$ from its trace of width $1$.

## Remarks

The source's claims beyond the statement above. Direct products of copies of $Z$ are reversible one-sided automata whose neighborhoods, and those of their inverses, are $\{0, 1\}$, with arbitrarily high entropy (p. 7).

## Sources

- J. Jalonen and J. Kari, *On the conjugacy problem of cellular automata*, Information and Computation 274 (2020), article 104531, [doi:10.1016/j.ic.2020.104531](https://doi.org/10.1016/j.ic.2020.104531) (not read; unverified); read in [arXiv:1906.00796v1](https://arxiv.org/abs/1906.00796v1), whose numbering and pages are used: Section 3.2 with the definition of the automaton and its inverse, and Proposition 5 with its proof (pp. 6–7).
