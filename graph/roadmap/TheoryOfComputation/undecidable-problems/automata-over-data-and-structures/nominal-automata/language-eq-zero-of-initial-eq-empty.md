# The empty automaton accepts the empty language

Let $\mathbb{A}$ be a set of atoms (with decidable equality) and $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ a [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) over $\mathbb{A}$. If $\mathcal{A}$ has no initial states ($I = \emptyset$), then its [language](language.md) is empty: $\mathcal{L}(\mathcal{A}) = \emptyset$. This holds for arbitrary $\Sigma$, $Q$, $F$, and $\delta$, including empty $\Sigma$ or empty $Q$.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.4, Definition 2.4 (p. 29:5), and Section 5, proof of Proposition 5.1 (p. 29:16, first bullet).
