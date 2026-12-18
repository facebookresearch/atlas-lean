# Residual nominal automaton

Let $\mathbb{A}$ be a set of atoms (with decidable equality). A [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ over $\mathbb{A}$ is residual if for every state $q \in Q$ there exists a finite word $w \in \Sigma^*$ such that $\mathcal{L}(q) = w^{-1}\mathcal{L}(\mathcal{A})$, where $\mathcal{L}(q)$ is the [language accepted from $q$](state-language.md), $\mathcal{L}(\mathcal{A})$ is the [language of $\mathcal{A}$](language.md), and the derivative (left quotient) of a language $L \subseteq \Sigma^*$ with respect to a word $u \in \Sigma^*$ is

$$
u^{-1} L = \{v \in \Sigma^* : u v \in L\}.
$$

When $Q = \emptyset$, the condition holds vacuously.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.4, Definitions 2.6 (p. 29:5) and 2.7 (p. 29:6).
