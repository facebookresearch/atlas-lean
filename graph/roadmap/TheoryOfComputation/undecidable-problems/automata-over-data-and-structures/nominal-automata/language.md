# Language of a nominal automaton

Let $\mathbb{A}$ be a set of atoms (with decidable equality) and $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ a [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) over $\mathbb{A}$. The language $\mathcal{L}(\mathcal{A}) \subseteq \Sigma^*$ accepted by $\mathcal{A}$ is the set of finite words $w \in \Sigma^*$ such that $\delta^*(I, w) \cap F \neq \emptyset$, where $\delta^*$ is the extended transition map defined recursively on subsets $S \subseteq Q$ by $\delta^*(S, \varepsilon) = S$ for the empty word $\varepsilon$ and

$$
\delta^*(S, a w) = \delta^*(\{q'' \in Q : \exists q' \in S,\ (q', a, q'') \in \delta\}, w)
$$

for $a \in \Sigma$ and $w \in \Sigma^*$. This is the language accepted by the underlying nondeterministic automaton over $\Sigma$ with states $Q$, initial states $I$, final states $F$, and transition relation $\delta$ (with no finiteness requirement on $\Sigma$ or $Q$).

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.4, Definition 2.4 (p. 29:5).
