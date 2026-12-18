# Non-guessing nominal automaton

Let $\mathbb{A}$ be an infinite set of atoms (with decidable equality). A [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) $\mathcal{A} = (\Sigma, Q, I, F, \delta)$ over $\mathbb{A}$ is non-guessing if $\mathrm{supp}(q_0) = \emptyset$ for every initial state $q_0 \in I$ and

$$
\mathrm{supp}(q') \subseteq \mathrm{supp}(q) \cup \mathrm{supp}(a)
$$

for every transition $(q, a, q') \in \delta$, where $\mathrm{supp}(x)$ is the [least finite support](../../../../ComputerScience/programming-language-semantics/nominal-sets/supp.md) of $x$ (which exists because $\mathbb{A}$ is infinite). When $I = \emptyset$ or $\delta = \emptyset$, the corresponding condition holds vacuously.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 2.4, Definition 2.7 (p. 29:6).
