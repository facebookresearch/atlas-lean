# Universality of residual nominal automata is decidable

Let $\mathbb{A}$ be a countably infinite set of atoms (with decidable equality). Equip the type of encoded nominal automata $c = (\sigma, o, I_{\mathrm{idx}}, F_{\mathrm{idx}}, T)$ (as in [finite representations of nominal automata](exists-encoded-nominal-automaton.md)) with its standard primitive-recursive encoding of nested tuples and lists of natural numbers into $\mathbb{N}$, and let $\mathcal{A}_c$ denote the [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) over $\mathbb{A}$ represented by $c$, with alphabet $\Sigma_c$ and [language](language.md) $\mathcal{L}(\mathcal{A}_c)$. There exists a predicate $P$ on encoded nominal automata that is [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md) and satisfies

$$
P(c) \iff \mathcal{L}(\mathcal{A}_c) = \Sigma_c^*
$$

for every encoded nominal automaton $c$ whose denoted automaton $\mathcal{A}_c$ is [residual](is-residual.md). The restriction to residual automata is stated as a promise problem: $P$ is unconstrained on encodings whose denoted automaton is not residual.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 5, Proposition 5.1 (pp. 29:15–29:16).
