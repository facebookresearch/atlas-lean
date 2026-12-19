# Universality of nominal automata is undecidable

Let $\mathbb{A}$ be a countably infinite set of atoms (with decidable equality). Equip the type of encoded nominal automata $c = (\sigma, o, I_{\mathrm{idx}}, F_{\mathrm{idx}}, T)$ (as in [finite representations of nominal automata](exists-encoded-nominal-automaton.md)) with its standard primitive-recursive encoding of nested tuples and lists of natural numbers into $\mathbb{N}$. For each encoding $c$, let $\mathcal{A}_c$ be the denoted [nondeterministic nominal automaton](nominal-automata-and-residual-nominal-automata.md) over $\mathbb{A}$ with alphabet $\Sigma_c$ and [language](language.md) $\mathcal{L}(\mathcal{A}_c)$. Then the universality predicate $c \mapsto (\mathcal{L}(\mathcal{A}_c) = \Sigma_c^*)$ (including encodings with empty alphabet, where $\Sigma_c^* = \{\varepsilon\}$) is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, pp. 29:1–29:28, doi:10.46298/lmcs-18(1:29)2022 (arXiv:1910.11666v7): Section 5, opening paragraph (p. 29:15), stating undecidability of universality for nondeterministic nominal automata and citing M. Bojańczyk (2019) (not read; unverified), without proof.
