# Regular separability of context-free word languages is undecidable

Given two context-free grammars $G,H$ over a common finite terminal alphabet $\Gamma$, no algorithm decides whether some regular language $R\subseteq\Gamma^*$ contains $L(G)$ and is disjoint from $L(H)$. Here $L(G)$ and $L(H)$ are the words derived from the respective start symbols, and regular means recognized by a finite word automaton.

The problem remains undecidable for disjoint input languages. For the reduction to trees, Kopczyński takes the grammars in Chomsky normal form, with productions $A\to BC$ or $A\to b$, and neither language containing a word of length less than two. His proof sketch for the starting problem encodes a machine computation in two languages: one checks alternating steps and the other the intervening steps. The two languages are regularly separable exactly when the machine halts on the initial configuration.

## Remarks

The source's claims beyond the statement above. Immediately before Theorem 3.1 in [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), Bojańczyk says the result “was shown even under the assumption that the input grammars are deterministic, see Theorem 4.6 in [?].” The reference for this strengthening is unresolved in that PDF.

## Depends on

- [Context-free grammars and their languages](../../../context-free-languages/grammars-and-pushdown-automata/context-free-languages.md)
- [Chomsky normal form](../../../context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md)
- [Regular word languages](../../../regular-languages/automata-and-expressions/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of the halting problem](../../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Chomsky normal form theorem](../../../context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/exists-chomsky-normal-form.md)

## Sources

- M. Bojańczyk, [“It is undecidable if two regular tree languages can be separated by a deterministic tree-walking automaton”](https://doi.org/10.3233/FI-2017-1551), *Fundamenta Informaticae* 154 (2017), 37–46; [arXiv:1703.04997v2](https://arxiv.org/pdf/1703.04997v2), Theorem 3.1.
- E. Kopczyński, [“Invisible pushdown languages”](https://doi.org/10.1145/2933575.2933579), LICS 2016, 867–872; [arXiv:1511.00289v1](https://arxiv.org/pdf/1511.00289v1), §2, Problem 2.2 and the following proof sketch (crediting Hunt and Szymanski–Williams), and the first paragraphs of §3 for the normal form and length restrictions.
