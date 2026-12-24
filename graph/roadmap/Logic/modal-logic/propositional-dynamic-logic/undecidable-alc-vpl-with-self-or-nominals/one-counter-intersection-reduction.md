# Self-concept satisfiability detects a common nonempty one-counter word

Let $\mathcal A_1$ and $\mathcal A_2$ be deterministic one-counter automata over the same finite alphabet $\Sigma$, and fix the encoding data for their acceptance concepts $C_{\mathcal A_1}$ and $C_{\mathcal A_2}$. Use the same decorated roles and separator $x$ in both constructions, and use distinct acceptance names $M_1$ and $M_2$. The concept

$$
C_{\mathcal A_1}\sqcap C_{\mathcal A_2}\sqcap\exists x^*.(M_1\sqcap M_2)
$$

is satisfiable if and only if $L(\mathcal A_1)\cap L(\mathcal A_2)\cap\Sigma^+\ne\varnothing$, where $\Sigma^+$ consists of the nonempty words over $\Sigma$.

## Depends on

- [ALC with visibly pushdown path expressions](../alc-with-visibly-pushdown-path-expressions.md)
- [The acceptance concept for a one-counter language](one-counter-acceptance-concept.md)

## Proof depends on

- [The acceptance concept marks one-counter words along paths](one-counter-path-marking.md)

## Sources

- B. Bednarczyk, "Exploring non-regular extensions of propositional dynamic logic with description-logics features", Logical Methods in Computer Science 20(2), paper 7 (2024), doi:10.46298/lmcs-20(2:7)2024, arXiv:2307.09913v5, Section 3, Lemma 3.4, p. 7:9 (nonempty-word case).
