# The acceptance concept marks one-counter words along paths

Fix the data defining $C_{\mathcal A}$ and its acceptance name $M$. Suppose $d\in C_{\mathcal A}^{\mathcal I}$. Let $v_1,\ldots,v_n$ be points of $\mathcal I$ with $n\ge 1$, $v_1=d$, and $(v_j,v_{j+1})\in x^{\mathcal I}$ for $1\le j<n$. For $1\le j\le n$, let $a_j\in\Sigma$ be the unique letter for which $v_j$ has an $(a_j,\mathsf c)$ self-loop. Then $v_n\in M^{\mathcal I}$ if and only if $a_1\cdots a_n\in L(\mathcal A)$.

For every nonempty word $w=a_1\cdots a_n$, this marking is realized on the chain with domain $\{0,\ldots,n-1\}$, with $x$-edges exactly $(j,j+1)$ for $0\le j<n-1$, and with the relation for $(a,b)$ consisting exactly of the loops $(j,j)$ for which $a_{j+1}=a$. Take all other role relations empty. Interpreting $M$ as $\{j\in\{0,\ldots,n-1\}:a_1\cdots a_{j+1}\in L(\mathcal A)\}$ makes $C_{\mathcal A}$ hold at $0$.

## Depends on

- [ALC with visibly pushdown path expressions](../alc-with-visibly-pushdown-path-expressions.md)
- [The acceptance concept for a one-counter language](one-counter-acceptance-concept.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, "Exploring non-regular extensions of propositional dynamic logic with description-logics features", Logical Methods in Computer Science 20(2), paper 7 (2024), doi:10.46298/lmcs-20(2:7)2024, arXiv:2307.09913v5, Section 3, Lemma 3.3, pp. 7:8–7:9.
