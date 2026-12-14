# A test term of the LCTRS of a binary Post correspondence instance rewrites to ⊤ if its number represents a solution and to ⊥ otherwise

Let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ and $\mathcal R_P$ be as on [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md), and let $n > 0$ be an integer. If $n$ [represents](number-of-an-index-string.md) a string $i_0 i_1 \cdots i_k$ over $\{1, \ldots, N\}$ such that $\alpha_{i_0} \alpha_{i_1} \cdots \alpha_{i_k} = \beta_{i_0} \beta_{i_1} \cdots \beta_{i_k}$, so that the dominoes $(\alpha_{i_0}, \beta_{i_0}), \ldots, (\alpha_{i_k}, \beta_{i_k})$ form a [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md) of $P$, then

$$
\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to_{\mathcal R_P}^* \top .
$$

Otherwise $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to_{\mathcal R_P}^* \bot$. Here $n$ is the integer value, and $\top$ and $\bot$ are the term constants of sort $\mathsf{PCP}$ of $\mathcal R_P$.

## Remarks

The source states: "By construction of the rules for $\mathsf{test}$, $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to^* \top$ if $n$ represents a solution of $P$ and $\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \to^* \bot$ if $n$ does not represent a solution of $P$." (p. 302). The page states it for $n > 0$, the values of $n$ in the constrained critical pair that the sentence follows, "$\mathsf{test}(\mathsf{alpha}(n), \mathsf{beta}(n)) \approx \mathsf{test}(\mathsf{alpha}(m), \mathsf{beta}(m))\ [n > 0 \wedge m > 0]$" (p. 302).

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [The number of a string over the indices 1 to N](number-of-an-index-string.md)
- [PCP solution](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/is-solution.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)

## Proof depends on

- [Every natural number is the number of exactly one string over the indices 1 to N](numbering-of-index-strings-is-bijective.md)

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, p. 302.
