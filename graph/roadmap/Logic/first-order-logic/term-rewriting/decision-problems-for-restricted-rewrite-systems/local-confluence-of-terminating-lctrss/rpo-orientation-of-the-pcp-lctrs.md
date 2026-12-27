# The rules of the LCTRS of a binary Post correspondence instance are oriented by the recursive path ordering

Let $N \ge 1$, let $P = ((\alpha_1, \beta_1), \ldots, (\alpha_N, \beta_N))$ be a list of $N$ dominoes over $\{0, 1\}$ with nonempty words and $\alpha_i \neq \beta_i$ for at least one $i \in \{1, \ldots, N\}$, and let $\mathcal R_P$ be [the LCTRS of $P$](lctrs-of-a-binary-pcp-instance.md). Define the strict total precedence $\triangleright$ on the term symbols $\mathcal F_{te} \setminus \mathcal F_{th}$ by

$$
\mathsf{start} \triangleright \mathsf{test} \triangleright \mathsf{alpha} \triangleright \mathsf{beta} \triangleright \mathsf 1 \triangleright \mathsf 0 \triangleright \mathsf e \triangleright \top \triangleright \bot ,
$$

define the binary relation $\sqsupset_{\mathsf{Int}}$ on $\mathbb Z$ by

$$
x \sqsupset_{\mathsf{Int}} y \iff x > y \wedge x \ge 0 ,
$$

and let $\sqsupset_{\mathsf{Bool}}$ be any well-founded strict [partial ordering](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md) on $\mathbb B$. Then $\triangleright$ is a well-founded strict partial ordering on $\mathcal F_{te} \setminus \mathcal F_{th}$, $\sqsupset_{\mathsf{Int}}$ is a well-founded strict partial ordering on $\mathbb Z$, and $\ell \succ r\ [\varphi]$ holds in the resulting [recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss/recursive-path-ordering-for-lctrss.md) for every rule $\ell \to r\ [\varphi]$ of $\mathcal R_P$.

## Depends on

- [The LCTRS of a binary Post correspondence instance](lctrs-of-a-binary-pcp-instance.md)
- [Recursive path ordering for LCTRSs](recursive-path-ordering-for-lctrss/recursive-path-ordering-for-lctrss.md)
- [Logically constrained term rewriting system](../logically-constrained-term-rewriting-system.md)
- [Partially ordered set](../../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/partial-order.md)

## Proof depends on

None.

## Sources

- J. Schöpf, F. Mitterwallner and A. Middeldorp, "Confluence of Logically Constrained Rewrite Systems Revisited", in *Automated Reasoning (IJCAR 2024), Part II*, Lecture Notes in Computer Science 14740, Springer, 2024, pp. 298–316, [doi:10.1007/978-3-031-63501-4_16](https://doi.org/10.1007/978-3-031-63501-4_16); read in the publisher's open-access PDF, whose page numbers are used: Section 3, proof of Theorem 1, pp. 301–302, and References, item [12], p. 315.
- C. Kop and N. Nishida, "Term Rewriting with Logical Constraints", in P. Fontaine, C. Ringeissen and R. A. Schmidt (eds.), *Frontiers of Combining Systems (FroCoS 2013)*, Lecture Notes in Artificial Intelligence 8152, Springer, 2013, pp. 343–358, doi:10.1007/978-3-642-40885-4_24 (not read; unverified); read as the [authors' copy](https://www.cs.ru.nl/~cynthiakop/frocos13.pdf) with appendix and corrections, whose page numbers are used: Section 6.2, p. 15.
