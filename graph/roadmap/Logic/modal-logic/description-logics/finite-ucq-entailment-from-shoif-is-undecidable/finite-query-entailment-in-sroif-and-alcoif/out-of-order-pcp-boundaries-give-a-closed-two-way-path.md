# Out-of-order PCP boundaries give a closed two-way path

**Lemma (Rudolph, proofs of Lemma 8 and Theorem 21).** Let $\mathcal I$ be a finite model of axioms (1)–(20) of the [knowledge base of a Post correspondence instance](../pcp-knowledge-base.md). Suppose that its domain is a single directed $\mathit{next}$-chain from $\mathit{start}^{\mathcal I}$ to $\mathit{end}^{\mathcal I}$. Order each of the two sets of word boundaries, marked by $\mathit{New}$ and $\mathit{New}'$ respectively, by its position along the chain. If the $\mathit{corr}$ bijection does not pair boundaries of equal rank in the two orders, then $\mathcal I$ satisfies the [two-way regular path query](two-way-regular-path-queries.md)

$$
\bigl(\mathit{corr}\cdot(\mathit{next})^+\cdot\mathit{corr}^{-}\cdot(\mathit{next})^+\bigr)(x,x).
$$

Here $x$ is a variable, $(\mathit{next})^+$ denotes one or more forward $\mathit{next}$ steps, $\mathit{corr}^{-}$ is the inverse role, and $\cdot$ denotes concatenation.

## Proof

Axioms (15)–(18) make $\mathit{corr}$ a bijection from the first boundary set to the second. If the images of the first set, listed in chain order, were increasing in the second set, the bijection would pair every boundary with one of equal rank. Thus there are boundaries $u_1,u_2$ in the first set, with $u_1$ earlier than $u_2$, whose images $v_1,v_2$ in the second set occur in the opposite order.

Start at $u_2$ and follow $\mathit{corr}$ to $v_2$. Take a nonempty forward $\mathit{next}$ path to $v_1$, follow $\mathit{corr}^{-}$ to $u_1$, and take a nonempty forward $\mathit{next}$ path back to $u_2$. By the semantics of [two-way regular path queries](two-way-regular-path-queries.md), this path witnesses the query with $x$ assigned to $u_2$.

## Depends on

- [The SHOIF knowledge base and the two queries of a Post correspondence instance](../pcp-knowledge-base.md)
- [Two-way regular path queries](two-way-regular-path-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; [AAAI proceedings PDF](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf): proof of Lemma 8 (boundary bijection and inversion, p. 252), Definition 14 and Theorem 15 (path-query semantics and reduction statement, p. 253), and proof of Theorem 21 (closed correspondence path, p. 254).
