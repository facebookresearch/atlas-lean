# Euclidean division with a well-founded remainder relation

A Euclidean division structure on a nontrivial commutative ring $R$ with identity consists
of quotient and remainder functions $q,r:R\times R\to R$ and a well-founded relation
$\prec$ on $R$. The following requirements hold:

- $a=bq(a,b)+r(a,b)$ for all $a,b\in R$, and $q(a,0)=0$.
- For $b\ne0$, the remainder satisfies $r(a,b)\prec b$, even when the remainder is zero.
- For $b\ne0$, one never has $ab\prec a$.

Well-foundedness means that each nonempty subset has a $\prec$-minimal member. The
quotient and remainder are chosen operations; a natural-number-valued size function is
not part of the data.

## Sources

- Keith Conrad, [*Remarks about Euclidean Domains*](https://kconrad.math.uconn.edu/blurbs/ringtheory/euclideanrk.pdf), PDF of March 3, 2024, Definitions 1.1–1.2, p. 1, for classical natural-number-valued Euclidean functions.
- Thomas W. Judson, *Abstract Algebra: Theory and Applications*, chapter “Integral Domains,” [pinned PreTeXt, definition in the Euclidean domains subsection](https://github.com/twjudson/aata/blob/a2ee960cb1dd024b791bb745289beab69316e22f/src/domains.xml#L750-L776).
- Pinned formal statement: [EuclideanDomain](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/EuclideanDomain/Defs.lean#L74 "EuclideanDomain").
