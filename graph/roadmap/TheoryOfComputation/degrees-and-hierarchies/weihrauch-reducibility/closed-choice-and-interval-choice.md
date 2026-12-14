# Closed choice and interval choice

Choice problems ask for a point of a non-empty closed set that is given only by negative information, an enumeration of open balls exhausting its complement. Their variants are the yardsticks of the Weihrauch lattice.

**Negative information.** Let $(X, d, \alpha)$ be a computable metric space, with basic open balls $B_{\langle n, \langle i, k\rangle\rangle} = B(\alpha(n), \tfrac{i}{k+1})$ indexed through the Cantor pairing. Let $\mathcal A(X)$ be the set of closed subsets of $X$ and represent it by

$$
\psi_-(p) = X \setminus \bigcup_{n \in \mathbb N} B_{p(n)} ;
$$

the represented space $(\mathcal A(X), \psi_-)$ is written $\mathcal A_-(X)$. Its computable points are the *co-c.e. closed* sets.

**Definition.** Let $X$ be a [computable metric space](computable-metric-space.md). Use the [Cauchy representation](cauchy-representation.md) on $X$.

1. The *choice problem* of $X$ is $\mathrm C_X :\subseteq \mathcal A_-(X) \rightrightarrows X$, $A \mapsto A$, with $\operatorname{dom}(\mathrm C_X) = \{ A : A \neq \emptyset \}$: given a name of a non-empty closed set, find a point of it.
2. *Connected choice* $\mathrm{CC}_X$ is $\mathrm C_X$ restricted to non-empty connected closed sets.
3. *Interval choice* is $\mathrm C_I :\subseteq \mathcal A_-[0,1] \rightrightarrows [0,1]$, $A \mapsto A$, with $\operatorname{dom}(\mathrm C_I) = \{ [a,b] : 0 \le a \le b \le 1 \}$.

The non-empty connected closed subsets of $[0,1]$ are exactly the intervals $[a,b]$ with $0 \le a \le b \le 1$, so $\mathrm{CC}_{[0,1]}$ and $\mathrm C_I$ are the same problem. Degenerate intervals $a = b$ are allowed; restricting to $a < b$ gives a different problem, proper interval choice. Choice on $\mathbb N$ (with the discrete metric) is $\mathrm C_{\mathbb N}$: from an enumeration of the complement of a non-empty $A \subseteq \mathbb N$, find an element of $A$.

## Depends on

- [Computable metric space](computable-metric-space.md)
- [Represented space](represented-space.md)
- [Cauchy representation](cauchy-representation.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)

## Proof depends on

None.

## Sources

- [V. Brattka, G. Gherardi and A. Pauly, *Weihrauch Complexity in Computable Analysis*, arXiv:1707.03202v4, 7 December 2018](https://arxiv.org/abs/1707.03202v4): Definition 2.8 and the representation ψ₋ after it (pp. 6–7); Definition 7.1 (p. 20); Definition 7.4, item 2 (connected choice), p. 21. Published in V. Brattka and P. Hertling (eds.), *Handbook of Computability and Complexity in Analysis*, Springer, 2021, pp. 367–417, [doi:10.1007/978-3-030-59234-9_11](https://doi.org/10.1007/978-3-030-59234-9_11); numbering and pages were checked in arXiv v4 only.
- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*, arXiv:0905.4685v4](https://arxiv.org/abs/0905.4685v4): Definition 3.1, items 2–4, and the description of ψ₋ after it (p. 12). Published in Bull. Symbolic Logic 17(1) (2011) 73–117, [doi:10.2178/bsl/1294186663](https://doi.org/10.2178/bsl/1294186663); numbering and pages were checked in arXiv v4 only.
