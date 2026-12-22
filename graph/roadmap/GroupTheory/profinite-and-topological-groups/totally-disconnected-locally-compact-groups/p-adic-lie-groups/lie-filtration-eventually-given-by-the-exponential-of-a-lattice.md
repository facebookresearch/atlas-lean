# A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra

This node is still to be broken down. It covers the $p$-adic Lie theory that Sen's filtration theorem uses. Let $G$ be a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), whose members form a fundamental system of neighbourhoods of $1$ (equivalently, since the $G(n)$ decrease inside the compact group $G(1)$, $\bigcap_n G(n) = \{1\}$; the defining identities alone also allow a constant chain, such as $G(n) = \mathbb{Z}_p$ for every $n$ in $G = \mathbb{Z}_p$, for which $(G : G(n)) = 1$), $\operatorname{Lie}(G)$ its Lie algebra over $\mathbb{Q}_p$, and $\exp$ and $\log$ its exponential and logarithm near $1$. After replacing $G$ by $G(n_0)$ for some $n_0$, and $G(n)$ by $G(n_0 + n)$, one has $G = \exp\mathcal{L}$ for an order $\mathcal{L}$ of $\operatorname{Lie}(G)$ (a $\mathbb{Z}_p$-lattice closed under the bracket) with $[\mathcal{L}, \mathcal{L}] \subseteq p^3\mathcal{L}$ and $G(n) = \exp p^n\mathcal{L}$; then $(G : G(n)) = p^{nd}$ for all $n$, and for $r \le n + 1$ there are isomorphisms

$$G(n)/G(n+r) \xrightarrow{\ \log\ } p^n\mathcal{L}/p^{n+r}\mathcal{L} \xrightarrow{\ p^{-n}\ } \mathcal{L}/p^r\mathcal{L} \cong (\mathbb{Z}/p^r\mathbb{Z})^d. \qquad (1.65)$$

## Depends on


- [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md), for $p$-adic Lie groups
- [Full lattice in a p-adic vector space](full-p-adic-lattice.md)

## Proof depends on


- the $p$-adic Lie theory listed under Expansion
- [Rescaling quotients of a p-adic lattice](rescaling-p-adic-lattice-quotients.md)
- [Coordinates on a quotient of a p-adic lattice](p-adic-lattice-quotient-coordinates.md)

## Expansion

1. The [full-lattice definition](full-p-adic-lattice.md) specifies the underlying module of an order. The remaining prerequisites are the Lie algebra of a $p$-adic Lie group, its exponential near $0$ and inverse logarithm near $1$, their relation to the corresponding power series (extending [The p-adic exponential on a neighbourhood of zero](../../../../NumberTheory/p-adic-numbers/p-adic-exponential.md)), and the conditions on an order $\mathcal L$ under which the exponential is defined on all of $\mathcal L$.
2. [Rescaling](rescaling-p-adic-lattice-quotients.md) and [reduction in lattice coordinates](p-adic-lattice-quotient-coordinates.md) give the two additive identifications in (1.65). The remaining steps are the reduction after shifting the filtration to $G=\exp\mathcal L$ and $G(n)=\exp(p^n\mathcal L)$ with $[\mathcal L,\mathcal L]\subseteq p^3\mathcal L$, the index $(G:G(n))=p^{nd}$, and the proof that the logarithm induces a group isomorphism from $G(n)/G(n+r)$ to $p^n\mathcal L/p^{n+r}\mathcal L$ for integers $n\ge 1$ and $1\le r\le n+1$.
3. The remaining facts used around Lemma 1.94 are that a subspace of $\operatorname{Lie}(G)$ stable under the adjoint action of $G$ is a Lie ideal; that for an ideal $I$ of $\mathcal L$ with $\mathcal L/I$ torsion free, $N=\exp I$ is a closed normal subgroup and $G/N$ is a $p$-adic Lie group with filtration given by $\exp(p^n(\mathcal L/I))$; and that a group with this exponential-lattice description is trivial if its dimension is $0$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, the proof of Proposition 1.91, p. 35 (the reduction to $G = \exp\mathcal{L}$,
  and (1.65)); the proof of Theorem 1.92, p. 36 (the ideal $I$, $N = \exp I$ and $G/N$);
  and Lemma 1.94 (a filtered quotient of dimension $0$ is trivial). The source is a book draft only; no published
  version of these results is cited.
