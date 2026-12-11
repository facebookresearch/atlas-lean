# A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra

This node is still to be broken down. It covers the $p$-adic Lie theory that Sen's filtration theorem uses. Let $G$ be a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), $\operatorname{Lie}(G)$ its Lie algebra over $\mathbb{Q}_p$, and $\exp$ and $\log$ its exponential and logarithm near $1$. After replacing $G$ by $G(n_0)$ for some $n_0$, and $G(n)$ by $G(n_0 + n)$, one has $G = \exp\mathcal{L}$ for an order $\mathcal{L}$ of $\operatorname{Lie}(G)$ (a $\mathbb{Z}_p$-lattice closed under the bracket) with $[\mathcal{L}, \mathcal{L}] \subseteq p^3\mathcal{L}$ and $G(n) = \exp p^n\mathcal{L}$; then $(G : G(n)) = p^{nd}$ for all $n$, and for $r \le n + 1$ there are isomorphisms

$$G(n)/G(n+r) \xrightarrow{\ \log\ } p^n\mathcal{L}/p^{n+r}\mathcal{L} \xrightarrow{\ p^{-n}\ } \mathcal{L}/p^r\mathcal{L} \cong (\mathbb{Z}/p^r\mathbb{Z})^d. \qquad (1.65)$$

## Depends on

- [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-groups/lie-group.md), for $p$-adic Lie groups

## Proof depends on

- the $p$-adic Lie theory listed under Expansion

## Expansion

A good expansion states and links:

1. the Lie algebra $\operatorname{Lie}(G)$ of a $p$-adic Lie group, its exponential and logarithm on neighbourhoods of $0$ and $1$ (extending, for the series, [The p-adic exponential on a neighbourhood of zero](../../../../NumberTheory/p-adic-numbers/p-adic-exponential.md)), and orders $\mathcal{L}$ of $\operatorname{Lie}(G)$ on which $\exp$ is defined, each from a source read for it;
2. the statement above, (1.65), with the index $(G : G(n)) = p^{nd}$;
3. the facts that the proof of Fontaine–Ouyang's Lemma 1.94 uses: a subspace of $\operatorname{Lie}(G)$ stable under the adjoint action of $G$ is an ideal; for an ideal $I$ of $\mathcal{L}$ with $\mathcal{L}/I$ torsion free, $N = \exp I$ is a closed normal subgroup and $G/N$ is a $p$-adic Lie group filtered by $\exp p^n(\mathcal{L}/I)$; and such a group of dimension $0$ is trivial.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, the proof of Proposition 1.91, p. 35 ("By (1.63), we can replace $G$ by $G(n_0)$ for some fixed $n_0$ and $G(n)$ by $G(n_0 + n)$. Thus we can suppose $G = \exp \mathcal{L}$, where $\mathcal{L}$ is an order in the Lie algebra $\operatorname{Lie}(G)$ such that $[\mathcal{L}, \mathcal{L}] \subset p^3\mathcal{L}$ and that $G(n) = \exp p^n\mathcal{L}$. Then $(G : G(n)) = p^{nd}$ for all $n$, and for $r \le n + 1$, there are isomorphisms" (1.65)); the proof of Theorem 1.92, p. 36 ("each $M_n$ and hence $M$ is stable under the adjoint action of $G$ on $\mathcal{L}$. Hence $\mathbb{Q}_p M$, as a subspace of $\operatorname{Lie}(G)$, is stable under the adjoint action of $G$, hence is an ideal of $\operatorname{Lie}(G) = \mathbb{Q}_p\mathcal{L}$. As a result, $I$ is an ideal in $\mathcal{L}$. Let $N = \exp I$ and $\bar G = G/N$. Then $\bar G$ is a $p$-adic Lie group filtered by $\bar G(n) = \exp p^n\bar{\mathcal{L}}$ where $\bar{\mathcal{L}} = \mathcal{L}/I$", and Lemma 1.94, "$\dim \bar G = 0$, i.e., $\bar G = 1$").
