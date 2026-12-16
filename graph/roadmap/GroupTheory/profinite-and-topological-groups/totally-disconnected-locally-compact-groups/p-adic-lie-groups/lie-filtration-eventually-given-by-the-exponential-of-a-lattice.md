# A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra

This node is still to be broken down. It covers the $p$-adic Lie theory that Sen's filtration theorem uses. Let $G$ be a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), $\operatorname{Lie}(G)$ its Lie algebra over $\mathbb{Q}_p$, and $\exp$ and $\log$ its exponential and logarithm near $1$. After replacing $G$ by $G(n_0)$ for some $n_0$, and $G(n)$ by $G(n_0 + n)$, one has $G = \exp\mathcal{L}$ for an order $\mathcal{L}$ of $\operatorname{Lie}(G)$ (a $\mathbb{Z}_p$-lattice closed under the bracket) with $[\mathcal{L}, \mathcal{L}] \subseteq p^3\mathcal{L}$ and $G(n) = \exp p^n\mathcal{L}$; then $(G : G(n)) = p^{nd}$ for all $n$, and for $r \le n + 1$ there are isomorphisms

$$G(n)/G(n+r) \xrightarrow{\ \log\ } p^n\mathcal{L}/p^{n+r}\mathcal{L} \xrightarrow{\ p^{-n}\ } \mathcal{L}/p^r\mathcal{L} \cong (\mathbb{Z}/p^r\mathbb{Z})^d. \qquad (1.65)$$

## Depends on

- [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md), for $p$-adic Lie groups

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
  §1.4.1, the proof of Proposition 1.91, p. 35 (the reduction to $G = \exp\mathcal{L}$,
  and (1.65)); the proof of Theorem 1.92, p. 36 (the ideal $I$, $N = \exp I$ and $G/N$);
  and Lemma 1.94 (a filtered quotient of dimension $0$ is trivial).
