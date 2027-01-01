# A Lie filtration is eventually given by the exponential of a lattice in the Lie algebra

This node is still to be broken down. It covers the $p$-adic Lie theory that Sen's filtration theorem uses. Let $G$ be a $p$-adic Lie group of dimension $d > 0$ with a Lie filtration $(G(n))_{n \ge 1}$, as on [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), whose members form a fundamental system of neighbourhoods of $1$ (equivalently, since the $G(n)$ decrease inside the compact group $G(1)$, $\bigcap_n G(n) = \{1\}$; the defining identities alone also allow a constant chain, such as $G(n) = \mathbb{Z}_p$ for every $n$ in $G = \mathbb{Z}_p$, for which $(G : G(n)) = 1$), $\operatorname{Lie}(G)$ its Lie algebra over $\mathbb{Q}_p$, and $\exp$ and $\log$ its exponential and logarithm near $1$. After replacing $G$ by $G(n_0)$ for some $n_0$, and $G(n)$ by $G(n_0 + n)$, one has $G = \exp\mathcal{L}$ for an order $\mathcal{L}$ of $\operatorname{Lie}(G)$ (a $\mathbb{Z}_p$-lattice closed under the bracket) with $[\mathcal{L}, \mathcal{L}] \subseteq p^3\mathcal{L}$ and $G(n) = \exp p^n\mathcal{L}$; then $(G : G(n)) = p^{nd}$ for all $n$, and for $r \le n + 1$ there are isomorphisms

$$G(n)/G(n+r) \xrightarrow{\ \log\ } p^n\mathcal{L}/p^{n+r}\mathcal{L} \xrightarrow{\ p^{-n}\ } \mathcal{L}/p^r\mathcal{L} \cong (\mathbb{Z}/p^r\mathbb{Z})^d. \qquad (1.65)$$

## Depends on

- [Lie filtration of a p-adic Lie group](lie-filtration-of-a-p-adic-lie-group.md), for $(G(n))$
- [Lie group](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-groups/lie-group/lie-group.md), for $p$-adic Lie groups
- [The Lie algebra as the tangent space at the identity](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/tangent-space-at-the-identity.md), for $\operatorname{Lie}(G)=T_1G$
- [Lie algebra structure on the tangent space at the identity](../../../../Geometry/differential-geometry/differentiable-manifolds/lie-theory/lie-algebra-of-a-lie-group/lie-algebra-structure-at-the-identity.md), for the bracket over $\mathbb Q_p$
- [Full lattice in a p-adic vector space](full-p-adic-lattice.md), for the underlying module of an order

## Proof depends on

- The local exponential and logarithm and the filtration results listed under Expansion
- [Rescaling quotients of a p-adic lattice](rescaling-p-adic-lattice-quotients.md)
- [Coordinates on a quotient of a p-adic lattice](p-adic-lattice-quotient-coordinates.md)
- [Ideal of a Lie algebra](../../../../Algebra/nonassociative-algebras/lie-algebra-ideal.md), over $\mathbb Q_p$ and $\mathbb Z_p$ in the facts around Lemma 1.94
- [Quotient of a Lie algebra by an ideal](../../../../Algebra/nonassociative-algebras/finite-dimensional-lie-algebras/solvable-and-nilpotent-lie-algebras/quotient-lie-algebra.md), for $\mathcal L/I$ around Lemma 1.94

## Expansion

The local theory covers the exponential near $0$, its inverse logarithm near $1$, their power series (extending [the scalar case](../../../../NumberTheory/p-adic-numbers/p-adic-exponential.md)) and conditions for the exponential to be defined on an entire order.

In the proof of Proposition 1.91 the filtration admits a shift with $G=\exp\mathcal L$, $G(n)=\exp(p^n\mathcal L)$ and $[\mathcal L,\mathcal L]\subseteq p^3\mathcal L$. For this shifted filtration:

1. For every integer $n\ge 1$, $(G:G(n))=p^{nd}$.
2. For integers $n\ge 1$ and $1\le r\le n+1$, the logarithm induces the group isomorphism $G(n)/G(n+r)\to p^n\mathcal L/p^{n+r}\mathcal L$ in (1.65).

The facts around Lemma 1.94 are:

1. Every $\mathbb Q_p$-subspace of $\operatorname{Lie}(G)$ stable under the adjoint action of $G$ is a Lie ideal.
2. For a Lie ideal $I$ of the order $\mathcal L$ above with $\mathcal L/I$ torsion free over $\mathbb Z_p$, $N=\exp I$ is a closed normal subgroup of $G$, and $G/N$ is a $p$-adic Lie group with filtration $\exp(p^n(\mathcal L/I))$.
3. A group with this exponential-lattice description is trivial if its dimension is $0$.

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.4.1, the proof of Proposition 1.91, p. 35 (the reduction to $G = \exp\mathcal{L}$,
  and (1.65)); the proof of Theorem 1.92, p. 36 (the ideal $I$, $N = \exp I$ and $G/N$);
  and Lemma 1.94 (a filtered quotient of dimension $0$ is trivial). The source is a book draft only; no published
  version of these results is cited.
