# Ad-invariant polynomials on a Lie algebra

An $\operatorname{Ad}$-invariant polynomial of degree $k$ on a Lie algebra $\mathfrak{g}$ is a symmetric $k$-multilinear form on $\mathfrak{g}$ invariant under the adjoint action of the Lie group $G$, forming a commutative graded algebra $I^*(G) = \bigoplus_{k \ge 0} I^k(G)$.

Let $G$ be a Lie group with Lie algebra $\mathfrak{g}$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$. A symmetric $k$-multilinear form $P : \mathfrak{g}^k \to \mathbb{K}$ ($k \ge 0$) is **$\operatorname{Ad}(G)$-invariant** if for all $g \in G$ and all $X_1, \dots, X_k \in \mathfrak{g}$,

$$P(\operatorname{Ad}(g) X_1, \dots, \operatorname{Ad}(g) X_k) = P(X_1, \dots, X_k).$$

By polarization, $P$ is determined by the homogeneous degree-$k$ polynomial $X \mapsto P(X, \dots, X)$. Differentiating along $\exp(tY)$ yields the infinitesimal invariance identity

$$\sum_{j=1}^k P(X_1, \dots, [Y, X_j], \dots, X_k) = 0 \qquad (Y, X_1, \dots, X_k \in \mathfrak{g}).$$

Key examples are the elementary symmetric coefficients $\sigma_k$ of $\det(I + X)$ on $\mathfrak{gl}(r, \mathbb{C})$, the coefficients of $\det(I + X)$ on $\mathfrak{gl}(r, \mathbb{R})$ (whose odd-degree components vanish on $\mathfrak{so}(r)$), and the Pfaffian $\operatorname{Pf}$ of degree $m$ on $\mathfrak{so}(2m)$.

## Expansion

Statement prerequisites:

- [Lie group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

Proof prerequisites:

- [Lie group](../../../lie-theory/lie-groups/lie-group/lie-group.md)

## Sources

- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. II, Interscience, 1969, Ch. XII, §1, pp. 293–297.
- J. W. Milnor and J. D. Stasheff, [*Characteristic Classes*](https://doi.org/10.1515/9781400881826), Princeton University Press, 1974, Appendix C, pp. 297–299.
