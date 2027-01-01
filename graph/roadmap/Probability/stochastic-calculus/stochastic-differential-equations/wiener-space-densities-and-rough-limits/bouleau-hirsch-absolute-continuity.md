# Bouleau-Hirsch absolute continuity criterion

A Wiener functional with one Malliavin derivative and almost surely invertible Malliavin covariance matrix has an absolutely continuous law.

**Theorem (Bouleau–Hirsch criterion).** Let $W$ be an isonormal Gaussian process on a real separable Hilbert space $H$, let $D$ be the Malliavin derivative and $\mathbb D^{1,2}$ the corresponding Sobolev space. Let $F=(F^1,\dots,F^m)$ with $F^i\in\mathbb D^{1,2}$ for $i=1,\dots,m$, and let $\gamma_F=\bigl(\langle DF^i,DF^j\rangle_H\bigr)_{i,j=1}^m$ be its Malliavin covariance matrix. If $\det\gamma_F>0$ almost surely, then the law of $F$ is absolutely continuous with respect to Lebesgue measure on $\mathbb R^m$.

## Expansion

Reduce to showing that the image of the restricted measure on the event of invertibility charges no Lebesgue-null set. Fix an orthonormal basis of $H$. Where $\gamma_F$ is invertible, the components of $DF^1,\dots,DF^m$ along finitely many basis vectors already have rank $m$, so some $m\times m$ minor in $m$ of the corresponding Gaussian coordinates is nonzero. Fix all other coordinates. For almost every choice of them, $F$ is a locally Sobolev map of these $m$ coordinates, and up to a null set $\mathbb R^m$ is a countable union of pieces on which it agrees with a Lipschitz map. On the part of a piece where the minor is nonsingular the area formula shows that the preimage of a Lebesgue-null set is null. Sum over the pieces and the countably many choices of coordinates, and integrate over the other coordinates by Fubini's theorem.

## Depends on

- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](../malliavin-calculus-and-rough-sdes/malliavin-derivative-and-sobolev-spaces.md)
- [Isonormal Gaussian process and Wiener chaoses](../malliavin-calculus-and-rough-sdes/isonormal-gaussian-process-and-wiener-chaos.md)

## Proof depends on

- [Malliavin derivative and Gaussian Sobolev spaces $\mathbb{D}^{k,p}$](../malliavin-calculus-and-rough-sdes/malliavin-derivative-and-sobolev-spaces.md)
- [Skorokhod divergence operator and Malliavin integration by parts](../malliavin-calculus-and-rough-sdes/skorokhod-divergence-and-malliavin-integration-by-parts.md)

## Sources

- N. Bouleau and F. Hirsch, Proprietes d'absolue continuite dans les espaces de Dirichlet et application aux equations differentielles stochastiques, Seminaire de Probabilites XX, Lecture Notes in Mathematics 1204, Springer (1986), 131-161, <https://doi.org/10.1007/BFb0075717>.
- D. Nualart, The Malliavin Calculus and Related Topics, 2nd ed., Springer (2006), Chapter 2, Theorem 2.1.2, <https://doi.org/10.1007/3-540-28329-3>.
