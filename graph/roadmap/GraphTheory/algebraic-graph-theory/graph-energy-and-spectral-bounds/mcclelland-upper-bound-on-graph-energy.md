# McClelland's upper bound on graph and π-electron energy

For a graph with $n$ vertices and $m$ edges the energy satisfies $\sqrt{2m+n(n-1)|\det A|^{2/n}}\le E(G)\le\sqrt{2mn}$; the upper bound is attained only by edgeless graphs and perfect matchings $\tfrac n2K_2$.

Let $G$ be a finite simple graph with $n\ge1$ vertices, $m$ edges, adjacency matrix $A$ with eigenvalues $\lambda_1,\dots,\lambda_n$, and energy $E(G)=\sum_i|\lambda_i|$. Then

$$\sqrt{2m+n(n-1)\,|\det A|^{2/n}}\;\le\;E(G)\;\le\;\sqrt{2mn}.$$

Equality in the upper bound holds iff $m=0$ or $G\cong\tfrac n2K_2$ (a perfect matching, $n$ even). Equality in the lower bound holds iff $n\le2$, or $m=0$, or $G\cong\tfrac n2K_2$.

## Context

Graduate quantum chemistry. In Hückel theory, for $\beta<0$, the total $\pi$-electron energy of a neutral molecule whose $n$ electrons doubly fill the bonding levels, leave the antibonding levels empty and occupy the nonbonding orbitals once each is $n\alpha+\beta E(G)$; McClelland's bounds estimate it from $n$, $m$ and $\det A$ alone, and the upper bound is the starting point for the sharper Koolen–Moulton bound.

## Depends on

- [Graph energy](graph-energy.md)

## Proof depends on

None.

## Proof sketch

For $n=1$, both bounds are equalities since the only adjacency eigenvalue is zero. Assume $n\ge2$. Upper bound: Cauchy–Schwarz gives $E^2\le n\sum_i\lambda_i^2=n\operatorname{tr}A^2=2mn$, with equality iff all $|\lambda_i|$ equal some $c$. Then $A^2=c^2I$: every vertex has degree $c^2$ and distinct vertices have no common neighbour, which forces degree $0$ or $1$ everywhere, i.e. $m=0$ or $\tfrac n2K_2$. Lower bound: $E^2=\sum_i\lambda_i^2+\sum_{i\ne j}|\lambda_i||\lambda_j|=2m+\sum_{i\ne j}|\lambda_i\lambda_j|$, and AM–GM over the $n(n-1)$ ordered pairs gives $\sum_{i\ne j}|\lambda_i\lambda_j|\ge n(n-1)\big(\prod_i|\lambda_i|^{2(n-1)}\big)^{1/(n(n-1))}=n(n-1)|\det A|^{2/n}$. For $n=2$ the AM–GM step is an identity. For $n\ge3$ equality needs all pairwise products equal; if one $\lambda_i$ vanishes all products vanish, so at most one eigenvalue is nonzero and $\operatorname{tr}A=0$ gives $m=0$; otherwise all $|\lambda_i|$ are equal and the upper-bound analysis applies.

## Sources

- B. J. McClelland, *Properties of the Latent Roots of a Matrix: The Estimation of π-Electron Energies*, The Journal of Chemical Physics 54(2) (1971) 640–643. <https://doi.org/10.1063/1.1674889>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, Ch. 12, *Thermodynamic Stability of Conjugated Molecules*, pp. 135–154. <https://doi.org/10.1007/978-3-642-70982-1>
