# Gutman's tree energy extremality theorem

Among trees with $n$ vertices, the energy $E=\sum_i|\lambda_i|$ (the graph factor in the neutral Hückel energy $n\alpha+\beta E$ for $\beta<0$, filled bonding and empty antibonding levels) is minimized uniquely by the star, $E=2\sqrt{n-1}$, and maximized uniquely by the path.

For a finite simple graph $G$ with adjacency eigenvalues $\lambda_i$ let $E(G)=\sum_i|\lambda_i|$. For every tree $T$ on $n\ge1$ vertices,

$$2\sqrt{n-1}=E(K_{1,n-1})\le E(T)\le E(P_n)=\sum_{j=1}^{n}\Big|2\cos\frac{\pi j}{n+1}\Big|.$$

For $n\ge4$ equality on the left holds iff $T\cong K_{1,n-1}$ and on the right iff $T\cong P_n$; for $n\le3$ the star and the path coincide.

## Context

Graduate quantum chemistry. In Hückel theory with $\beta<0$ and these occupations, the star is the least stabilized acyclic skeleton and the linear polyene the most stabilized. Gutman's proof introduced the quasi-order on trees by matching numbers, the standard method for energy comparisons of acyclic molecules.

## Depends on

- [Graph energy](graph-energy.md)

## Proof depends on

- [Coulson's integral formula for total π-electron energy](coulson-integral-formula-for-pi-electron-energy.md)
- [Sachs' coefficient theorem for molecular characteristic polynomials](sachs-coefficient-theorem.md)

## Proof sketch

For a tree, Sachs' theorem gives $\phi(T,x)=\sum_k(-1)^km(T,k)x^{n-2k}$, and Coulson's real integral formula becomes $E(T)=\frac2\pi\int_0^\infty x^{-2}\ln\big(\sum_km(T,k)x^{2k}\big)dx$. Hence if $m(T,k)\le m(T',k)$ for all $k$, then $E(T)\le E(T')$, strictly if some inequality is strict. All trees share $m(T,0)=1$ and $m(T,1)=n-1$; the star has $m(K_{1,n-1},k)=0$ for $k\ge2$, and every non-star tree has $m(T,2)>0$. For the path, induction with the recursion $m(T,k)=m(T-v,k)+m(T-u-v,k-1)$ for a leaf $v$ with neighbour $u$ shows $m(T,k)\le m(P_n,k)$ for all $k$; strictness for $T\not\cong P_n$ comes from $m(T,2)=\binom{n-1}2-\sum_v\binom{d_v}2$, as the path uniquely minimizes $\sum_vd_v^2$ among trees.

## Sources

- Ivan Gutman, *Acyclic systems with extremal Hückel π-electron energy*, Theoretica Chimica Acta 45(2) (1977) 79–87. <https://doi.org/10.1007/bf00552542>
- Ivan Gutman and Oskar E. Polansky, *Mathematical Concepts in Organic Chemistry*, Springer, 1986, Ch. 12, *Thermodynamic Stability of Conjugated Molecules*, pp. 135–154. <https://doi.org/10.1007/978-3-642-70982-1>
