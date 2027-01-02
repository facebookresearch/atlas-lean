# Fixed-point inversion of metastable phase coordinates

Order the $n\ge2$ reference phases and write $h=e-s$ for their vector of metastable free energies. Suppose $s$ is defined on the closed Euclidean ball $B_R$ of radius $R>0$ about zero in $\mathbb R^{n-1}$, and $e(\lambda)=e_0\mathbf 1+A\lambda$, where $e_0\in\mathbb R$, $\mathbf 1=(1,\ldots,1)\in\mathbb R^n$, and $A:\mathbb R^{n-1}\to\mathbb R^n$ is an injective linear map whose image $L$ is complementary to $\mathbb R\mathbf 1$. Let $P$ be projection onto $L$ along $\mathbb R\mathbf 1$, and let $A^{-1}:L\to\mathbb R^{n-1}$ be the inverse onto the parameter space. Suppose $A^{-1}Ps$ has Lipschitz constant at most $k<1$ on $B_R$. Let $W$ be an open neighborhood of zero in $L$ such that $\|A^{-1}(y+Ps(0))\|<(1-k)R$ for every $y\in W$. Then the map $\lambda\mapsto Ph(\lambda)$ is a homeomorphism from $\{\lambda\in B_R:Ph(\lambda)\in W\}$ onto $W$; its inverse at $y$ is the unique fixed point in $B_R$ of $\lambda\mapsto A^{-1}(y+Ps(\lambda))$.

## Depends on

- [Metastable free energy from the truncated contour pressure](zahradnik-metastable-free-energy.md)

## Proof depends on

None.

## Sources

- M. Zahradník, "An alternate version of Pirogov–Sinai theory", Communications in Mathematical Physics 93 (1984), 559–581, doi:10.1007/BF01212295, §1.10, proof of the phase-diagram theorem, equations (1.57)–(1.65), pp. 569–570.
