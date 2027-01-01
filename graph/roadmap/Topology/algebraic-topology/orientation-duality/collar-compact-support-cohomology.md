# Relative cohomology of a compact manifold as compactly supported cohomology of its interior

Let $M$ be a compact Hausdorff topological $n$-manifold with boundary, $n\ge 0$, and set $N=M\setminus\partial M$. Thus for $n>0$ the boundary is the locus with last coordinate zero in closed half-space charts, and for $n=0$ it is empty. Let $R$ be a commutative ring with unit and $k\ge 0$ an integer. Define $H_c^k(N;R)$ as the direct limit of the relative singular cohomology groups $H^k(N,N\setminus K;R)$ over compact subsets $K\subseteq N$ ordered by inclusion, with the transition map for $K\subseteq L$ induced by the inclusion of pairs $(N,N\setminus L)\to(N,N\setminus K)$. For each $K$, let $e_K:H^k(M,M\setminus K;R)\to H^k(N,N\setminus K;R)$ be the restriction isomorphism given by excision and let $r_K:H^k(M,M\setminus K;R)\to H^k(M,\partial M;R)$ be restriction along $(M,\partial M)\to(M,M\setminus K)$. The maps $r_K\circ e_K^{-1}$ induce an $R$-module isomorphism

$$
H_c^k(N;R)\longrightarrow H^k(M,\partial M;R).
$$

## Depends on

- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [Singular cohomology with coefficients in an abelian group](../homology-cohomology/singular-cohomology-coefficients.md)

## Proof depends on

- [The boundary of a compact topological manifold has a collar](compact-manifold-boundary-collar.md)
- [The cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md)

## Sources

- Allen Hatcher, *Algebraic Topology*, Cambridge University Press, 2002 (2015 corrected reprinting), §3.3, proof of Theorem 3.43, case B empty, p. 254.
