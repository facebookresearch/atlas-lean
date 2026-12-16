# Cohomological Serre spectral sequence

For a Serre fibration $F\to E\xrightarrow{p}B$ over a path connected CW base with nonempty fibre and with coefficients in a commutative ring $R$, the first-quadrant cohomological spectral sequence has

$$
E_2^{s,t}=H^s(B;\mathcal H^t(F;R))\quad\Longrightarrow\quad H^{s+t}(E;R),
\qquad
d_r\colon E_r^{s,t}\longrightarrow E_r^{s+r,t-r+1}.
$$

The coefficient system $\mathcal H^t(F;R)$ uses the contravariance of fibre cohomology. The abutment is described by a decreasing filtration: $E_\infty^{s,n-s}\cong F^sH^n(E;R)/F^{s+1}H^n(E;R)$. In this filtration $F^sH^n(E;R)=\ker(H^n(E;R)\to H^n(p^{-1}(B^{(s-1)});R))$.

The cohomological sequence is built from cohomology of the filtered space, with its own coefficient action and extension problems. In particular, over a general ring it cannot be obtained merely by taking the algebraic dual of every group in the homological sequence.

## Depends on

- [Relative singular cohomology](../homology-cohomology/singular-cohomology-and-cup-products/relative-cohomology.md)
- [Cohomology with local coefficients](../homology-cohomology/local-coefficient-systems/cohomology-with-local-coefficients.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-and-cup-products/singular-cohomology-coefficients.md): the abutment and the fibre cohomology use coefficients in $R$, and restriction defines the fibre edge.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md): the inverse path action on cohomology defines the coefficient systems on the base.
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md): the cohomological differential increases total degree and moves towards larger base degree.
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): the decreasing filtration explains which groups on the limiting page assemble into $H^*(E;R)$.

## Proof depends on

- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md): the cohomology exact sequences of consecutive inverse images build the spectral sequence.
- [The cohomology long exact sequence of a pair](../homology-cohomology/singular-cohomology-and-cup-products/cohomology-long-exact-sequence-pair.md): relative cohomology of consecutive stages and the connecting maps give its first page and differential.

## Expansion

Use cohomological excision and the comparison over each
characteristic disk to split the first page into cellular cochains
on the base with fibre cohomology coefficients. Identify the first
differential with the cellular coboundary for the local system,
including pullback along the inverse paths. Verify that the abutment
filtration is by kernels of restriction and that its two edge maps
are induced by the projection and the inclusion of a fibre.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch4/), Chapter 4, pp. 100–101 and Theorem 29.2 for a Serre fibration and fibre cohomology coefficients.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, Theorem 1.14 for the cohomological construction with trivial action; §1.1, “Local Coefficients,” for the modification by monodromy.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
