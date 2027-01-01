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

- [Relative singular cohomology](../homology-cohomology/relative-cohomology.md)
- [Cohomology with local coefficients](../homology-cohomology/cohomology-with-local-coefficients.md)
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Serre fibrations](../homotopy-theory/serre-fibration.md)
- [Singular cohomology with coefficients](../homology-cohomology/singular-cohomology-coefficients.md): the abutment and the fibre cohomology use coefficients in $R$, and restriction defines the fibre edge.
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md): the inverse path action on cohomology defines the coefficient systems on the base.
- [Spectral sequence pages and indexing](../../../CategoryTheory/homological-algebra/spectral-sequences/pages-and-indexing.md): the cohomological differential increases total degree and moves towards larger base degree.
- [Convergence and extensions](../../../CategoryTheory/homological-algebra/spectral-sequences/convergence-and-extensions.md): the decreasing filtration explains which groups on the limiting page assemble into $H^*(E;R)$.

## Proof depends on

- [Exact couples](../../../CategoryTheory/homological-algebra/spectral-sequences/exact-couples.md): the cohomology exact sequences of consecutive inverse images build the spectral sequence.
- [The cohomology long exact sequence of a pair](../homology-cohomology/cohomology-long-exact-sequence-pair.md): relative cohomology of consecutive stages and the connecting maps give its first page and differential.
- [Excision in relative singular cohomology](../../not-yet-classified/excision/is-iso-relative-singular-cohomology-exci.md): restriction isomorphisms for pairs of subspaces whose interiors cover the space.
- [Homotopy sequence of a Serre fibration](../stable-homotopy-theory/unstable-to-stable-and-serre-finiteness/fibration-homotopy-long-exact-sequence.md): the relative homotopy groups of a disk pullback with respect to a fibre.
- [Homology invariance under weak homotopy equivalences](../homology-cohomology/singular-homology/weak-equivalence-homology-isomorphism.md): the integral homology comparison for the inclusion of a fibre over a disk.
- [Cohomology invariance under integral homology equivalences of pairs](../../not-yet-classified/excision/is-iso-relative-cohomology-pullback-of-i.md): the corresponding pullback isomorphisms with coefficients in $R$.
- [Milnor exact sequence for complexes](../../../AlgebraicGeometry/grothendieck-topologies/first-pro-etale-cohomology/milnor-sequences-for-derived-limits.md): the comparison between cohomology of the derived inverse limit and the inverse limit of cohomology.
- [Mittag–Leffler vanishing](../../../RepresentationTheory/group-cohomology/continuous-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/mittag-leffler-towers-have-vanishing-lim-one.md): vanishing of $\varprojlim^1$ for towers with stabilising images.

## Expansion

Here $X_s=p^{-1}(B^{(s)})$ for $s\geq 0$ and $X_{-1}=\varnothing$.
Each $s$-cell $e$ has a chosen orientation and centre $b_e$.

- The comparison of degree $s+t$ cohomology of the pullback over a characteristic disk, relative to its boundary pullback, with $H^t(p^{-1}(b_e);R)$.
- The first-page identification of $H^{s+t}(X_s,X_{s-1};R)$ with the product of these fibre groups over all $s$-cells.
- The identification of $d_1$ with the cellular coboundary for $\mathcal H^t(F;R)$, including pullback along reversed paths.
- The cellular–singular comparison for these local coefficients on $B$, giving the stated $E_2$ page.
- The quasi-isomorphism from the singular cochains of $E$ to the derived inverse limit of the cochains of the $X_s$.
- The restriction isomorphisms $H^n(X_{s+1};R)\to H^n(X_s;R)$ for $s>n\geq 0$.
- Convergence to the filtration by kernels of restriction.
- The factorisation of $p^*$ through the base edge via $R\to\mathcal H^0(F;R)$, which assigns a constant function to each scalar.
- Restriction to a fibre as the fibre edge followed by evaluation at the corresponding point of $B$.

## Sources

- Haynes Miller, [*Lectures on Algebraic Topology II*](https://ocw.mit.edu/courses/18-906-algebraic-topology-ii-spring-2020/resources/mit18_906s20_ch4/), Chapter 4, pp. 100–101 and Theorem 29.2 for a Serre fibration and fibre cohomology coefficients.
- Allen Hatcher, [*Spectral Sequences in Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf), §1.2, Theorem 1.14 for the cohomological construction with trivial action; §1.1, “Local Coefficients,” for the modification by monodromy.
- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289.007), second edition, “The Leray–Serre spectral sequence I.”
