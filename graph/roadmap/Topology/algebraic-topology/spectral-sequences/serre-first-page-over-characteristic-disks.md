# The first page of the Serre filtration over characteristic disks

Let $\pi\colon X\to B$ be a fibration, a map with the homotopy lifting property with respect to all spaces, over a path-connected CW complex $B$, let $F$ be the fibre over the basepoint, let $G$ be an abelian group, and suppose that $\pi_1(B)$ acts trivially on $H_*(F;G)$ through [fibre transport](local-coefficient-monodromy.md). Write $B^p$ for the $p$-skeleton of $B$ and $X_p=\pi^{-1}(B^p)$, with $X_{-1}=\varnothing$. For a $p$-cell $e^p_\alpha$ of $B$ with characteristic map $\Phi_\alpha\colon D^p\to B^p$, let $\widetilde D^p_\alpha=\Phi_\alpha^*(X_p)$ be the pulled-back fibration over $D^p$ and $\widetilde S^{p-1}_\alpha$ its part over $S^{p-1}$.

Then the lifts $\widetilde\Phi_\alpha$ induce an isomorphism

$$\bigoplus_\alpha H_{p+q}(\widetilde D^p_\alpha,\widetilde S^{p-1}_\alpha;G)\xrightarrow{\ \cong\ }H_{p+q}(X_p,X_{p-1};G),$$

an orientation of the disk $D^p$ of a cell gives an isomorphism of $H_{p+q}(\widetilde D^p_\alpha,\widetilde S^{p-1}_\alpha;G)$ with $H_q(F;G)$, and together these give an isomorphism

$$H_{p+q}(X_p,X_{p-1};G)\cong H_p(B^p,B^{p-1};\mathbb Z)\otimes H_q(F;G),$$

one copy of $H_q(F;G)$ for each $p$-cell of $B$. Here the generator of $H_p(B^p,B^{p-1};\mathbb Z)$ given by a cell and the identification of its summand with $H_q(F;G)$ use the same orientation of $D^p$. Reversing it changes both signs, so the isomorphism stays the same. Changing only one of them changes the sign: for an interval with point fibres, this reverses the integral boundary of the edge.

## Depends on

- [Serre fibrations](../homotopy-theory/serre-fibration.md), for the lifting of homotopies along the fibration
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md), for the action of $\pi_1(B)$ on the homology of the fibre
- [CW complexes](../homotopy-theory/cw-complex.md)
- [Relative singular homology](../homology-cohomology/singular-homology/relative-homology.md)

## Proof depends on

- [Excision in relative singular homology](../homology-cohomology/excision.md), for the reduction to the cells and for the hemisphere comparisons.
- [The long exact sequence of a triple](../homology-cohomology/singular-homology/homology-long-exact-sequence-triple.md), for the boundary isomorphisms in the hemisphere decomposition.
- [The cellular chain complex](../homology-cohomology/cellular-chain-complex.md), for the splitting of $H_p(B^p,B^{p-1};\mathbb Z)$ into one $\mathbb Z$ per $p$-cell.

## Expansion

- Prove that $B^{p-1}$ is a deformation retract of a neighbourhood $N$ in $B^p$ (stated without proof in Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 11).
- Prove that the map induced by the $\widetilde\Phi_\alpha$ is an isomorphism: lifting a deformation of $N$ onto $B^{p-1}$ shows that $\pi^{-1}(N)$ has the homotopy type of $X_{p-1}$ through the inclusion, and excision then cuts out $X_{p-1}$ (Hatcher, 2010, §1.1, proof of Theorem 1.3, pp. 11–12).
- Prove that $H_{p+q}(\widetilde D^p,\widetilde S^{p-1};G)\cong H_q(\widetilde D^0;G)$ for a fibration $\widetilde D^p\to D^p$, where $\widetilde D^0$ is the part over the point $D^0_+$ at which the repeated splitting into hemispheres ends, by cutting the boundary sphere into two hemispheres, then the equator into two hemispheres, and so on down to dimension $0$: in each triple $(\widetilde D^k,\widetilde S^{k-1},\widetilde D^{k-1}_-)$ the total space over $D^k$ deforms onto the part over a lower hemisphere, by lifting the deformation of the disk, so the connecting map of the triple is an isomorphism, and excision compares each remaining pair with the next one (Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 12).
- Prove that $H_q(\widetilde D^0_\alpha;G)\cong H_q(F_\alpha;G)\cong H_q(F;G)$ for the fibre $F_\alpha=\widetilde\Phi_\alpha(\widetilde D^0_\alpha)$ over $\Phi_\alpha(D^0_+)$, the first isomorphism induced by $\widetilde\Phi_\alpha$, where fibre transport along a path from the basepoint gives the second isomorphism, which does not depend on the path since $\pi_1(B)$ acts trivially on $H_*(F;G)$ (Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 12).

A good expansion also links a page for fibrations with the homotopy lifting property with respect to all spaces, used here in place of Serre fibrations as in the source.

## Sources

- Allen Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, “The Serre Spectral Sequence” (unfinished online book), version of 7 March 2010, the author's file <https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf> read as the Internet Archive capture of 11 January 2025 <https://web.archive.org/web/20250111035949id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf> (SHA-256 d34a09b4559eade18dac2c01f6718d4689c5f565d9dc252c3a67de0167520eca): §1.1, Theorem 1.3 and its proof, pp. 8 and 11–12.
