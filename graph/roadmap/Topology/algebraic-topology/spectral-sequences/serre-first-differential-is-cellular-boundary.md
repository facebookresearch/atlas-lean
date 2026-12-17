# The first differential of the Serre spectral sequence is the cellular boundary

Let $\pi\colon X\to B$ be a fibration, a map with the homotopy lifting property with respect to all spaces, over a path-connected CW complex $B$, let $F$ be the fibre over the basepoint, let $G$ be an abelian group, and suppose that $\pi_1(B)$ acts trivially on $H_*(F;G)$ through [fibre transport](local-coefficient-monodromy.md). Write $B^p$ for the $p$-skeleton of $B$ and $X_p=\pi^{-1}(B^p)$, with $X_{-1}=\varnothing$. Identify $H_{p+q}(X_p,X_{p-1};G)$ with $H_p(B^p,B^{p-1};\mathbb Z)\otimes H_q(F;G)$ as on the [first-page page](serre-first-page-over-characteristic-disks.md), in all degrees with one choice of orientation for the disk of each cell. This orientation determines both the generator of $H_p(B^p,B^{p-1};\mathbb Z)$ given by the cell and the identification of its summand with $H_q(F;G)$.

Under these identifications the connecting map

$$d^1\colon H_{p+q}(X_p,X_{p-1};G)\longrightarrow H_{p+q-1}(X_{p-1},X_{p-2};G)$$

of the triple $(X_p,X_{p-1},X_{p-2})$ is $\partial\otimes 1$, where $\partial\colon H_p(B^p,B^{p-1};\mathbb Z)\to H_{p-1}(B^{p-1},B^{p-2};\mathbb Z)$ is the cellular boundary map of $B$.

## Depends on

- [The first page of the Serre filtration over characteristic disks](serre-first-page-over-characteristic-disks.md)
- [The cellular chain complex](../homology-cohomology/cellular-chain-complex.md)
- [Fibre monodromy and local coefficients](local-coefficient-monodromy.md), for the action of $\pi_1(B)$ on the homology of the fibre

## Proof depends on

- [The long exact sequence of a triple](../homology-cohomology/singular-homology/homology-long-exact-sequence-triple.md), for the connecting maps compared.
- [Excision in relative singular homology](../homology-cohomology/excision.md), for the comparison over the cells of $B^{p-1}$.

## Expansion

- Prove that, on the summand of a $p$-cell $e^p_\alpha$, $d^1$ is the composite of the boundary map of the pair $(\widetilde D^p_\alpha,\widetilde S^{p-1}_\alpha)$ with the map induced by the lifted attaching map $\widetilde\varphi_\alpha$ (Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 12).
- Prove that this composite may be computed after deforming $\varphi_\alpha$ by a homotopy lifted to $\widetilde\varphi_\alpha$, and that, for $p\ge2$, $\varphi_\alpha$ can be so deformed that it sends a hemisphere of $S^{p-1}$ into $B^{p-2}$ (stated without proof in Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 12).
- Prove that, for $p\ge2$ and a $(p-1)$-cell $e^{p-1}_\beta$, $\varphi_\alpha$ can be homotoped further so that each of finitely many disjoint disks $D_i\subset S^{p-1}$ has its interior mapped homeomorphically onto $e^{p-1}_\beta$ while the points of $S^{p-1}$ outside these interiors land off $e^{p-1}_\beta$, and that, once each relative group of the disks $D_i$ and of the hemisphere is identified with $H_q(F;G)$, the excision map from the hemisphere's group to the sum over the $D_i$ is $x\mapsto(x,\dots,x)$ (stated without proof in Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 13).
- Prove that the comparison of fibre-homology summands induced by a base homeomorphism of $D^k$ with the specified fibre transport is the identity when the homeomorphism preserves orientation and minus the identity when it reverses orientation. This comparison is obtained by lifting the homotopy, through maps of pairs, from the identity or from the model reflection to the homeomorphism; an arbitrary lift of the homeomorphism need not induce it. The orientation-reversing case reduces to reversing the interval $D^1$ and reading off the sign from the exact sequence of the pair $(\widetilde D^1,\widetilde S^0)$ (Hatcher, 2010, §1.1, proof of Theorem 1.3, p. 13).

A good expansion also links a page for fibrations with the homotopy lifting property with respect to all spaces.

## Sources

- Allen Hatcher, *Spectral Sequences in Algebraic Topology*, Chapter 1, “The Serre Spectral Sequence” (unfinished online book), version of 7 March 2010, the author's file <https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf> read as the Internet Archive capture of 11 January 2025 <https://web.archive.org/web/20250111035949id_/https://pi.math.cornell.edu/~hatcher/SSAT/SSch1.pdf> (SHA-256 d34a09b4559eade18dac2c01f6718d4689c5f565d9dc252c3a67de0167520eca): §1.1, proof of Theorem 1.3, pp. 12–13.
