# Kronheimer–Mrowka spectral sequence for reduced Khovanov cohomology

**Theorem (Kronheimer–Mrowka, Theorem 8.12).** Let $K\subset S^3$ be an unoriented link, let $x\in K$ be a marked point, and let $v$ be a nonzero normal vector to $K$ at $x$. Write $\overline K$ for the mirror link with the corresponding marked point. There is a spectral sequence of abelian groups with second page

$$
E_2\cong\widetilde{\operatorname{Kh}}(\overline K;\mathbb Z),
$$

where the right-hand side is integral reduced Khovanov cohomology taken as an ungraded abelian group. As such it is independent, up to isomorphism, of the choice of orientations on the components. The spectral sequence abuts to $I^\natural(K)$, the reduced singular instanton homology with the specified marking.

For a diagram whose marked point is away from the crossings, every complete smoothing is an unlink with one marked circle. The first page is the direct sum of the reduced instanton groups of these unlinks. Each unmarked circle contributes a tensor factor given by the free abelian group $V=\mathbb Z v_-\oplus\mathbb Z v_+$, and the marked circle contributes $Q=V/\langle v_-\rangle$. The first differential sums the signed saddle maps between smoothings that differ at one crossing: it uses the ordinary merge and split maps away from the marked circle, and the reduced merge $\nabla_r:V\otimes Q\to Q$ or reduced split $\Delta_r:Q\to V\otimes Q$ for saddles involving that circle. Here tensor products are over $\mathbb Z$, with the marked factor ordered last. The instanton differential decreases the number of $1$-resolutions. Mirroring exchanges the two smoothing labels at each crossing, so in the mirror diagram these edges increase the number of $1$-resolutions, as required for the Khovanov cochain differential. The resulting first-page complex is the reduced Khovanov complex of the mirror with its bigrading forgotten. The cube uses the same marked smoothings regardless of any orientations chosen on the components of $K$: the orientations of the smoothing circles and their saddle cobordisms come from a checkerboard coloring of the diagram, not from an orientation of $K$.

## Depends on

- [Reduced singular instanton homology of a marked link](reduced-singular-instanton-homology.md)
- [Reduced Khovanov homology of a based link](reduced-khovanov-homology.md)

## Proof depends on

- [Reduced singular instanton homology of the unlink](reduced-instanton-homology-of-the-unlink.md)
- [Cube of resolutions and merge/split edge maps](cube-of-resolutions-and-edge-maps.md)

## Sources

- P. B. Kronheimer and T. S. Mrowka, *Khovanov homology is an unknot-detector*, Publ. Math. Inst. Hautes Études Sci. 113 (2011), 97–208, [doi:10.1007/s10240-010-0030-y](https://doi.org/10.1007/s10240-010-0030-y); [arXiv:1005.4346v1](https://arxiv.org/pdf/1005.4346v1), §8.1, pp. 110–111 (resolution cube, checkerboard orientations, and comparison without the bigrading); §8.6, pp. 120–121 (mirror convention); §8.7, pp. 121–122, especially Theorem 8.12 (reduced first-page complex and abutment).
