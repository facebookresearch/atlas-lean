# Bennequin's theorem on the tightness of standard contact $\mathbb{R}^3$ and $S^3$

The standard contact structures on $\mathbb R^3$ and the three-sphere $S^3$ contain no overtwisted disk, establishing that tight and overtwisted contact structures are genuinely distinct in dimension three.

1. The standard contact Euclidean space $(\mathbb R^3, \xi_{\mathrm{std}} = \ker(dz - y\,dx))$ is **tight**: it contains no embedded overtwisted disk.

2. The standard contact $3$-sphere $(S^3, \xi_{\mathrm{std}})$, defined as the field of complex tangencies $TS^3 \cap J_0(TS^3)$ of the unit sphere $S^3 \subset \mathbb C^2$ with standard contact form

    $$
    \alpha_{\mathrm{std}} = \frac{1}{2}\sum_{j=1}^2 (x_j\,dy_j - y_j\,dx_j)\big|_{S^3},
    $$

    is **tight**.

Because $(\mathbb R^3, \xi_{\mathrm{std}})$ is contactomorphic to $(S^3 \setminus \{\mathrm{pt}\}, \xi_{\mathrm{std}})$ and every compact embedded disk in $S^3$ misses at least one point, tightness of $(\mathbb R^3, \xi_{\mathrm{std}})$ and tightness of $(S^3, \xi_{\mathrm{std}})$ are equivalent. In contrast, the overtwisted contact structure $\ker(\cos r\,dz + r\sin r\,d\theta)$ on $\mathbb R^3$ is homotopic to $\xi_{\mathrm{std}}$ as a $2$-plane field yet is not contactomorphic to it.

## Depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)

## Proof depends on

- [Contact manifolds, contact structures, and contactomorphisms](contact-manifold-and-contact-structure.md)
- [Overtwisted disks and the tight versus overtwisted dichotomy](tight-and-overtwisted-contact-three-manifolds.md)

## Expansion

An expansion of Bennequin's tightness theorem separates:

- **Transverse knots and Alexander's braid theorem in $(\mathbb R^3, \xi_{\mathrm{std}})$:** putting any transverse knot into closed braid position around the $z$-axis while tracking its self-linking number $\operatorname{sl}(K) = w - b$ (writhe minus braid index);
- **Braid-foliation analysis of a spanning Seifert surface** $\Sigma$: Birman–Menasco / Bennequin reduction of the singular foliation induced by the open-book pages $\{\theta = \text{const}\}$ on $\Sigma$, establishing Bennequin's inequality $\operatorname{sl}(K) \le -\chi(\Sigma)$ (Bennequin 1983; Geiges, §4.6);
- **Deduction of tightness:** since $\partial D_{\mathrm{OT}}$ has $\operatorname{tb}(\partial D_{\mathrm{OT}}) = 0$ and $\operatorname{rot}(\partial D_{\mathrm{OT}}) = 0$, its transverse push-off is a transverse unknot bounding the disk $D_{\mathrm{OT}}$ with self-linking number $\operatorname{sl} = \operatorname{tb} - \operatorname{rot} = 0 > -1$, contradicting Bennequin's inequality $\operatorname{sl}(K) \le -\chi(D_{\mathrm{OT}}) = -1$.

## Sources

- D. Bennequin, *Entrelacements et équations de Pfaff*, Astérisque 107–108 (1983), 87–161, Théorème 3, [Numdam](https://www.numdam.org/item/AST_1983__107-108__87_0/).
- H. Geiges, *An Introduction to Contact Topology*, Cambridge Studies in Advanced Mathematics 109, Cambridge University Press, 2008, [doi:10.1017/CBO9780511611438](https://doi.org/10.1017/CBO9780511611438), Theorem 4.6.37 and Corollary 4.6.38 (Bennequin's theorem and tightness of $(\mathbb R^3, \xi_{\mathrm{std}})$ and $(S^3, \xi_{\mathrm{std}})$).
