# Low-degree Adams E2 relations from Adem identities

In $\operatorname{Ext}_{\mathcal{A}_2}^{*,*}(\mathbb{F}_2, \mathbb{F}_2)$, let $h_j = [\xi_1^{2^j}] \in \operatorname{Ext}^{1, 2^j}$ be dual to $\operatorname{Sq}^{2^j}$. The Adem relation $\operatorname{Sq}^1 \operatorname{Sq}^2 = \operatorname{Sq}^3$ forces $h_0 h_1 = 0$ in $(2, 3)$, and an explicit degree-$6$ cobar coboundary forces $h_1^3 = h_0^2 h_2$ in $(3, 6)$.

Work in the normalized cobar complex $C^*(\mathcal{A}_*)$ of the mod-$2$ Milnor dual Steenrod algebra $\mathcal{A}_* = \mathbb{F}_2[\xi_1, \xi_2, \dots]$, whose cohomology computes $\operatorname{Ext}_{\mathcal{A}_2}^{s,t}(\mathbb{F}_2, \mathbb{F}_2)$. Because $\Delta(\xi_1) = \xi_1 \otimes 1 + 1 \otimes \xi_1$ and $(a + b)^{2^j} = a^{2^j} + b^{2^j}$ over $\mathbb{F}_2$, the elements $\xi_1^{2^j}$ are primitive, so $[\xi_1^{2^j}]$ is a $1$-cocycle defining $h_j \in \operatorname{Ext}_{\mathcal{A}_2}^{1, 2^j}(\mathbb{F}_2, \mathbb{F}_2)$ (dual to the indecomposable generator $\operatorname{Sq}^{2^j} \in \mathcal{A}_2$).

1. **Proof that $h_0 h_1 = 0$ in $(s, t) = (2, 3)$:** Because $\operatorname{Sq}^1 \operatorname{Sq}^2 = \operatorname{Sq}^3$ leaves $\operatorname{Sq}^3$ and $\operatorname{Sq}^2 \operatorname{Sq}^1$ linearly independent in degree $3$ (with $\operatorname{Sq}^1 \operatorname{Sq}^2$ nonzero rather than generating a degree-$3$ syzygy), the dual Milnor coproduct gives $\bar{\Delta}(\xi_2) = \xi_1^2 \otimes \xi_1$ and $\bar{\Delta}(\xi_1^3) = \xi_1^2 \otimes \xi_1 + \xi_1 \otimes \xi_1^2$. Hence in $C^2(\mathcal{A}_*)_3$,

$$
d[\xi_2] = [\xi_1^2 \mid \xi_1], \qquad d([\xi_2] + [\xi_1^3]) = [\xi_1 \mid \xi_1^2],
$$

so both $h_1 h_0 = [\xi_1^2 \mid \xi_1]$ and $h_0 h_1 = [\xi_1 \mid \xi_1^2]$ are coboundaries and vanish in $\operatorname{Ext}_{\mathcal{A}_2}^{2, 3}(\mathbb{F}_2, \mathbb{F}_2)$.
2. **Proof that $h_1^3 = h_0^2 h_2$ in $(s, t) = (3, 6)$:** In the cobar complex $C^2(\mathcal{A}_*)_6$, consider the $2$-cochain

$$
c = [\xi_1 \mid \xi_1^5] + [\xi_1 \mid \xi_1^2 \xi_2] + [\xi_1^3 \mid \xi_1^3] + [\xi_1^3 \mid \xi_2] + [\xi_2 \mid \xi_1^3] + [\xi_2 \mid \xi_2] + [\xi_1 \xi_2 \mid \xi_1^2].
$$

Expanding $\bar{\Delta}$ on each slot modulo $2$ cancels all intermediate terms and yields

$$
d(c) = [\xi_1^2 \mid \xi_1^2 \mid \xi_1^2] + [\xi_1 \mid \xi_1 \mid \xi_1^4].
$$

Therefore $[\xi_1^2 \mid \xi_1^2 \mid \xi_1^2] = [\xi_1 \mid \xi_1 \mid \xi_1^4]$ in $H^3(C^*(\mathcal{A}_*)_6)$, establishing $h_1^3 = h_0^2 h_2$ in $\operatorname{Ext}_{\mathcal{A}_2}^{3, 6}(\mathbb{F}_2, \mathbb{F}_2)$.

## Depends on

- [Mod-2 Adem relations](adem-relations-mod-two.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Classical mod-p Adams spectral sequence](classical-adams-spectral-sequence.md)

## Proof depends on

- [Mod-2 Adem relations](adem-relations-mod-two.md)
- [Milnor dual Steenrod algebra](milnor-dual-steenrod-algebra.md)
- [Serre–Cartan admissible basis of the Steenrod algebra](serre-cartan-admissible-basis.md)

## Sources

- J. F. Adams, [“On the structure and applications of the Steenrod algebra”](https://doi.org/10.1007/BF02564578), *Commentarii Mathematici Helvetici* **32** (1958), 180–214, Section 3.
- D. C. Ravenel, [*Complex Cobordism and Stable Homotopy Groups of Spheres*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), 2nd ed., AMS Chelsea Publishing, 2004, Chapter 3, Section 3.1 and Section 3.2.
