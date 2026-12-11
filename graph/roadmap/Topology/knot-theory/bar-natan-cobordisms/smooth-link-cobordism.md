# Smooth link cobordisms and elementary Morse pieces

A smooth link cobordism between two oriented links $L_0$ and $L_1$ in $\mathbb{R}^3$ is a compact oriented smoothly properly embedded surface $\Sigma \subset \mathbb{R}^3 \times [0, 1]$ with oriented boundary $(-L_0 \times \{0\}) \sqcup (L_1 \times \{1\})$, considered up to smooth ambient isotopy fixing the boundary.

Let $L_0, L_1 \subset \mathbb{R}^3$ be smooth oriented links (possibly empty). A *smooth oriented link cobordism* $\Sigma : L_0 \to L_1$ is a compact oriented $2$-dimensional smooth submanifold $\Sigma \subset \mathbb{R}^3 \times [0, 1]$ meeting the boundary $\mathbb{R}^3 \times \{0, 1\}$ orthogonally along $\partial \Sigma = (-L_0 \times \{0\}) \sqcup (L_1 \times \{1\})$ (meaning $\Sigma$ coincides with $L_0 \times [0, \epsilon)$ and $L_1 \times (1-\epsilon, 1]$ near the ends for some $\epsilon > 0$). Two cobordisms $\Sigma, \Sigma' : L_0 \to L_1$ are *isotopic rel boundary* if there is a smooth ambient isotopy of $\mathbb{R}^3 \times [0, 1]$ fixing $\mathbb{R}^3 \times \{0, 1\}$ pointwise that carries $\Sigma$ onto $\Sigma'$ preserving orientation.

Vertical stacking of $\Sigma_1 : L_0 \to L_1$ and $\Sigma_2 : L_1 \to L_2$ (rescaling the time coordinate $[0, 1]$) defines associative composition $\Sigma_2 \circ \Sigma_1 : L_0 \to L_2$, with identity cylinder $L \times [0, 1]$ and additive Euler characteristic $\chi(\Sigma_2 \circ \Sigma_1) = \chi(\Sigma_2) + \chi(\Sigma_1)$. By Morse theory applied to the height projection $t : \Sigma \to [0, 1]$, every smooth link cobordism is isotopic rel boundary to one whose height function is Morse with distinct critical values, decomposing $\Sigma$ into ambient isotopies and three *elementary Morse cobordisms*: index-$0$ *births* (cups, $\chi = +1$), index-$1$ *saddles* ($\chi = -1$), and index-$2$ *deaths* (caps, $\chi = +1$).

## Depends on

- [Parametrized link](../knots-links-and-ambient-isotopy/parametrized-link.md)
- [Isotopy of parametrized links](../knots-links-and-ambient-isotopy/isotopic-2.md)

## Proof depends on

None.

## Sources

- J. S. Carter and M. Saito, *Knotted Surfaces and Their Diagrams*, Mathematical Surveys and Monographs 55, Amer. Math. Soc. (1998), Chapter 1 and Chapter 2, [doi:10.1090/surv/055](https://doi.org/10.1090/surv/055).
- D. Bar-Natan, *Khovanov's homology for tangles and cobordisms*, Geom. Topol. 9 (2005), 1443-1499, Section 8, [doi:10.2140/gt.2005.9.1443](https://doi.org/10.2140/gt.2005.9.1443).
