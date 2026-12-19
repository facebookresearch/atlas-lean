# Exterior Jang graph and its cylindrical ends

Let $3\le n\le7$. Take one-ended data $(M^n,g,k)$ of type
$(2,p,q,q_0,\alpha)$ with $r=|x|$ on the end. In dimension three require
$\operatorname{tr}_g k=O(r^{-\beta})$ for some $2<\beta<3$; otherwise
set $\beta=1+q$.

For the [regularized solutions](capillary-jang-solutions.md) $f_\tau$,
there is a sequence $\tau_j\downarrow0$ along which the graphs converge
locally in $C^{3,\alpha}$ as hypersurfaces. The limit has a connected
component $\Sigma$ which is the graph
of a $C^{3,\alpha}_{\mathrm{loc}}$ solution $f$ of $\mathcal J(f)=0$ over
an open $U\subseteq M$ containing the exterior of a large ball. Its metric
$\bar g=g+df\otimes df$ is complete. On a sufficiently far exterior region,

$$
|f|=O(r^{2-\beta}),\qquad f\in W^{3,p}_{1-q},\qquad
\bar g-g\in W^{2,p}_{-2q},\qquad R_g-R_{\bar g}\in W^{0,p}_{-2q-2}.
$$

The boundary of $U$ is a closed properly embedded $C^{3,\alpha}$
hypersurface, partitioned into unions of components $S_+$ and $S_-$.
The height tends uniformly to $+\infty$ at $S_+$ and to $-\infty$ at
$S_-$. With the normal pointing **out of $U$** and mean curvature $H$
the tangential divergence of that normal,

$$
H_{S_+}-\operatorname{tr}_{S_+}k=0,\qquad
H_{S_-}+\operatorname{tr}_{S_-}k=0.
$$

The traces use the induced metrics. Thus $S_-$ has vanishing outer
expansion and $S_+$ vanishing inner expansion, with the inner expansion
defined as $-H+\operatorname{tr}_S k$ on a hypersurface $S$. As
$t\to\pm\infty$, the graphs of $f-t$ converge locally in $C^{3,\alpha}$
to $S_\pm\times\mathbb R$, respectively. Either union may be empty.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Outer expansion and stability of marginally outer trapped hypersurfaces](mots-stability-operator.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [The Jang equation and its capillarity term](jang-operator.md)
- [Global solutions of the regularized Jang equation](capillary-jang-solutions.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)

## Proof depends on

None.

## Expansion

In dimension three, isolate the curvature estimates away from the boundary
and the Harnack estimate for the vertical normal component (Andersson,
Eichmair and Metzger, §3.4). For the full dimension range, prove the
uniform almost-minimizing bound of Proposition 6, then separate
local compactness and regularity from the classification of components
as vertical cylinders or graphs. For the exterior graph, use the height
barrier to locate its domain and the rescaled interior estimates in the
proof of Proposition 7(d) to obtain weighted derivative control.

## Sources

- M. Eichmair, [*The Jang equation reduction of the spacetime positive energy theorem in dimensions less than eight*](https://arxiv.org/abs/1206.2553v3), Comm. Math. Phys. 319 (2013), arXiv:1206.2553v3, §2, discussion of curvature estimates on p. 6, standing hypotheses and Propositions 5–7, pp. 7–8, especially 7(c)–(d) and its proof; Corollary 8, p. 9.
- L. Andersson, M. Eichmair and J. Metzger, [*Jang’s equation and its applications to marginally trapped surfaces*](https://arxiv.org/abs/1006.4601v2), survey, arXiv:1006.4601v2 (2010), §3.4, pp. 11–12 (three-dimensional curvature estimates and regularization limit).
- D. A. Lee, M. Lesourd and R. Unger, [*Density and positive mass theorems for initial data sets with boundary*](https://arxiv.org/abs/2112.12017v2), Comm. Math. Phys., published version on arXiv:2112.12017v2 (2022), §2.1, p. 6 (sign conventions for the two expansions).
