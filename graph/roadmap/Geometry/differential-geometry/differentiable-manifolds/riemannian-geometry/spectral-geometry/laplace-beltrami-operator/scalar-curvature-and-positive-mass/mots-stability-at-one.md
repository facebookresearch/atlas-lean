# Stability for tests asymptotic to one

Let $4\le n\le7$. Use the heights $h_\rho$ and fields of the
[height selection lemma](mots-height-selection.md). Take a locally
$C^{3,\alpha}$ convergent subsequence of the components
$\Sigma'_{\rho,h_\rho}$ **containing the prescribed rims** as $\rho\to\infty$,
with complete MOTS limit
$\Sigma_\infty$ as in the cylinder limit theorem.

For every real function $v$ with
$v-1\in W^{1,2}_{(3-n)/2}(\Sigma_\infty)$ one has

$$
\int_{\Sigma_\infty}\big(|\nabla v|^2+Q_{\Sigma_\infty}v^2\big)\,dA\ge0.
$$

Use the induced gradient and area, the MOTS stability potential, and the
weight in the exterior graph coordinates. It is $v-1$, not $v$, that is
required to belong to the weighted space.

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [Harmonic asymptotics of the metric and momentum tensor](harmonic-asymptotics-momentum-tensor.md)
- [ADM energy and momentum (sphere fluxes)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Outer expansion and stability of marginally outer trapped hypersurfaces](mots-stability-operator.md)
- [Ordered stable MOTS spanning a cylinder](ordered-cylinder-mots.md)
- [Complete limit of the cylinder MOTS](complete-mots-limit.md)
- [Vertical boundary flux on a coordinate cylinder](vertical-boundary-flux.md)
- [Choosing a height by vertical flux variation](mots-height-selection.md)
- [Riemannian gradient](../../../riemannian-gradient-and-hessian/riemannian-gradient.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)

## Proof depends on

None.

## Expansion

Keep the boundary term in the finite-cylinder estimate (Lemma 15).
Establish the uniform tail estimate for a field agreeing with vertical
translation near infinity (Lemma 16). Pass to its normal component on
the limit, then use compact perturbations and weighted density as in
Lemma 17. Ordinary stability for decaying tests is not the estimate
used here.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, §§5.2–5.3, Lemmas 15–17, especially the choice of limit on pp. 22–23 and (30)–(31) and proof on pp. 24–25.
