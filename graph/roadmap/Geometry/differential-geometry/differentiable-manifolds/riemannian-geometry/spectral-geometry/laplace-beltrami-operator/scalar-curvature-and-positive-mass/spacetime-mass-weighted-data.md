# Spacetime positive mass for weighted initial data

Let $(M^n,g,k)$ be asymptotically flat of type $(p,q,q_0,\alpha)$,
$3\le n\le7$, satisfying $\mu\ge |J|_g$ everywhere. Without any spin
hypothesis, the ADM energy $E$ and momentum $P$ of each end satisfy

$$
E\ge |P|=\left(\sum_{i=1}^n P_i^2\right)^{1/2}.
$$

## Depends on

- [Initial data and the dominant energy condition](initial-data-dominant-energy.md)
- [Weighted asymptotic flatness for initial data](weighted-flat-initial-data.md)
- [ADM energy and momentum (sphere fluxes)](../../../../../../../Physics/relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)

## Proof depends on

- [Harmonic asymptotics of the metric and momentum tensor](harmonic-asymptotics-momentum-tensor.md)
- [Approximation by strict data with harmonic asymptotics](strict-dominant-energy-approximation.md)
- [Outer expansion and stability of marginally outer trapped hypersurfaces](mots-stability-operator.md)
- [Horizontal barriers for the outer expansion](horizontal-mots-barriers.md)
- [Ordered stable MOTS spanning a cylinder](ordered-cylinder-mots.md)
- [Complete limit of the cylinder MOTS](complete-mots-limit.md)
- [Stability inequality on an arbitrary cylinder limit](mots-limit-stability.md)
- [Vertical boundary flux on a coordinate cylinder](vertical-boundary-flux.md)
- [Choosing a height by vertical flux variation](mots-height-selection.md)
- [Stability for tests asymptotic to one](mots-stability-at-one.md)
- [Gauss–Bonnet with boundary](../../../../../curves-and-surfaces/surfaces-and-hypersurfaces/smooth-embedded-surface-patches/fundamental-forms-and-gauss-bonnet/gauss-bonnet-with-boundary.md)
- [Conformal scaling](../../../conformal-classes-of-riemannian-metrics/conformal-scale.md)
- [Laplace–Beltrami operator](../laplacian.md)
- [Scalar curvature](../../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Riemannian volume](../../../riemannian-volume/riemannian-volume.md)

## Expansion

**Reduction.** Argue by induction on $n$. If $E<|P|$, use density to
retain this strict inequality with harmonic asymptotics and strict
dominance, then take $P=-|P|e_n$ in end coordinates ($e_n$ is the last
coordinate unit vector). Use large spheres as additional barriers on other
ends. Construct the ordered MOTS family in the chosen end. Write $S$ for
the noncompact component of the limiting MOTS, $g_\infty$ for its induced
metric and $dA$ for its area measure.

**Dimension three (§4).** Take height zero. Use logarithmic cutoffs in
(11) and strict dominance to prove $\int_S K\,dA>0$ for the Gauss curvature
$K$. For $C_r$ the vertical cylinder interior, justify separately the
boundary estimates in §4: geodesic curvature $1/r+O(r^{-2})$ and length
$2\pi r+O(1)$ for $\partial(S\cap C_r)$. Show that $S\cap C_r$ is connected
for large $r$ using the graphical end. Apply Gauss–Bonnet with boundary
to contradict the resulting requirement $\chi(S\cap C_r)>1$, where
$\chi$ is Euler characteristic.

**Higher dimensions (§5.3).** Take the flux-selected limit. Establish
asymptotic flatness and zero energy for $g_\infty$ (Corollary 9). Put
$c=(n-3)/(4(n-2))$, $V=W^{1,2}_{(3-n)/2}(S)$ and $R=R_{g_\infty}$.

1. Use ordinary stability and strict dominance for (32): for $0\ne v\in V$,
   the integral of $|\nabla v|^2+cRv^2$ over $S$ is positive.
2. Justify the isomorphism from $V$ to $W^{-1,2}_{(-1-n)/2}(S)$ for
   $\Delta_{g_\infty}-cR$ used on p. 26. Solve
   $(\Delta_{g_\infty}-cR)w=0$ with $w-1\in V$ and $w-1\ne0$. Establish local
   $C^{2,\alpha}$ regularity and the stated end estimate
   $w=1+O^{2,\alpha}(|x'|^{3-n})$. The positivity of $w$ needed for the
   metric change still needs a separate source or proof; the passage on
   p. 26 uses the conformal metric without detailing that step.
3. Show that $w^{4/(n-3)}g_\infty$ is asymptotically flat and scalar flat.
   Apply the stability inequality for tests asymptotic to one to $w$ in
   the energy calculation on p. 26 to get negative energy. This contradicts
   the time-symmetric case of the induction hypothesis in dimension $n-1$;
   the induction is not an application of the spin theorem.

## Sources

- M. Eichmair, L.-H. Huang, D. A. Lee and R. Schoen, [*The spacetime positive mass theorem in dimensions less than eight*](https://arxiv.org/abs/1110.2087v2), J. Eur. Math. Soc. 18 (2016), arXiv:1110.2087v2, Theorem 1 and proof strategy, pp. 1–4; Definition 3 and remark on ends, pp. 5–6; §§3–4, especially Corollary 9 and (11)–(12), pp. 16–17; §5.3, (30)–(32) and the concluding argument, pp. 24–26.
