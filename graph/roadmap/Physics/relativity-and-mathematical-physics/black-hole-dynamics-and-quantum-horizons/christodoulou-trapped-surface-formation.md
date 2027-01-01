# Christodoulou's vacuum trapped surface formation theorem

A sufficiently intense but short pulse of incoming gravitational radiation, on data whose initial foliation spheres are not trapped, focuses under the vacuum Einstein equations to form a closed trapped surface; this was the first proof that trapped surfaces form dynamically in vacuum without symmetry.

Setting: signature $(-,+,+,+)$, units $G=c=1$, vacuum Einstein equations $\mathrm{Ric}(g)=0$. The solution is described in a double null foliation by optical functions $u$ and $v$, whose level sets are outgoing and incoming null hypersurfaces meeting in spacelike $2$-spheres $S_{u,v}$; $\chi$ and $\underline{\chi}$ denote the null second fundamental forms of $S_{u,v}$ with traces $\mathrm{tr}\chi$, $\mathrm{tr}\underline{\chi}$ and traceless parts $\hat\chi$, $\hat{\underline{\chi}}$. A sphere $S$ is a closed trapped surface if $\mathrm{tr}\chi<0$ and $\mathrm{tr}\underline{\chi}<0$ on $S$. Characteristic data are posed on the incoming null hypersurface $\underline{H}_0=\{v=0\}$, where they are those induced by Minkowski space on an incoming light cone whose section $S_{0,0}$ is a round sphere of radius $r_0$, and on the outgoing null hypersurface $H_0=\{u=0,\ 0\le v\le\delta\}$, where they are freely prescribed through the shear $\hat\chi_0(v,\omega)$, $\omega\in S^2$. On $\underline{H}_0$ and on $H_0$ the functions $u$ and $v$ are affine parameters of the generators, normalized so that $S_{u,0}$ is round of radius $r_0-u$ and $\mathrm{tr}\chi=2/r_0$ on $S_{0,0}$.

**Theorem (Christodoulou 2009; Klainerman–Rodnianski 2012).** Fix $r_0>0$ and $u_{\ast}\in(0,r_0)$. Assume the short-pulse bounds: $\hat\chi_0$ and its derivatives $(\delta\partial_v)^j\nabla^k\hat\chi_0$ up to a fixed finite order are bounded by $C\delta^{-1/2}$, and assume the lower bound

$$
\inf_{\omega\in S^2}\int_0^\delta|\hat\chi_0|^2(v,\omega)\,dv\ \ge\ M_{\ast},
$$

where $M_{\ast}$ exceeds a threshold depending only on $r_0$ and $u_{\ast}$ (it expresses that the focusing produced by the pulse overcomes the expansion of the sphere of radius $r_0-u_{\ast}$). Then there is $\delta_0>0$, depending on $C$, $M_{\ast}$, $r_0$ and $u_{\ast}$, such that for every $0< \delta< \delta_0$ the vacuum development of the data exists on the whole slab $\{0\le u\le u_{\ast},\ 0\le v\le\delta\}$ and the sphere $S_{u_{\ast},\delta}$ is a closed trapped surface. If moreover $\sup_{\omega}\int_0^\delta|\hat\chi_0|^2\,dv\le 2/r_0-c$ with a constant $c>0$ independent of $\delta$, then for $\delta$ small $\mathrm{tr}\chi>0$ on every sphere $S_{0,v}$, so no sphere of the initial foliation is trapped and $S_{u_{\ast},\delta}$ becomes trapped during the evolution; this does not exclude other trapped surfaces near the initial cones. Christodoulou proved this with control of two derivatives of curvature; Klainerman and Rodnianski gave a shorter proof requiring one derivative less and admitting a larger class of data.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Closed trapped surface](../black-holes-and-singularities/is-closed-trapped-surface.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Proof depends on

- [Christodoulou–Klainerman stability of Minkowski space](../positive-mass-and-black-hole-stability/christodoulou-klainerman-minkowski-stability.md)
- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Penrose singularity theorem](../black-holes-and-singularities/penrose-singularity-theorem.md)

## Expansion

(1) Define double null foliations, the Ricci coefficients $\chi,\underline{\chi},\eta,\underline{\eta},\omega,\underline{\omega}$ and the null curvature components, and write the null structure and Bianchi equations; (2) prove local existence for the characteristic initial value problem with free data $\hat\chi_0$; (3) set up the short-pulse hierarchy, assigning to each Ricci coefficient and curvature component its power of $\delta$, and define the corresponding scale-invariant norms; (4) close a bootstrap argument by combining transport estimates along null generators with energy estimates for the Bianchi equations, using the null structure to avoid loss of $\delta$; (5) conclude existence on the whole slab; (6) integrate the Raychaudhuri equation $\partial_v\mathrm{tr}\chi=-\frac12(\mathrm{tr}\chi)^2-|\hat\chi|^2+\dots$ and the transport equation for $\mathrm{tr}\underline{\chi}$ to show both expansions are negative on $S_{u_{\ast},\delta}$; (7) when the data are part of data for a globally hyperbolic spacetime with a noncompact Cauchy surface, apply Penrose's theorem to obtain future null geodesic incompleteness; concluding from a trapped surface that there is an event horizon needs, in addition, a regular future null infinity and asymptotic predictability.

## Sources

- D. Christodoulou, The Formation of Black Holes in General Relativity, EMS Monographs in Mathematics, European Mathematical Society, Zürich, 2009, ISBN 978-3-03719-068-5.
- S. Klainerman and I. Rodnianski, On the formation of trapped surfaces, Acta Mathematica 208 (2012), no. 2, 211–333.
- M. Dafermos, The formation of black holes in general relativity [after D. Christodoulou], Séminaire Bourbaki Exp. No. 1051, Astérisque 352 (2013), 243–313.
