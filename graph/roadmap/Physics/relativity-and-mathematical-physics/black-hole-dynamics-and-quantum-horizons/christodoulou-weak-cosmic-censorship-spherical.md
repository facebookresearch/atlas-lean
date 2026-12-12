# Christodoulou's weak cosmic censorship theorem in spherical symmetry

For the spherically symmetric Einstein–scalar field system, naked singularities occur but are unstable: the initial data leading to them form a set of positive codimension, so weak cosmic censorship holds for generic data.

Setting: signature $(-,+,+,+)$, units $G=c=1$. The Einstein–massless scalar field system is

$$
R_{\mu\nu}-\tfrac12 R\,g_{\mu\nu}=8\pi\left(\partial_\mu\phi\,\partial_\nu\phi-\tfrac12 g_{\mu\nu}\,g^{\alpha\beta}\partial_\alpha\phi\,\partial_\beta\phi\right),\qquad \Box_g\phi=0,
$$

for a spherically symmetric metric $g$ and scalar field $\phi$. Initial data are posed on a future light cone $C_0$ issuing from a regular point of the centre, as the function $\alpha_0=\partial_r(r\phi)|_{C_0}$ of the area radius $r$, in the class of functions of bounded variation used by Christodoulou, in which the Cauchy problem has a unique maximal future development. The development has a naked singularity if it terminates at a singular point of the centre which is not preceded by a closed trapped surface, so that future null infinity is incomplete.

**Theorem (Christodoulou 1999).** Let $\mathcal{A}$ be the space of initial data above, let $\mathcal{S}\subset\mathcal{A}$ be the set of data whose maximal future development is not complete, and let the exceptional set $\mathcal{E}$ be the complement in $\mathcal{S}$ of the set of data whose maximal future development has complete future null infinity and terminates at a spacelike singular future boundary; every datum whose development has a naked singularity lies in $\mathcal{E}$. Then for every $\alpha_0\in\mathcal{E}$ there is $f\in\mathcal{A}$, depending on $\alpha_0$, such that $\alpha_0+cf\in\mathcal{S}\setminus\mathcal{E}$ for every real $c\neq 0$, and two such lines meet only if they coincide: if $\alpha_1+c_1f_1=\alpha_2+c_2f_2$ with $\alpha_1,\alpha_2\in\mathcal{E}$, then $\alpha_1=\alpha_2$, $f_1=f_2$ and $c_1=c_2$. In this sense, of one transverse line chosen through each exceptional datum, $\mathcal{E}$ has positive codimension in $\mathcal{A}$; codimension at least two needs a further argument, also due to Christodoulou, and does not follow from the disjointness of these lines alone. Consequently, for generic spherically symmetric data the maximal development either disperses or contains a closed trapped surface, and in both cases future null infinity is complete; this is weak cosmic censorship for generic data in this model. Christodoulou had earlier shown that $\mathcal{E}$ is non-empty by constructing explicit self-similar examples of naked singularity formation.

## Depends on

- [Einstein equation with matter](../../physical-cosmology/general-relativity-foundations/einstein-equation-with-matter.md)
- [Closed trapped surface](../black-holes-and-singularities/is-closed-trapped-surface.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Proof depends on

- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Expansion

(1) Reduce the system in spherical symmetry to Bondi coordinates $(u,r)$, with the mass function $m$ defined by $1-\frac{2m}{r}=g(\nabla r,\nabla r)$; (2) prove well-posedness of the characteristic problem for bounded variation data and existence of the maximal future development; (3) characterize the first singularity at the centre and define the exceptional set $\mathcal{E}$; (4) prove that if a closed trapped sphere forms, the development has complete future null infinity and a black hole region; (5) analyze the blue-shift effect along the past light cone of a would-be naked singularity, showing that a suitable perturbation $cf$ concentrated on the outgoing data produces a trapped sphere before the singularity; (6) deduce that the perturbed data lie outside $\mathcal{E}$ for all $c\neq 0$.

## Sources

- D. Christodoulou, The instability of naked singularities in the gravitational collapse of a scalar field, Annals of Mathematics (2) 149 (1999), 183–217.
- D. Christodoulou, Examples of naked singularity formation in the gravitational collapse of a scalar field, Annals of Mathematics (2) 140 (1994), 607–653.
