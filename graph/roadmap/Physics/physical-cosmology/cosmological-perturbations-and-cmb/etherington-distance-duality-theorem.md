# Etherington's distance-duality (reciprocity) theorem

In any spacetime, the area distance of a source measured by an observer and the area distance of the observer measured from the source differ exactly by the factor $1+z$; with photon-number conservation this gives the distance-duality relation $d_L = (1+z)^2 d_A$.

Setting: $(M,g)$ is a time-oriented Lorentzian manifold, $c = 1$, and light propagates in the geometric-optics limit along null geodesics. A source at event $p_S$ with four-velocity $u_S$ and an observer at $p_O$ with four-velocity $u_O$ are joined by a future-directed null geodesic $\gamma$ with affine tangent $k$, and $p_S$, $p_O$ are not conjugate along $\gamma$. The redshift is $1 + z = g(u_S,k)|_{p_S}/g(u_O,k)|_{p_O}$. The observer area distance $r_O$ (angular diameter distance $d_A$) is defined by $dA_S = r_O^2\, d\Omega_O$, where an infinitesimal bundle of rays converging at $p_O$ with solid angle $d\Omega_O$ in the rest frame of $u_O$ has cross-section $dA_S$ in the rest frame of $u_S$; the source area distance $r_S$ is defined by $dA_O = r_S^2\, d\Omega_S$ for a bundle diverging from $p_S$. The bolometric luminosity distance is $d_L = \sqrt{L/(4\pi\mathcal{F})}$ for intrinsic luminosity $L$ and received flux $\mathcal{F}$.

**Theorem (Etherington 1933).** Under these hypotheses $r_S = (1+z)\, r_O$. If, in addition, the source radiates isotropically in its rest frame and photon number is conserved along the bundle (no absorption or scattering), then

$$
d_L = (1+z)\, r_S = (1+z)^2\, d_A.
$$

## Depends on

- [Geodesic motion and proper time](../general-relativity-foundations/geodesic-motion-proper-time.md)
- [Geodesic deviation and tidal acceleration](../general-relativity-foundations/geodesic-deviation-tidal-acceleration.md)
- [Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/lorentzian-metric.md)

## Proof depends on

- [Geodesic deviation and tidal acceleration](../general-relativity-foundations/geodesic-deviation-tidal-acceleration.md)

## Expansion

1. Define the screen space of $\gamma$ relative to an observer, Jacobi fields along $\gamma$ orthogonal to $k$, and the Jacobi map $\mathcal{D}$ sending initial deviation velocity to deviation.
2. Express $r_O^2$ and $r_S^2$ as determinants of the Jacobi maps of the bundles vertexed at $p_O$ and at $p_S$, normalized by $g(u_O,k)$ and $g(u_S,k)$ respectively.
3. Prove that for any two Jacobi fields $J_1$, $J_2$ the Wronskian $g(J_1,\nabla_k J_2) - g(\nabla_k J_1, J_2)$ is constant along $\gamma$, using the pair symmetry of the Riemann tensor.
4. Apply step 3 to fields vanishing at $p_O$ and at $p_S$ to show that the two Jacobi maps are transposes up to sign, so their determinants agree.
5. Convert affine to rest-frame normalizations to obtain $r_S^2/r_O^2 = (1+z)^2$.
6. Count photons through the bundle and account for the energy redshift and the arrival-rate redshift to obtain $\mathcal{F} = L/\big(4\pi r_S^2(1+z)^2\big)$.

## Sources

- I. M. H. Etherington, "On the definition of distance in general relativity", Philosophical Magazine, series 7, 15 (1933), 761–773; republished in General Relativity and Gravitation 39 (2007), 1055, with an editor's note by G. F. R. Ellis in the same volume, 1047–1052, DOI: 10.1007/s10714-006-0355-5. Reciprocity theorem.
- G. F. R. Ellis, "Relativistic cosmology" (republication of the 1971 Varenna lectures), General Relativity and Gravitation 41 (2009), 581–660. DOI: 10.1007/s10714-009-0760-7. Reciprocity theorem in the treatment of observational relations.
