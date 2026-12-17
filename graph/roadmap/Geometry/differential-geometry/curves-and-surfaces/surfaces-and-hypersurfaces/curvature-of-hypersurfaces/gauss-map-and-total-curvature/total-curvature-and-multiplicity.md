# How many times does curvature count the normal sphere?

There are three measurements one can make from the Gauss map $N$ of a smooth closed connected embedded surface $M\subset\mathbb R^3$: let oppositely oriented sheets cancel, count every sheet positively, or colour a direction just once if any sheet reaches it. They give quite different answers already for a ring torus. Use the orientation on $M$ determined by $N$ and the ambient orientation, the outward orientation on $S^2$, and the induced area measure $dA$ on $M$.

## Expansion

- Let $\omega$ be the outward-oriented unit sphere's area form and $\mu_M$ the compatible area form on $M$. Evaluate $N^*\omega$ on an oriented orthonormal pair to verify $N^*\omega=K\mu_M$, also where $dN$ has rank less than two. Integrate by degree and identify $\deg N$ with $\chi(M)/2$ to obtain $\int_M K\,dA=4\pi\deg N=2\pi\chi(M)$. This is a signed integral on $M$, not the area of its Gauss image.
- Identify $J_N=|K|$ using the common Euclidean tangent plane $N(x)^\perp$ at $x$ and $N(x)$. The [surface area formula with multiplicity](surface-area-formula-with-multiplicity.md) then gives $\int_M |K|\,dA=\int_{S^2}m(a)\,dA_{S^2}(a)$, where $m(a)=\#N^{-1}(\{a\})$. To pass to regular directions, note that $J_N$ vanishes on the critical locus. Applying the same formula to that locus shows that its image has spherical area zero. Regular points lying over those values also have area zero by inverse charts. In the sheetwise calculation, partition the regular directions into countably many measurable pieces lying in discs that admit inverse sheets, apply unsigned substitution on each sheet, and sum. The area of $N(M)$ instead integrates the indicator of $m(a)>0$ over the regular directions.
- For the ring torus with tube radius $r$ and horizontal center-circle radius $R>r>0$, use the parametrization $((R+r\cos u)\cos v,(R+r\cos u)\sin v,r\sin u)$ with both angles modulo $2\pi$. Its outward normal is $(\cos u\cos v,\cos u\sin v,\sin u)$. Verify that every nonpolar direction has two preimages: their meridian angles have equal sines and opposite cosines, and their longitudes differ by $\pi$. From $K=\cos u/[r(R+r\cos u)]$, the two sheet signs are $+1$ and $-1$. Each polar fibre is a circle of critical points. Deduce the signed integral $0$, the absolute integral $8\pi$, and the image area $4\pi$.
- In the genus-two embedding positioned as in Sadun’s proof, verify that the upward unit vector is regular and has three preimages: one orientation-preserving and two orientation-reversing. The signed count for this particular direction in that position is $1-2=-1$, giving total signed curvature $-4\pi$.

## Depends on

- [Orienting a smooth surface in three-space](../../orientation-of-an-embedded-surface.md)
- [The shape operator and the derivative of the unit normal](../normal-derivative.md)
- [Principal curvatures, their product and the normal map’s area factor](../quadratic-contact.md)
- [Sheet signs and regular fibres](signed-normal-fibres.md)
- [The two index sums of a projected vector](projected-vector-indices.md)
- [Riemannian volume in the surface metric](../../../../differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)

The Euler characteristic $\chi(M)$ of a closed surface: the alternating count of cells in a finite cell decomposition.

## Proof depends on


- [The integral of a pulled-back top form is scaled by the degree](../../../../differentiable-manifolds/differential-forms-and-integration/mapping-degree-by-integration/top-degree-pullback-and-integration.md)
- [Unsigned change of variables on each diffeomorphic surface sheet](../../smooth-embedded-surface-patches/unsigned-area.md)
- [The tangential Jacobian of a surface map](tangential-surface-jacobian.md)
- [The surface area formula with multiplicity](surface-area-formula-with-multiplicity.md)

## Sources

- Leon Simon, [*Lectures on Geometric Measure Theory*](https://maths.anu.edu.au/files/CMAProcVol3-Complete_1.pdf#page=59), Proc. Centre for Mathematical Analysis, Australian National University, vol. 3, §8, (8.3)–(8.4), printed p. 47. Apply the noninjective area formula to $N:M\to S^2\subset\mathbb R^3$: the tangential Jacobian is $|K|$ and the target integral counts preimages. For the displayed ring torus the count is two almost everywhere, hence the absolute integral is $8\pi$.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=56), ch. 6 §4, Thms. 4.1–4.3, pp. 56–58: integrating a pullback by degree, applying it to the normal map, and the genus count $1-g$. The last example specialises the regular upward fibre in the position used in the proof of Thm. 4.2, p. 57.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=334), M1 Orsay, 2025–26, §8.4.2, pp. 334–335 (the two signs and parabolic circles of a torus of revolution); §8.7, Thm. 8.21, p. 355 (the closed embedded surface integral, stated without proof). The torus counts here come from its displayed normal.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=87), v7, 9.8, p. 87 and 10.7, p. 96 (unsigned substitution and its injective normal-map case); §17D, p. 143 distinguishes the need for signed multiplicities. The global unsigned count here sums the local substitutions, not a single injective change of variables.
