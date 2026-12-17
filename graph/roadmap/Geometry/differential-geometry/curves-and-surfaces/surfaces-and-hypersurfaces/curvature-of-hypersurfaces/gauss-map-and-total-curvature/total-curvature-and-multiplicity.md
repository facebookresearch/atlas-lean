# How many times does curvature count the normal sphere?

There are three measurements one can make from the Gauss map $N$ of a smooth closed connected embedded surface $M\subset\mathbb R^3$: let oppositely oriented sheets cancel, count every sheet positively, or colour a direction just once if any sheet reaches it. They give quite different answers already for a ring torus. Use the orientation on $M$ determined by $N$ and the ambient orientation, the outward orientation on $S^2$, and the induced area measure $dA$ on $M$.

## Expansion

- Write $\omega$ for the unit sphere's area form and $\mu_M$ for the compatible area form on $M$. Evaluating on an oriented orthonormal pair gives $N^*\omega=K\mu_M$, including where the normal derivative has rank less than two. Integrating and using the degree of $N$ gives $\int_M K\,dA=4\pi\deg N=2\pi\chi(M)$. It is the integral of **signed** curvature, not an area measure assigned to the image set.
- At a regular direction $a$, write $m(a)=\#N^{-1}(a)$. Then $\int_M |K|\,dA=\int_{S^2}m(a)\,dA_{S^2}(a)$, whereas the area of $N(M)$ integrates $\mathbf 1_{m>0}$ over regular directions. For the first formula apply unsigned substitution to each inverse sheet and sum over a countable measurable partition of the regular values into pieces in such discs. Critical points contribute zero Jacobian; regular points mapping to critical values contribute zero in inverse charts. The omitted directions have spherical area zero.
- On the torus of tube radius $r$ about a horizontal circle of radius $R>r>0$, write the point as $((R+r\cos u)\cos v,(R+r\cos u)\sin v,r\sin u)$. The outward normal is $(\cos u\cos v,\cos u\sin v,\sin u)$. Each nonpolar direction has two preimages: the two meridian angles have the same sine and opposite cosines, and the longitudes differ by $\pi$. Since $K=\cos u/[r(R+r\cos u)]$, one sheet contributes $+1$ and the other $-1$. The polar fibres are circles, not regular fibres. Thus signed curvature integrates to $0$, absolute curvature to $8\pi$, and the image as a set has area $4\pi$.
- In the genus-two model positioned as in Sadun’s proof, take the upward unit vector. It is a regular value with three preimages: one sheet preserves orientation and two reverse it. The signed count is $1-2=-1$, so the total signed curvature is $-4\pi$. This counts one specified direction in that position.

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

## Sources

- Leon Simon, [*Lectures on Geometric Measure Theory*](https://maths.anu.edu.au/files/CMAProcVol3-Complete_1.pdf#page=59), Proc. Centre for Mathematical Analysis, Australian National University, vol. 3, §8, (8.3)–(8.4), printed p. 47. Apply the noninjective area formula to $N:M\to S^2\subset\mathbb R^3$: the tangential Jacobian is $|K|$ and the target integral counts preimages. For the displayed ring torus the count is two almost everywhere, hence the absolute integral is $8\pi$.
- Lorenzo Sadun, [*Notes on Differential Forms*](https://arxiv.org/pdf/1604.07862v1#page=56), ch. 6 §4, Thms. 4.1–4.3, pp. 56–58: integrating a pullback by degree, applying it to the normal map, and the genus count $1-g$. The last example specialises the regular upward fibre in the position used in the proof of Thm. 4.2, p. 57.
- Frédéric Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=334), M1 Orsay, 2025–26, §8.4.2, pp. 334–335 (the two signs and parabolic circles of a torus of revolution); §8.7, Thm. 8.21, p. 355 (the closed embedded surface integral, stated without proof). The torus counts here come from its displayed normal.
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*](https://arxiv.org/pdf/2012.11814v7#page=87), v7, 9.8, p. 87 and 10.7, p. 96 (unsigned substitution and its injective normal-map case); §17D, p. 143 distinguishes the need for signed multiplicities. The global unsigned count here sums the local substitutions, not a single injective change of variables.
