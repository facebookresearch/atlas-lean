# Horizontal transport with compact model fibre

Manifolds are finite-dimensional, Hausdorff, second-countable, smooth and real, without boundary. Let $p:E\to B$ be a smooth fibre bundle over a connected base with compact model fibre $S$: every base point has an open neighbourhood $U$ with a diffeomorphism $p^{-1}(U)\to U\times S$ over $U$. Choose any smooth horizontal distribution. Write $F_b=p^{-1}(\{b\})$ with its regular-fibre smooth structure.

Take a finite subdivision and require smooth extensions across the endpoints of each closed piece, without matching derivatives between successive pieces. For a smooth family, smoothness up to an endpoint means a local smooth extension jointly in time and the parameters.

For each piecewise smooth path $c:[0,1]\to B$ and $x\in F_{c(0)}$ there is a unique horizontal lift starting at $x$. Its endpoint gives a diffeomorphism $F_{c(0)}\to F_{c(1)}$. For a smooth family of smooth paths and smoothly varying starting points over their initial values, the lift depends smoothly on the parameters and time.

## Depends on

- [Manifolds of class $C^r$](../../smooth-structures/smooth-manifold/manifold-of-smoothness-class-n.md)
- [Hausdorff spaces](../../../../../Topology/general-topology/hausdorff-separation/hausdorff-space.md)
- [Second countability](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md)
- [Horizontal lifts for a submersion](horizontal-lifts-for-a-submersion.md)
- [Compact subsets](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Connected spaces](../../../../../Topology/general-topology/connectedness/connected-space.md)
- [Transverse inverse images, in particular regular fibres](../regular-level-sets/transverse-inverse-images.md)
- [Product of two manifolds](../../smooth-structures/smooth-manifold/product-of-two-manifolds.md)
- [Diffeomorphisms](../../diffeomorphisms-and-local-diffeomorphisms/diffeomorphism/diffeomorphism-of-class-cn.md)
- [Maps of class $C^r$](../../smooth-maps-between-manifolds/smooth-map-between-manifolds/map-of-class-cn.md)

## Proof depends on

- [Smoothness of the maximal flow](smooth-dependence-of-the-maximal-flow.md), for the autonomous field on the product of a time interval, a parameter neighbourhood and the model fibre.
- [Forward escape from compact sets](../../integral-curves/integral-curves-and-flows/exists-ge-maximal-mintegral-curve-not-me.md) and [backward escape from compact sets](../../integral-curves/integral-curves-and-flows/exists-le-maximal-mintegral-curve-not-me.md), for continuation on a closed time segment inside a bundle chart.
- [Composition of flow maps](../../integral-curves/integral-curves-of-vector-fields/maximal-mflow-add.md) and [the time-zero map](../../integral-curves/integral-curves-of-vector-fields/maximal-mflow-zero.md), for composition and inversion on a smooth piece.

## Expansion

Record the time-dependent horizontal equation $y'=V(t,u,y)$ on the model fibre in a bundle chart, with parameter $u$. Reduce it to the autonomous field $(1,0,V)$ by adjoining time and keeping the parameters constant. Track continuation in both directions on the compact fibre, uniqueness on overlaps and smooth dependence under changes of chart. Compose the transports across a finite subdivision of the smooth pieces. Identify the smooth inverse by reversing the path and the order of the pieces.

## Sources

- Ivan Kolář, Peter W. Michor and Jan Slovák, [*Natural Operations in Differential Geometry*](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=83), authors’ PDF dated 2 May 2005, [§3.26, p. 29](https://www.mat.univie.ac.at/~michor/kmsbookh.pdf#page=32) (adjoining time), Theorem 9.8(1)–(5) and its third proof, p. 80 (parameters and the equation on the fibre), §9.9, p. 81 (compact model fibre), and §9.10, p. 82 (piecewise smooth curves and transport between fibres).
