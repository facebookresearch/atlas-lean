# A compact real-analytic hypersurface contains no positive-dimensional complex variety germ

For a compact real-analytic hypersurface $M\subseteq\mathbb C^n$, no point $q\in M$ carries a [germ](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/irreducible-germs-and-plane-branches/reducibility-of-an-analytic-set-germ.md) $(X,q)$ of a [complex analytic subvariety](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/analytic-subvariety-of-an-open-set.md) of positive [local dimension](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/dimension-and-pure-dimension.md) $\dim_q X>0$ with $(X,q)\subseteq(M,q)$. Here $(X,q)\subseteq(M,q)$ means that some representative of $(X,q)$, restricted to a small enough neighborhood of $q$, lies in $M$. The statement excludes such germs at every single point, not only closed complex varieties lying in $M$. Here a real-analytic hypersurface is a set that coincides, near each of its points, with the zero locus of a real-valued function with nonzero differential that is locally expressed by a power series converging in the $2n$ real coordinates.

## Depends on

- [Local defining function](../../../curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/curvature-of-regular-level-sets/is-local-defining-function.md): the regular real defining function is required to be real-analytic.
- [Continuous differentiability on a set](../../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Compact subset](../../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Zero Set](../../../../../Analysis/complex-analysis/several-complex-variables/analytic-nullstellensatz/zero-set.md)
- [Fréchet derivative at a point](../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Complex analytic subvariety of an open set](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/analytic-subvariety-of-an-open-set.md)
- [Reducibility and irreducibility of an analytic set germ](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/irreducible-germs-and-plane-branches/reducibility-of-an-analytic-set-germ.md)
- [Local dimension, dimension and pure dimension of an analytic set](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/dimension-and-pure-dimension.md): positive complex dimension refers to the analytic set germ at the point, not to the real hypersurface.

## Proof depends on

- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md): a point of largest distance from the origin in the closure of the set of base points of such germs, and a maximizing point of a continuous function on a compact part of that closure.
- [A closed subset of a compact space is compact](../../../../../Topology/compactness/closed-subset-compact.md): the closure of the set of base points, and the closure of the set of points where that subvariety has positive local dimension, are compact as closed subsets of $M$.
- [A fixed neighborhood for complex variety germs in a real-analytic hypersurface](fixed-neighborhood-for-contained-varieties.md): a subvariety of one neighborhood of the farthest point, contained in $M$, through a base point close to it.
- [Finite irreducible decomposition of an analytic germ](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/irreducible-germs-and-plane-branches/finite-irreducible-decomposition.md): an irreducible component germ of positive dimension of that subvariety at the maximizing point.
- [Local parametrization of an irreducible analytic germ](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/local-parametrization-of-an-irreducible-germ.md): item 1, for a representative of that component germ in a small neighborhood, with a connected dense set of regular points of positive dimension.
- [Irreducibility of a subvariety and connectedness of its regular locus](../../../../../Analysis/complex-analysis/several-complex-variables/zero-sets-of-holomorphic-functions/regular-points-and-dimension/irreducibility-and-connected-regular-locus.md): that representative is irreducible in the small neighborhood.
- [A semipositive complex Hessian makes a C² function plurisubharmonic](../../../../../Analysis/complex-analysis/several-complex-variables/complex-hessian/line-tests-for-plurisubharmonicity/semipositive-hessian-implies-plurisubharmonic.md): the real part of a complex linear function plus a positive multiple of the squared distance to a point is plurisubharmonic, its complex Hessian being a positive multiple of the identity.
- [A plurisubharmonic maximum on an irreducible analytic subvariety](../../../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/a-plurisubharmonic-maximum-on-an-irreducible-analytic-subvariety.md): applied on that representative to the real part of a complex linear function plus a small positive multiple of the squared distance to the farthest point.

## Expansion

A good expansion adds pages for three routine steps: a point at which a complex analytic subvariety has local dimension zero is an isolated point of it; a subvariety has connected regular locus when some connected set of its regular points is dense in it; and a function that is strictly plurisubharmonic, such as the one above, is not constant along any nonconstant holomorphic disc.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), used under the CC BY-SA 4.0 licence, one of the two it is offered under: §6.8, Corollary 6.8.6 and proof, p. 201, Figure 6.12, p. 202; Exercise 6.7.10, p. 196 supplies the maximum principle invoked there.
