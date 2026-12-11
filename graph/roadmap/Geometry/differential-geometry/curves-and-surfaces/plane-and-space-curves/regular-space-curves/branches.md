# One branch of a parametrised curve

At an interior parameter $t$ of a regular $C^1$ space curve $r$, a coordinate with nonzero derivative serves as a local parameter. The branch is locally a graph in that coordinate; its affine tangent passes through $r(t)$ in the direction of the velocity. This local assertion does not identify the entire trace near a self-intersection. An embedding also has to recover the parameter continuously from the image.

The branch admits two local $C^1$ defining equations $F=G=0$ with independent differentials. At a point $x$ of the branch, the tangent direction is $\ker dF_x\cap\ker dG_x$; the affine tangent is the line through $x$ with that direction. For a smooth regular space curve, the tangent is the unique line through $r(t)$ from which $r(t+h)$ has distance $o(|h|)$.

For the positive rational hypocycloid family, write $a=p/q-1>0$ with $p,q$ coprime and put $\ell=\min(q,p-q)$. In the nondegenerate case $p/q\ne2$, the real parametrised trace has $p$ ordinary cusps and $p(\ell-1)$ ordinary real crossings. This is the singularity count of Artal Bartolo and Cogolludo-Agustín, not a classification of Paulin’s exercise for arbitrary rational $a$. For the unit-outer-radius rolling construction in their paper, the two complementary inner radii give the same trace.

## Expansion

Separate local branches and tangent directions from questions about the whole image. Distinguish the published singularity count from the regularity questions posed for particular parametrisations.

## Depends on

- [Velocity of a parametrised space curve](../f-ry-milnor-theorem/velocity.md)
- [Local graph coordinates for regular levels](../../../differentiable-manifolds/differential-topology/regular-level-sets/regular-level-set-local-graph.md)
- [The two-sided oriented secant condition](../space-curves-with-a-tangent-line-at-every-point/has-tangent-line-at.md)

## Proof depends on

- [Local inversion of the coordinate with nonzero derivative](../../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md)

## Sources

- Brian Conrad, Math 396 handouts: [*Local structure theorem for $C^p$ maps*](https://math.stanford.edu/~conrad/diffgeomPage/handouts/localstrthm.pdf), 2005 PDF, Th. 1.1(1), (3), p. 1 (graph coordinates and the two local defining equations in the rank-one case); [*Submersions and transverse intersections*](https://math.stanford.edu/~conrad/diffgeomPage/handouts/subtransverse.pdf#page=6), 2016 PDF, §3, Ex. 3.2 and Th. 3.3, pp. 6–7 (the tangent space of a common level is the common kernel for independent differentials, here for two $C^1$ functions on an open set in $\mathbb R^3$).
- Frédéric Paulin, [*Géométrie différentielle élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/coursENS_geodiff.pdf), ENS, 2006–07, §2.2, Th. 2.5, pp. 11–12, and §3.1, Prop. 3.1, pp. 65–66 (embedded local models and their tangent spaces); §2.5, Ex. E.22, p. 39 (the parametrisation and question, not a proof of its classification).
- Enrique Artal Bartolo and José Ignacio Cogolludo-Agustín, *On the topology of hypocycloids*, in *Mathematical physics and field theory: Julio Abad, in memoriam*, Prensas Universitarias de Zaragoza, 2009, 83–98; [author copy](https://riemann.unizar.es/geotop/WebGeoTo/Profes/jicogo/papers/julio.pdf), §§1–2, Eq. (1) and Prop. 2.1(ii), with the real-branch count in its proof. In their unit-outer-radius notation $N=p$ and $\ell=\min(q,p-q)$; the positive rolling family, not the general negative-$a$ family, is at issue here. See also Erich U. Catalán-Ramírez, [*Fundamental group of complex hypocycloids*](https://doi.org/10.1007/s13398-024-01644-6), Rev. R. Acad. Cienc. Exactas Fís. Nat. Ser. A Mat. 118 (2024), article 144, §2, Th. 5, p. 5 (ordinary affine cusps and nodes).
- Anton Petrunin and Sergio Zamora Barrera, [*What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §§1C–E, pp. 11–14, Exs. 1.5 and 1.7–1.9 and hints pp. 185–186; §3D, p. 30 (first-order contact of the tangent line for a smooth regular space curve, with smoothness as in §1D, p. 13).
