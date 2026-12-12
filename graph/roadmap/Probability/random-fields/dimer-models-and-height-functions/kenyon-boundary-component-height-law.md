# Conformal invariance of the boundary-component height law

Let $U\subset\mathbb C$ be a bounded domain with $k+1$ smooth boundary components $D_0,\ldots,D_k$, $D_0$ outer, each marked by a point $d_j\in D_j$. Use Kenyon’s Temperleyan approximants $P_\varepsilon$ of mesh $\varepsilon\downarrow0$. Start with lattice polyominos bounded by disjoint simple closed lattice paths whose convex and concave corner squares are all of type $B_1$ in the square-centre convention: $B_1$ and $B_0$ have parity $(0,1)$ and $(1,0)$ respectively in mesh units. Remove one $B_1$ square incident to the outer boundary and add one $B_0$ square at each inner boundary, sharing just one side with the original polyomino. Their marked centres approach $d_0,\ldots,d_k$ within $O(\varepsilon)$. The lattice boundaries are within $O(\varepsilon)$ of those of $U$, locally follow the half-spaces of the directed boundary tangents, and are straight horizontal or vertical near the marked squares on neighborhoods whose radii tend to zero sufficiently slowly as in §5.3.

Give the tilings of $P_\varepsilon$ the uniform law. Use the integer Thurston height on square corners, with a common deterministic value at a chosen corner of the outer boundary. On an edge traversed with a black square on the left, the increment is $+1$ if the edge is not crossed by a domino and $-3$ if it is crossed, and the signs reverse for white on the left. In this construction each hole has equal numbers of black and white squares in its complement component, so §2.2 defines the height consistently around it.

Choose one lattice boundary corner $q_j^\varepsilon$ within $O(\varepsilon)$ of the marked point on each component. The joint law of

$$
\bigl(h_\varepsilon(q_j^\varepsilon)-\mathbb E h_\varepsilon(q_j^\varepsilon)\bigr)_{j=0}^{k}
$$

converges in distribution to a finite law. A conformal isomorphism mapping the boundary components and marks to their counterparts in another such domain preserves that law. The outer component has centered height zero; on each component the centered height is independent of the choice of its representative corner.

## Depends on

- [Thurston’s integer domino height](thurston-dimer-height-function.md)
- [Dimer configuration and partition function on a finite weighted graph](dimer-configuration-and-partition-function.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md): the joint law of the centered heights.
- [Biholomorphic maps between open sets of the plane](../../../Analysis/complex-analysis/geometric-function-theory/riemann-mapping-theorem/is-biholomorphic-on.md)

## Proof depends on

- [Contour formula for mixed boundary-component height moments](kenyon-boundary-height-moment-contour-formula.md)

## Expansion

State and link Lemma 22, p. 788, on the positive radius of the joint moment-generating series for the boundary-component moments, and the moment-determinacy and convergence criterion invoked on p. 784 (Billingsley, *Probability and Measure*, §30 and Theorem 30.2, as cited there). The continuum moment integrals are Proposition 20, pp. 783–784. State and link covariance of the marked multiply connected kernels (Proposition 15, Eqs. (7)–(8), pp. 778–779), which is used for invariance of the integrals on p. 784. The contour page records the missing convergence prerequisite with the inner-mark poles and the zero-net-current conditions of Eq. (6), pp. 776–777. The boundary law does not assert a finite pointwise height law in the interior.

## Sources

- R. Kenyon, [*Conformal invariance of domino tiling*](https://doi.org/10.1214/aop/1019160260), Ann. Probab. 28 (2000), 759–795, §1, Theorem 1, p. 760; §2.1–2.2.1, pp. 762–765 (component conventions and tiling-independent height differences); §5.3, pp. 774–775 (approximation); Proposition 15, Eqs. (7)–(8), pp. 778–779 (kernel covariance); §6.1, pp. 783–784, and Lemma 22, p. 788 (moment invariance and convergence in law).
