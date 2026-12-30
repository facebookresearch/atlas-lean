# Uniform bi-Hölder optimal transport under weak MTW, as a statement

Let $M$ be a compact connected smooth Riemannian manifold without boundary of dimension $n\ge2$, with its Riemannian distance. Use the cost $c(x,y)=d(x,y)^2/2$. For $x\in M$ define $I_x=\{v\in T_xM:\exists a>1,\ d(x,\exp_x(av))=a\|v\|\}$. Here the source chooses a time-one endpoint of a smooth complete geodesic with the prescribed base point and initial velocity, locally minimizing at constant speed $\|v\|$; if no such geodesic exists, the totalized endpoint is $x$. Identification with the native exponential requires existence and uniqueness for these initial data. Weak MTW means that, for every $x$, $v\in I_x$, and $\xi,\eta\in T_xM$ with $\langle\xi,\eta\rangle=0$,

$$-\tfrac32\partial_s^2\partial_t^2 c(\exp_x(t\xi),\exp_x(v+s\eta))\big|_{s=t=0}\ge0.$$

Use the $n$-dimensional Hausdorff volume normalized to agree with Euclidean Lebesgue volume. Fix real bounds $0<\ell\le h$ such that the admissible density class is nonempty, where admissibility is a.e. measurability, integrability with integral one, and $\ell\le\rho\le h$ a.e. This is the statement that, if weak MTW holds, there are $0<\alpha\le1$, $C\ge0$ such that for every pair of admissible densities $\rho_0,\rho_1$ there is a homeomorphism $T:M\to M$ carrying $\rho_0\,d\mathrm{vol}$ to $\rho_1\,d\mathrm{vol}$ and minimizing $\int c(x,T(x))\rho_0(x)\,d\mathrm{vol}(x)$ among all measurable maps with that pushforward. The statement also includes that every optimal map equals $T$ almost everywhere for the source measure, and that both $T$ and $T^{-1}$ are globally Hölder with the **same** exponent $\alpha$ and constant $C$, which are fixed before choosing the pair on this manifold.

Figalli, Gallouët and Rifford (2015) give (MTW) and the convexity of all injectivity domains as necessary for the continuity of optimal transport maps between densities bounded away from zero and infinity (their Theorem 1.3), and as sufficient in dimension two (Theorem 1.4); they wrote that proving Villani's conjecture, that all injectivity domains are convex under (MTW), "will give a very nice formulation of necessary and sufficient conditions for regularity of optimal transport maps", and they proved it for nonfocal manifolds (their Theorem 1.7). A proof of the statement here has been claimed in an OpenAI preprint, "Uniform Bi-Hölder Transport from Weak MTW" (25 September 2026).

## Depends on

- [Riemannian volume](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-volume/riemannian-volume.md)
- [Convexity of tangent injectivity domains under weak MTW, as a statement](weak-mtw-implies-convex-tangent-injectivity-domains.md)
- [Transport continuity for the quadratic geodesic cost](quadratic-geodesic-transport-continuity.md)

## Proof depends on

- [Convexity of tangent injectivity domains under weak MTW, as a statement](weak-mtw-implies-convex-tangent-injectivity-domains.md)
- [Existence and uniqueness for the quadratic geodesic Monge problem](quadratic-geodesic-monge-existence-uniqueness.md)

## Expansion

The quadratic Monge theorem supplies a measurable optimizer and uniqueness up to a source-null set. The [surface continuity criterion](transport-continuity-criterion-on-surfaces.md) gives continuity in dimension two under weak MTW and convexity of every tangent injectivity domain, without providing a quantitative modulus. The remaining proof must identify the prescribed endpoint with the Riemannian exponential, establish tangent injectivity-domain convexity without a nonfocality assumption, and obtain a homeomorphism with common Hölder bounds for the map and its inverse uniformly over the admissible density pairs.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.WeakMTWTransport.uniform_biHolder_transport` in the challenge file [lean/ComparatorChallenges/BiholderTransport.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BiholderTransport.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/BiholderTransport.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/360.md)
- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>: Section 1, Theorems 1.3, 1.4 and 1.7 and Villani's Conjecture, and Section 4; read in the author's copy, <https://people.math.ethz.ch/~afigalli/papers-pdf/On-the-convexity-of-injectivity-domains-on-nonfocal-manifolds.pdf>.
- OpenAI, *Uniform Bi-Hölder Transport from Weak MTW* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Uniform-Bi-Holder-Transport-from-Weak-MTW-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
