# Convexity of tangent injectivity domains under weak MTW, as a statement

Let $M$ be a compact connected smooth Riemannian manifold without boundary of dimension $n\ge2$, with its Riemannian distance. Use the cost $c(x,y)=d(x,y)^2/2$. For $x\in M$ define $I_x=\{v\in T_xM:\exists a>1,\ d(x,\exp_x(av))=a\|v\|\}$. Here the source chooses a time-one endpoint of a smooth complete geodesic with the prescribed base point and initial velocity, locally minimizing at constant speed $\|v\|$; if no such geodesic exists, the totalized endpoint is $x$. Identification with the native exponential requires existence and uniqueness for these initial data. Weak MTW means that, for every $x$, $v\in I_x$, and $\xi,\eta\in T_xM$ with $\langle\xi,\eta\rangle=0$,

$$-\tfrac32\partial_s^2\partial_t^2 c(\exp_x(t\xi),\exp_x(v+s\eta))\big|_{s=t=0}\ge0.$$

This is the statement that, if weak MTW holds, then $I_x$ is linearly convex in $T_xM$ for every $x$. There is no prior convexity or nonfocality assumption. No separate global support or arbitrary-potential injectivity theorem is part of this endpoint.

Villani conjectured that every injectivity domain of a smooth compact Riemannian manifold satisfying the (weak) Ma–Trudinger–Wang condition (MTW) is convex. Figalli, Gallouët and Rifford (2015) stated this as "Villani's Conjecture" and proved it for nonfocal manifolds (their Theorem 1.7), which they called "a partial answer". A proof of the statement here has been claimed in an OpenAI preprint, "Global Support and Convex Injectivity Domains under Weak MTW" (25 September 2026).

## Depends on

- [Injectivity Domain](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/riemannian-exponential-map-injectivity-radius-an/injectivity-domain.md)

## Expansion

The settled [nonfocal convexity theorem](nonfocal-weak-mtw-implies-convex-injectivity-domains.md) proves the conclusion under the additional assumption of [nonfocality at the tangent cut locus](nonfocality-at-the-tangent-cut-locus.md). Its proof uses the [extended MTW tensor](extended-mtw-tensor.md) and a [uniform lower bound near the injectivity domain](extended-mtw-lower-bound-near-the-injectivity-domain.md). The unrestricted endpoint still needs a proof that does not assume this nonfocal neighborhood exists.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.WeakMTWGlobalSupport.current_main_convexity` in the challenge file [lean/ComparatorChallenges/WeakMTWGlobalSupport.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/WeakMTWGlobalSupport.lean), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/WeakMTWGlobalSupport.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/360.md)
- A. Figalli, Th. Gallouët and L. Rifford, *On the convexity of injectivity domains on nonfocal manifolds*, SIAM Journal on Mathematical Analysis 47 (2015), 969–1000, <https://doi.org/10.1137/140961821>: Section 1, Theorem 1.7 and Villani's Conjecture, and Section 4; read in the author's copy, <https://people.math.ethz.ch/~afigalli/papers-pdf/On-the-convexity-of-injectivity-domains-on-nonfocal-manifolds.pdf>.
- OpenAI, *Global Support and Convex Injectivity Domains under Weak MTW* (25 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Global-Support-and-Convex-Injectivity-Domains-under-Weak-MTW-September-25-2026/paper.pdf). The source is a preprint; no published version is listed.
