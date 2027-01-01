# Generators of symbolic powers for a plane star of lines

Let $k$ be an infinite field and put $R=k[x_0,x_1,x_2]$ with its standard grading. Let $s\ge3$, and let $h_1,\ldots,h_s\in R$ be linear forms defining distinct lines in $\mathbb P^2_k$, no three of which pass through the same point. Put

$$
P=\prod_{i=1}^s h_i,\qquad P_i=\prod_{\ell\ne i}h_\ell\quad(1\le i\le s).
$$

The reduced set of pairwise intersections has homogeneous ideal $I=\bigcap_{i<j}(h_i,h_j)$. For $m\ge1$ its symbolic power is $I^{(m)}=\bigcap_{i<j}(h_i,h_j)^m$, where the powers inside the intersection are ordinary ideal powers. The following lists generate $I^{(m)}$ in $R$:

- If $m=2r$ with $r\ge1$, take $P^r$ together with $P^{r-t}P_i^{2t}$ for $1\le t\le r$ and $1\le i\le s$.
- If $m=2r+1$ with $r\ge0$, take $P^{r-t}P_i^{2t+1}$ for $0\le t\le r$ and $1\le i\le s$.

## Depends on

- [Projective space](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md) gives the ambient plane, and [Hyperplanes as points of the dual projective space](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/incidence-theorems-and-coordinates/hyperplanes-as-points-of-the-dual-projective-space.md) identifies a line with the kernel of its defining linear form up to nonzero scalar.
- [Projective vanishing set](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/vanishing-set.md) describes homogeneous vanishing; in Definition 2.1 each pair of line equations generates the ideal of its intersection point.
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md) gives generation by a set; Definition 2.1 identifies the intersection of the powers of the point ideals with the symbolic power used here.
- [The symbolic power of a prime ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/symbolic-power.md) gives the concept; [Recovering symbolic powers of a radical ideal from its minimal primes](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/radical-ideals.md) writes $I^{(m)}$ as the intersection of the symbolic powers $(h_i,h_j)^{(m)}$ of its minimal primes, and [Ordinary and symbolic powers of a regular-sequence ideal](../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/symbolic-powers-of-prime-ideals/regular-sequence.md) gives $(h_i,h_j)^{(m)}=(h_i,h_j)^m$, since $h_i,h_j$ form a regular sequence in $R$. Together they give $I^{(m)}=\bigcap_{i<j}(h_i,h_j)^m$.
- [Point Ideal](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/point-ideal.md) and [Has Multiplicity At Least](../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/nagata-curve-degree-bound/has-multiplicity-at-least.md) describe the special case over $\mathbb C$, where membership in the $m$th power of a point ideal imposes multiplicity at least $m$ there.

## Proof depends on

- Lemma 3.5 (v1, p. 10) identifies the two lists with the maximal minors of the matrix $\Delta_m$ of pp. 9–10, using the construction of a [Minor Ideal](../../../../LinearAlgebra/multilinear-algebra/coefficient-ideals-and-determinantal-ideals/minor-ideal.md).
- The Hilbert–Burch theorem applied to these maximal minors controls the associated primes in the proof of Theorem 3.6 (v1, p. 10).
- [Localizing a primary ideal](../../../noetherian-and-artinian-rings/primary-decomposition/localizing-a-primary-ideal.md) underlies the component comparison: at the point on lines $i,j$ the other line equations are units, and the localized generators give the localization of $(h_i,h_j)^m$.

## Expansion

Formalize the generator assertion of Theorem 3.6 for a star configuration of points in the projective plane.

## Related

- [Resurgence of the point ideal of a hyperplane star configuration](https://github.com/facebookresearch/atlas-lean/blob/5c13ef6a6ebf336450f810bb4f7080f5c64d85b2/graph/roadmap/RingTheory/ideals-and-constructions/ideals-of-points-and-standard-monomials/resurgence-of-star-configurations-of-points/resurgence-of-the-point-ideal.md): Bocci and Harbourne compute a containment threshold, rather than generators of individual symbolic powers.

## Sources

- A. V. Geramita, B. Harbourne and J. Migliore, [*Star configurations in $\mathbb P^n$*](https://doi.org/10.1016/j.jalgebra.2012.11.034), *Journal of Algebra* **376** (2013), 279–299. Locators for [arXiv:1203.5685v1](https://arxiv.org/abs/1203.5685v1): infinite base field, proper intersections and symbolic powers, §2 and Definition 2.1, p. 2; notation $P,P_i$, p. 9; Lemma 3.5 and Theorem 3.6, p. 10 (generator assertion with $n=2$).
