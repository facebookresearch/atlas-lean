# Residue and sign of the Kolyvagin class at one prime

Keep $E,K,p$, the Heegner system, the Kolyvagin prime $\ell$ and the point $Q_\ell$ of [Galois invariance of the derived Heegner point](galois-invariance-of-the-derived-heegner-point.md). Write $\bar\kappa(\ell)\in H^1(K,E)[p]$ for the inflation of the class on $\widetilde G_\ell$ represented by

$$
\sigma\longmapsto\frac{(\sigma-1)Q_\ell}{p}\in E(H_\ell).
$$

Division here is unique. Choose any Kummer lift $\kappa(\ell)\in H^1(K,E[p])$ of $\bar\kappa(\ell)$. Here $H^1$ denotes continuous Galois cohomology. Let $\partial_\ell$ be localization at $\ell$ followed by quotienting by the unramified subgroup. Let $\tau$ be complex conjugation and $\varepsilon$ the sign of $L(E/\mathbb Q,s)$.

Then $\kappa(\ell)$ satisfies the local Kummer condition at every place away from $\ell$, and

$$
\partial_\ell\kappa(\ell)\ne0\quad\Longleftrightarrow\quad P_K\notin pE(K_\ell).
$$

Moreover $\tau\bar\kappa(\ell)=\varepsilon\bar\kappa(\ell)$.

## Depends on

- [Kolyvagin primes controlling the dual Selmer group](kolyvagin-primes-controlling-the-dual-selmer-group.md)
- [Galois invariance of the derived Heegner point](galois-invariance-of-the-derived-heegner-point.md)
- [No `p`-torsion over Galois extensions of dihedral type, from surjectivity of `galRep`](../../../AlgebraicGeometry/elliptic-curves/torsion-and-galois-representations/galois-action-on-torsion-points/add-order-of-ne-of-surjective-gal-rep.md), for injectivity of multiplication by $p$ over $H_\ell$
- [Analytic continuation and functional equation of the $L$-function of an elliptic curve over $\mathbb{Q}$](../../zeta-l-functions/root-number-and-parity/functional-equation-of-the-l-function-of-an-elliptic-curve.md), for the coefficients $a_\ell$ and the sign over $\mathbb Q$
- [Kummer Map](../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-kummer-map-of-an-elliptic-curve/kummer-map.md), for the local Kummer maps
- [The Shafarevich–Tate and Selmer groups of an abelian variety](../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/selmer-and-shafarevich-tate-groups.md), for the $p$-Selmer conditions
- [Unramified classes under local duality](../../algebraic-number-theory/galois-representations/galois-cohomology-of-local-fields/unramified-classes-under-local-duality.md), for the unramified subgroup

## Proof depends on

- [Range kummer Map](../../../AlgebraicGeometry/elliptic-curves/descent-selmer-and-tate-shafarevich/the-kummer-map-of-an-elliptic-curve/range-kummer-map.md), for the ambiguity in a lift
- [Kolyvagin's derivative operator and complex conjugation](../heegner-point-construction/of-mul-derivative-eq-neg-add-smul-sum-mu.md), for conjugation of the derivative
- [Places of good reduction](../cassels-tate-pairing/selmer-and-shafarevich-tate-groups/places-of-good-reduction.md), for the vanishing of $H^1(G_v/I_v,E(K_v^{\mathrm{nr}}))$ at a place of good reduction, including $v\mid p$

## Expansion

- Establish the connecting map over $H_\ell$, inflation and the lift through the global Kummer sequence. Treat bad reduction using the imposed local quotient condition. At good places away from $p\ell$, compare the unramified and Kummer conditions.
- At $v\mid p$, check unramifiedness of the ring class extension and apply the good-reduction vanishing to the inflated class with coefficients in $E$, then local Kummer exactness. Do not use an unramifiedness assertion for $E[p]$ at these places.
- Identify the local class by evaluation at $\sigma_\ell$ and reduction as in (10.11). Track $n_\ell/p$ and $a_\ell/p$ in the residue computation.
- Compute conjugation on the derivative using the reflection law, controlling the trace term and torsion before passing to the inflated class.

## Sources

- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=124), CBMS 101 (2004), author's pagination, §10.1, pp. 114–116, the residue map, the example after Definition 10.7 and Definition 10.12, for the local conditions.
- H. Darmon, [*Rational Points on Modular Elliptic Curves*](https://www.math.mcgill.ca/darmon/pub/Articles/Research/36.NSF-CBMS/chapter.pdf#page=129), CBMS 101 (2004), author's pagination, §10.2, Remark 10.20, (10.9)–(10.10) and the construction through inflation and lifting, pp. 119–120, for the class; Proposition 10.21, pp. 120–121, for the local conditions, nonvanishing criterion and sign of the inflated class.
