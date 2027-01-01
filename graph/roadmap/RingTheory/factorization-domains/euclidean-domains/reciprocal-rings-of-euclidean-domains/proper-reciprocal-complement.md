# A proper reciprocal complement of a Euclidean domain is a discrete valuation ring

Let $D$ be a commutative integral domain and $K=\operatorname{Frac}(D)$. Assume $D$ admits a Euclidean function in the sense of Definition 2.5: there is a map $f:D\setminus\{0\}\to\mathbb Z$ such that, for nonzero $a,b\in D$,

- $f(ab)\ge f(a)$;
- one can write $b=aq+r$ with $q,r\in D$, where $r=0$ or $f(r)<f(a)$.

For each nonzero $d\in D$, the element $1/d$ of $K$ is a *unit fraction*. Write $R(D)$ for the subring they generate in $K$. In Definition 2.1, $D$ is *Egyptian* if each nonzero element of $K$ is a finite sum of unit fractions with pairwise distinct denominators. By Proposition 2.4 this means exactly $R(D)=K$.

**Theorem 2.10.** If $R(D)\ne K$, then $R(D)$ is a nonfield discrete valuation ring of rank one. Moreover, $D^\times\cup\{0\}$ is a field under the operations inherited from $D$, where $D^\times$ denotes the units of $D$.

## Depends on

- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) supplies the domain hypothesis, here with commutative multiplication. For [A natural-number Euclidean function on an integral domain](../euclidean-division.md), the nonnegative normalization of the function above is $a\mapsto f(a)-f(1)$, since $f(a)\ge f(1)$.
- Use [Subring containing the identity](../../../../Algebra/rings-and-fields/subring-with-identity.md) inside $K$ to form $R(D)$; use only the reciprocals as generators, rather than adjoining them to $D$. The [Subfield](../../../../Algebra/rings-and-fields/subfield.md) in the second conclusion is the subset $D^\times\cup\{0\}$ of $K$.
- [Fraction classes of an integral domain form a field](../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) defines the field of fractions $K=\operatorname{Frac}(D)$.
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) defines the units $D^\times$ of $D$ and the nonunits.
- Here a nonfield discrete valuation ring is a [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md) that is a principal ideal domain and not a field, using [Principal ideal ring and principal ideal domain](../../principal-ideal-ring.md).

## Proof depends on

- Theorem 2.7 puts $a/b$ in $R(D)$ when $f(a)\le f(b)$ for nonzero $a,b\in D$, so comparing $a/b$ and $b/a$ gives the valuation-ring criterion of Proposition 2.4.
- In the proper case Proposition 2.11 identifies $D\cap R(D)$ with $D^\times\cup\{0\}$; this intersection is a ring and each of its nonzero elements has its inverse there.
- Choosing a nonzero nonunit $y\in D$ of least Euclidean value, the divisions on p. 5 show that every nonunit of $R(D)$ lies in $(1/y)R(D)$, and $1/y$ is itself a nonunit since $y\notin R(D)$.
- Proposition 2.6(3) and Theorem 2.7 put a power of $\pi=1/y$ in $\alpha R(D)$ for each nonzero $\alpha\in R(D)$, excluding $\alpha$ from a higher power of $\pi R(D)$ and giving the zero intersection needed for discreteness.
- [Euclidean comparison for the ring of unit fractions](euclidean-comparison-for-unit-fractions.md)
- [Valuation rings are local](../../../valuation-rings/discrete-valuation-rings/valuation-ring-local.md)
- [Intersection of a Euclidean domain with its proper reciprocal ring](intersection-with-a-proper-reciprocal-ring.md)
- [Separated powers of a nonzero principal maximal ideal in a local domain](separated-powers-of-a-principal-maximal-ideal.md)

## Expansion

Check the source for the Euclidean function and the reciprocal-ring conventions. For a nonzero nonunit $y$ of least Euclidean value, use the division $b=aq+r$ for a nonzero nonunit $a/b$ of $R(D)$. Show that $q$ is a nonunit of $D$ and use $ya/b=(y/q)(1-r/b)$ to identify the maximal ideal. Compare $b$ with powers of $y$ to verify separation before applying the local criterion.

## Sources

- Neil Epstein, [*The unit fractions from a Euclidean domain generate a DVR*](https://doi.org/10.1007/s11587-024-00922-0), *Ricerche di Matematica* **74** (2025), no. 4, 2307–2313; Zbl 1589.13035. Locators for [arXiv:2305.16518v1](https://arxiv.org/abs/2305.16518v1): Definitions 2.1 and 2.5 and Proposition 2.4, p. 2; Proposition 2.6, pp. 2–3; Theorem 2.7, p. 3; Theorem 2.10 and Proposition 2.11, p. 4; proof of Theorem 2.10, p. 5.
- Related: [Localizing the reciprocal complement at height one](https://github.com/facebookresearch/atlas-lean/blob/099d48860410af63cb971a667d186a0c99438fb3/graph/roadmap/RingTheory/valuation-rings/krull-akizuki-theorem/height-one-localizations-of-a-reciprocal-ring/localizing-the-reciprocal-complement.md) concerns localizations in the two-variable polynomial case, not the entire reciprocal ring of a Euclidean domain.
