# The power torsion of the injective hull of the residue field

Let $(R, \mathfrak m, \kappa)$ be a commutative Noetherian local ring, let $E$ be an [injective hull](injective-hull.md) of $\kappa$, and for $n \ge 1$ let $E_n = \{x \in E : \mathfrak m^n x = 0\}$. Then:

1. $E = \bigcup_{n \ge 1} E_n$;
2. $E_n$ is an injective hull of $\kappa$ over the ring $R/\mathfrak m^n$;
3. for every $R$-module $M$ of finite length, $\operatorname{Hom}_R(M, E)$ has the same length as $M$; in particular $E_n$ has the same finite length as $R/\mathfrak m^n$;
4. the map $R/\mathfrak m^n \to \operatorname{Hom}_R(E_n, E_n)$ that sends the class of $r$ to the multiplication by $r$ is an isomorphism of rings.

## Depends on

- [Injective hull of a module](injective-hull.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Residue field of a local ring](../../local-rings-and-residue-fields/residue-field-local-ring.md)
- [Length of a module](../filtrations-and-hilbert-functions/module-length.md)

## Proof depends on

- [Krull's intersection theorem for finitely generated modules over a Noetherian local ring](../../adic-and-derived-completion/krull-intersection-theorem.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)

## Expansion

A good expansion gives separate pages for the exactness of $\operatorname{Hom}_R(-, E)$ for an injective module $E$ and for the equality of lengths in the third item.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 47.7 (Injective hull of the residue field), Lemmas 47.7.1 and 47.7.3, <https://stacks.math.columbia.edu/tag/08Z1>, for the union and for the torsion
  submodules as injective hulls (not read; unverified).
- The Stacks Project, version a04446e (28 July 2026), Section 47.6, Lemmas 47.6.1, <https://stacks.math.columbia.edu/tag/08YX>, and 47.6.2, <https://stacks.math.columbia.edu/tag/08YY>, for the third and the fourth item over an artinian local ring, here
  applied to $R/\mathfrak m^n$ with its injective hull $E_n$ from the second item (not read; unverified).
- The third item for all $R$-modules of finite length over $R$ itself is derived here.
