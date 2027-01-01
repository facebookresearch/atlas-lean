# Contracting powers of an intersection at one coordinate prime

Let $R=k[x_0,\ldots,x_n]$ over a field $k$. Let $\mathcal E$ be a nonempty family of pairwise incomparable nonempty subsets of $\{0,\ldots,n\}$ under inclusion. Put $P_E=(x_i:i\in E)$ and $I=\bigcap_{E\in\mathcal E} P_E$. For each $E\in\mathcal E$ and integer $s\ge1$,

$$
I^s R_{P_E}\cap R=P_E^s
=\left\{f\in R:\sum_{i\in E} a_i\ge s\text{ for each term }x^a\text{ with nonzero coefficient in }f\right\}.
$$

The first expression denotes contraction along the localization map.

## Depends on

- [Primality of a coordinate ideal](../coordinate-primes.md)
- [Sum, intersection and product of two ideals](../../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md)
- [Localization of a module at a multiplicatively closed subset](../../../../../Algebra/modules/module-localization.md) applied to the ring at the complement of a prime.

## Proof depends on

- [The support test for coordinate ideals](../coordinate-membership.md)
- [Membership in a monomial ideal](../membership.md)
- [Membership in the saturation](../../../localization-of-rings-and-modules/localization-of-ideals-and-submodules/mem-localized-at.md): clearing a denominator identifies contraction with saturation by the complement of the prime.
- The polynomial ring over a field is a domain, so the product of two nonzero lowest homogeneous parts for the degree in the selected variables is nonzero.

## Expansion

Check the source for the power and localization conventions. Multiply by a product of variables outside the chosen prime to clear all the other components. Track the lowest degree in the chosen variables under multiplication.

## Sources

- Susan M. Cooper, Robert J. D. Embree, Huy Tài Hà and Andrew H. Hoefel, *Symbolic powers of monomial ideals*, DOI 10.1017/S0013091516000110, for the containment problem.
