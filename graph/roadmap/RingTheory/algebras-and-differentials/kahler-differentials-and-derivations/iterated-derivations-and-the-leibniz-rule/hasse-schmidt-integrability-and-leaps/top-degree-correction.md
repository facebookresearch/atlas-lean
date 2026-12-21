# Correcting the last component along an ideal

Let $k$ be a commutative ring of positive characteristic and $R$ a polynomial ring over $k$ in any set of variables. Let $I$ be an ideal of $R$ and $m>1$ an integer invertible in $k$. Suppose $E$ is a length-$m$ Hasse–Schmidt sequence on $R$ over $k$ with $E_i(I)\subseteq I$ for $0\leq i<m$. Set

$$
H=\varepsilon_m(E)-mE_m.
$$

Then $H$ is a $k$-linear differential operator of order at most $m$ carrying $I$ into $I$, and the sequence

$$
(\mathrm{id}_R,E_1,\ldots,E_{m-1},-m^{-1}H)
$$

is an $I$-logarithmic Hasse–Schmidt sequence of length $m$ over $k$. No condition on $E_m(I)$ is assumed.

## Depends on

- [The additive order of one determines the characteristic](../../../../../Algebra/rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md), for the characteristic convention.
- [Multivariate polynomials over a commutative semiring](../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)
- [Hasse–Schmidt derivations of a commutative algebra](higher-derivations.md)
- [Logarithmic higher derivations along an ideal](ideal-preserving-sequences.md)
- [Euler logarithmic coefficients of a Hasse–Schmidt sequence](euler-logarithmic-coefficients.md)
- [Order of a differential operator between modules](../../differentials-and-infinitesimal-lifting/differential-operators-and-principal-parts/order.md)
- [Unit: an element with a two-sided inverse](../../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

- [Euler logarithmic coefficients of a Hasse–Schmidt sequence](euler-logarithmic-coefficients.md)
- [Euler logarithmic coefficients are ordinary derivations](derivation-coefficients.md)
- [Logarithmic subgroups and integrable first-component submodules](integrable-submodules.md), for inversion of the ideal-preserving truncation.
- [Order bound for a Hasse–Schmidt component](component-order-bound.md)
- [Order bound for a composition of differential operators](../../differentials-and-infinitesimal-lifting/differential-operators-and-principal-parts/composition.md)
- [Scaling, truncating and spacing the coefficient maps](changes-of-parameter.md), for truncation and for scaling a length-one sequence before spacing it by $m$.
- [Series maps and the group law for higher derivations](composition.md), for composition with that spaced sequence.
- [A relative derivation with values in a semimodule](../../differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md), for the length-one product rule.

## Sources

- M. de la Paz Tirado Hernández, [*Leaps of modules of integrable derivations in the sense of Hasse–Schmidt*](https://arxiv.org/pdf/1901.03580v1), arXiv:1901.03580v1 (11 January 2019), §2, proof of Lemma 2.1, pp. 12–13, in particular the formula for $\varepsilon_m(E)$ and the display defining $E'$ on p. 13. Published in [*Journal of Pure and Applied Algebra* **224** (2020), article 106209](https://doi.org/10.1016/j.jpaa.2019.106209) (not read; unverified).
- Tirado Hernández, same work, [Seville manuscript](https://idus.us.es/server/api/core/bitstreams/1929b720-6b22-46a7-83cf-c32076d10eba/content), Definition 1.5, p. 3, and proof of Lemma 2.1, p. 12, for preservation of the ideal and the explicit order bound.
- L. Narváez Macarro, [*Hasse–Schmidt derivations versus classical derivations*](https://arxiv.org/pdf/1810.08075v2), *A Panorama of Singularities*, Contemporary Mathematics **742** (2020), 157–179. Locations in arXiv:1810.08075v2 (7 January 2020): §1.2.14, p. 9, and Proposition 3.1.2, p. 18, for the coefficient formula and derivation over a general base.
