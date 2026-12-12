# Units and geometric inverses of Hahn series

A geometric sum makes sense for a positive-order Hahn series because each coefficient receives only finitely many contributions. It gives an inverse for one minus that series. For a general series, the leading term matters twice: its coefficient must be invertible to normalize it, and its exponent must be removable by a shift available in the exponent monoid. Under stronger hypotheses this gives an exact unit test.

## The formal geometric inverse

- [Only finitely many powers contribute at a given exponent](finite-contributions.md)
- [The formal geometric sum inverts one minus a positive-order series](geometric-sum.md)
- [A positive-order perturbation of one is a unit](units-near-one.md)

## Tests using the leading term

- [An invertible leading coefficient and exponent suffice for a unit](invertible-leading-term.md)
- [Over a domain the leading coefficient detects units for group exponents](unit-test-over-a-domain.md)

## The inverse over a field

- [The inverse of a Hahn series from its normalized leading term](normalized-inverse.md)

## Related results

- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)
- [A countable allowance for the support of an inverse](https://github.com/facebookresearch/atlas-lean/blob/858ae4859ada2b77f01f7b02894da1ff9ba715c4/graph/roadmap/RingTheory/formal-power-series/hahn-series/cardinality-and-support-of-hahn-series/bound-for-an-inverse.md)
- [The terms of a power series at a positive-order Hahn series](https://github.com/facebookresearch/atlas-lean/blob/c6c82ff44fa1846d46700535d4af8f20bbbf8ea3/graph/roadmap/RingTheory/formal-power-series/hahn-series/power-series-evaluation-in-hahn-series/terms-at-positive-order.md)

## Sources

- Jörn Müller and Alexander Strohmaier, [*The theory of Hahn-meromorphic functions, a holomorphic Fredholm theorem, and its applications*](https://msp.org/apde/2014/7-3/apde-v7-n3-p08-p.pdf), *Analysis & PDE* 7 (2014), §2, paragraph following Proposition 2.2, pp. 747–748, for geometric inversion with an ordered abelian exponent group, not the general monoid unit criteria.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [formal powers and their sum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L691-L772) and [units and inversion](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L778-L891).
