# Binomial powers of principal Hahn units

A Hahn unit that differs from one by a series of positive order can be raised to an exponent from a binomial ring. The binomial sum stays near one, and addition of exponents becomes multiplication of units. For a perturbation consisting of a single monomial, its coefficient at each specified multiple of the exponent has a closed formula.

## The binomial family and its sum

- [The formal binomial family of a Hahn series](binomial-family.md)
- [Positive-index terms of the binomial family have positive order](positive-order-terms.md)
- [The binomial sum is again one plus a positive-order series](sum-near-one.md)

## Powers of principal units

- [Raising a principal Hahn unit to a binomial-ring exponent](raising-a-principal-unit.md)
- [Adding exponents multiplies powers of a principal Hahn unit](adding-exponents.md)
- [A coefficient of a binomial power at a multiple of a positive exponent](coefficient-at-a-multiple.md)

## Related results

- [The binomial coefficient operation on a binomial structure](https://github.com/facebookresearch/atlas-lean/blob/671d2a87932e902d49d399a99905116451732395/graph/roadmap/RingTheory/ideals-and-constructions/witt-vectors/binomial-rings-and-integer-valued-polynomials/binomial-coefficient-operation.md)
- [The terms of a power series at a positive-order Hahn series](https://github.com/facebookresearch/atlas-lean/blob/c6c82ff44fa1846d46700535d4af8f20bbbf8ea3/graph/roadmap/RingTheory/formal-power-series/hahn-series/power-series-evaluation-in-hahn-series/terms-at-positive-order.md)
- [The formal sum from its coefficient slices](https://github.com/facebookresearch/atlas-lean/blob/161e6b24fe3e74b636a9e962153019513a7edcb6/graph/roadmap/RingTheory/formal-power-series/hahn-series/summable-families-of-hahn-series/formal-sum.md)

## Sources

- G. A. Edgar, [*Transseries for Beginners*](https://people.math.osu.edu/edgar.2/preprints/trans_begin/beginners.pdf), author’s preprint, Definition 3.87, p. 30, for the real exponent on a small transseries perturbation of one, not the general binomial-ring construction.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [summable binomial families](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L29-L92) and [powers and the monomial coefficient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Binomial.lean#L98-L123).
