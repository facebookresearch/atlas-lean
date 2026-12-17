# Embedding the exponents of a Hahn series

An embedding of exponent sets moves the terms of a series without changing their coefficients. Reading the coefficients back on the image recovers the original series. To transport a sum, it is enough to embed the ordered sets; to transport a convolution product, the embedding must also respect addition of exponents.

## Moving the support

- [Extending a Hahn series by zero along an order embedding](extension-by-zero.md)
- [Extending the exponent set is injective on Hahn series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L494 "HahnSeries.embDomain_injective")
- [The least exponent is carried to its image](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L502 "HahnSeries.orderTop_embDomain")

## Arithmetic after reindexing

- [Reindexing commutes with addition of Hahn series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Addition.lean#L289 "HahnSeries.embDomain_add")
- [Reindexing preserves convolution when exponents add compatibly](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L839 "HahnSeries.embDomain_mul")
- [The homomorphism induced by an additive embedding of exponents](unital-homomorphism.md)

## Related results

- [Expansion of Laurent series](../expansion-and-decimation-of-laurent-series/expand.md)
- [Expansion and decimation of Laurent series](../expansion-and-decimation-of-laurent-series/README.md)
- [Exponent-indexed coefficient map on Hahn series](../exponent-indexed-coefficient-maps-on-hahn-series/graded-coefficient-map.md)

## Sources

- Salma Kuhlmann and Michele Serra, [*The automorphism group of a valued field of generalised formal power series*](https://arxiv.org/pdf/2107.03362v1), arXiv:2107.03362v1, Definition 3.5.2, equation (3.20), p. 15, for the case of an automorphism of a Hahn field obtained by relabelling the ordered exponent group and fixing the coefficient field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [extension of the exponent set](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Basic.lean#L430-L516), [addition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Addition.lean#L285-L297) and [multiplication and the resulting homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L835-L891).
