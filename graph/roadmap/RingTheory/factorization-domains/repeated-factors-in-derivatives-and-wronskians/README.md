# Repeated factors in polynomial derivatives and Wronskians

For a nonzero polynomial, the radical keeps each monic irreducible factor once, while the quotient by the radical remembers the remaining copies and the original leading coefficient. This quotient divides the formal derivative, even in positive characteristic. For a pair of polynomials, the same test works on either input of their Wronskian. The two divisors are asserted separately.

## Degree conventions

- [Taking the radical does not increase the degree of a nonzero polynomial](degree-of-the-radical.md)
- [The radical bound for natural degrees includes the zero polynomial](natural-degree-including-zero.md)

## Which factors survive differentiation

- [The quotient by the radical divides the formal derivative](quotient-divides-the-derivative.md)
- [Repeated factors of the first input divide the Wronskian](wronskian-first-input.md)
- [Repeated factors of the second input divide the Wronskian](wronskian-second-input.md)

## Related results

- [The radical of an element with unique factorization](https://github.com/facebookresearch/atlas-lean/blob/fb7a431cf196f5bccb7f1e7b52d673aa40a9589b/graph/roadmap/RingTheory/factorization-domains/radicals-and-prime-factors-of-elements/element-radical.md)
- [A power divides exactly up to the extended multiplicity](https://github.com/facebookresearch/atlas-lean/blob/ab95f1ceed263d4c96ada9b5292c545483700130/graph/roadmap/RingTheory/factorization-domains/multiplicity-of-divisors/power-divisibility.md)
- [Wronskian of a finite family of polynomials](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md)

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), Definition 1, p. 2; §3, Definition 2 and Lemmas 1–2, p. 4; and the conventions for constants on p. 6. The two lemmas in §3 use nonzero input.
