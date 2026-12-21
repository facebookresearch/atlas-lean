# Repeated factors in polynomial derivatives and Wronskians

Let $f$ be a polynomial over a field $k$ with decidable equality. Write $r(f)$ for the product of its distinct monic irreducible factors when $f\ne0$; use $1$ for an empty product and for $r(0)$. Then the exact quotient $f/r(f)$ divides the formal derivative $f'$ in $k[X]$. This includes $f=0$ and does not require the derivative to be nonzero.

## Idea

If an irreducible factor occurs $e$ times in a nonzero polynomial, the product rule leaves at least $e-1$ copies in its derivative. Removing one copy of each factor accounts for the divisor, even when differentiation in positive characteristic kills a term. In a Wronskian $fg'-f' g$, this argument can be applied separately to either input.

Related reading: [Wronskian of a finite family of polynomials](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/polynomial-wronskian.md).

## Statements

- [The quotient by the radical divides the formal derivative](quotient-divides-the-derivative.md)
- [Repeated factors of the first input divide the Wronskian](wronskian-first-input.md) — applies the derivative divisor to the first argument.
- [Repeated factors of the second input divide the Wronskian](wronskian-second-input.md) — interchanges the two arguments; the sign change does not affect divisibility.
- [Taking the radical does not increase the degree of a nonzero polynomial](degree-of-the-radical.md) — compares the degrees before and after removing multiplicities for nonzero input.
- [The radical bound for natural degrees includes the zero polynomial](natural-degree-including-zero.md) — gives the degree comparison at zero under the natural-degree convention.

## Sources

- J. Baek and S. Lee, [*Formalizing Mason–Stothers Theorem and its Corollaries in Lean 4*](https://arxiv.org/pdf/2408.15180v1), arXiv:2408.15180v1 (27 August 2024), Definition 1, p. 2; §3, Definition 2 and Lemmas 1–2, p. 4; and the conventions for constants on p. 6. The two lemmas in §3 use nonzero input.
