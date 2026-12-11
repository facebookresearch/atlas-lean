# Undecidability of polynomial systems in positive characteristic

Let $K$ be a field of characteristic $p>0$ and $t$ an indeterminate. No algorithm decides, for every finite system of polynomial equations with coefficients in $\mathbb F_p[t]$, whether it has a simultaneous solution in $K[t]$. The input names $t$, and coefficients in the solutions need not belong to $\mathbb F_p$.

## Proof sketch

Kharlampovich and Myasnikov use Denef’s interpretation of arithmetic in $K[t]$ in positive characteristic. An interpretation by equations translates solvability into solvability of polynomial systems. Garcia-Fritz and Pasten also state the systems result with integer polynomial coefficients reduced modulo the characteristic, including the case of a single polynomial ring.

For comparison, the [existential theory of polynomial rings](../../../NumberTheory/function-fields/undecidability-in-function-fields/polynomial-rings-are-existentially-undecidable.md) allows negations as well as equations.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The arithmetic in Denef’s positive-characteristic reduction](arithmetic-in-denefs-positive-characteristic-reduction.md)
- [An interpretation by equations translates finite systems](translation-of-finite-systems-by-equations.md)

## Sources

- O. Kharlampovich and A. Myasnikov, [“Equations in algebras”](https://doi.org/10.1142/S0218196718400064), *International Journal of Algebra and Computation* 28 (2018), 1517–1533; §3.1, Theorems 2 and 3, one-variable case of [arXiv:1606.03617v2](https://arxiv.org/pdf/1606.03617v2).
- J. Denef, [“The Diophantine problem for polynomial rings of positive characteristic”](https://doi.org/10.1016/S0049-237X%2808%2971623-9), *Logic Colloquium ’78*, North-Holland, 1979, pp. 131–145; cited by Kharlampovich and Myasnikov as [9].
- N. Garcia-Fritz and H. Pasten, [“Uniform positive existential interpretation of the integers in rings of entire functions of positive characteristic”](https://doi.org/10.1016/j.jnt.2015.04.018), *Journal of Number Theory* 156 (2015), 368–393; [introduction and Theorem 1.4](https://www.mat.uc.cl/~hector.pasten/preprints/H10anaJNT.pdf), with the trivial absolute value.
