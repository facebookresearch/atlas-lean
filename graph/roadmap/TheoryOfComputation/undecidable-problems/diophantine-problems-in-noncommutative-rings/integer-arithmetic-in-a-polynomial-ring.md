# Integer arithmetic in a polynomial ring of characteristic zero

For a field $K$ of characteristic zero and one indeterminate $t$, the integer ring, with addition and multiplication, has an interpretation by equations in $K[t]$ with parameter $t$. The representing polynomials need not be constant.

## Proof sketch

Use the second coordinates $V$ of solutions of $U^2-(t^2-1)V^2=1$. The integer represented by $V$ is its value at $1$. Two representatives agree there precisely when their difference is a multiple of $t-1$. Addition and multiplication of the represented integers are thus recognized by taking the sum or product of representatives modulo $t-1$.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Interpretation by equations](interpretation-by-equations.md)

## Proof depends on

- [Integer values of polynomial Pell coordinates at one](integer-residues-of-polynomial-pell-solutions.md)

## Sources

- O. Kharlampovich and A. Myasnikov, [“Equations in algebras”](https://doi.org/10.1142/S0218196718400064), *International Journal of Algebra and Computation* 28 (2018), 1517–1533; §3.1, Theorem 1, one-variable case and proof of [arXiv:1606.03617v2](https://arxiv.org/pdf/1606.03617v2).
