# Integer values of polynomial Pell coordinates at one

Let $K$ be a field of characteristic zero and let $t$ be an indeterminate. Take the second coordinates of polynomial solutions $(U,V)\in K[t]^2$ to

$$
U^2-(t^2-1)V^2=1.
$$

Their values $V(1)$ form exactly the image of $\mathbb Z$ in $K$, including zero.

## Proof sketch

The polynomial Pell solutions are described by Chebyshev polynomials. At positive index $n$, the second coordinates are, up to sign, the second-kind polynomials $U_{n-1}(t)$; their values at one are $\pm n$. The constant solutions $(\pm1,0)$ supply zero.

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Polynomial Pell solutions in characteristic zero](polynomial-pell-solutions-in-characteristic-zero.md)

## Sources

- O. Kharlampovich and A. Myasnikov, [“Equations in algebras”](https://doi.org/10.1142/S0218196718400064), *International Journal of Algebra and Computation* 28 (2018), 1517–1533; §3.1, Lemma 5 and the one-variable case in the proof of Theorem 1 of [arXiv:1606.03617v2](https://arxiv.org/pdf/1606.03617v2).
- The evaluation of the second-kind Chebyshev polynomial is also stated and proved in Mathlib: [`Polynomial.Chebyshev.U_eval_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Chebyshev.lean#L325-L331). This is the evaluation step, not the classification of Pell solutions.
