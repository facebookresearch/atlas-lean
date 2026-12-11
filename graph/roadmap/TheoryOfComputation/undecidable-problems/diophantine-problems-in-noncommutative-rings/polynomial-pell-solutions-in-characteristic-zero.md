# Polynomial Pell solutions in characteristic zero

Let $R$ be an integral domain of characteristic zero. The solutions in $R[t]^2$ of $X^2-(t^2-1)Y^2=1$ are $(1,0)$, $(-1,0)$, and the pairs

$$
(\varepsilon T_n(t),\delta U_{n-1}(t)),\qquad n\ge 1,\quad \varepsilon,\delta\in\{-1,1\}.
$$

Here the Chebyshev polynomials of both kinds satisfy $P_{j+2}=2tP_{j+1}-P_j$. Their initial values are $T_0=1$, $T_1=t$, $U_0=1$ and $U_1=2t$.

## Proof sketch

Adjoin $u$ with $u^2=t^2-1$. The equation becomes $(X+uY)(X-uY)=1$. In the rational parametrization of that conic used by Kharlampovich and Myasnikov, the factors have zeros and poles only at the two points with parameter $1$ or $-1$. They obtain $X+uY=\pm(t+u)^m$ with $m\in\mathbb Z$, whose two coordinates give the stated polynomials.

## Depends on

- [Domain](../../../Algebra/rings-and-fields/domain.md)
- [Polynomials in one variable](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None.

## Sources

- O. Kharlampovich and A. Myasnikov, [“Equations in algebras”](https://doi.org/10.1142/S0218196718400064), *International Journal of Algebra and Computation* 28 (2018), 1517–1533; §3.1, recurrences preceding Lemma 5, Lemma 5 and its proof sketch of [arXiv:1606.03617v2](https://arxiv.org/pdf/1606.03617v2).
