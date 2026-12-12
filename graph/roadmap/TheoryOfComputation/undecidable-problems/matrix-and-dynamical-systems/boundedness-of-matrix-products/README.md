# Boundedness of matrix products

The two questions are about finite products of a nonempty finite set $\Sigma$ of square rational matrices of a common size. In a switched system $x_{t+1}=A_t x_t$, each $A_t\in\Sigma$ can be chosen independently; the joint spectral radius measures the maximal asymptotic growth rate of the products. No algorithm decides either boundedness of all products or whether the joint spectral radius is at most one, even for two generators.

## The two decision problems

- [Boundedness of products is undecidable for two rational matrices](undecidable-product-boundedness.md)
- [The unit joint spectral radius threshold is undecidable for two rational matrices](undecidable-unit-spectral-radius.md)

## From automata to a pair of matrices

- [A reset matrix encodes a strict cut-point language](cutpoint-reset-family.md)
- [Strict cut-point emptiness reduces to two rational matrices](pfa-emptiness-to-matrix-pairs.md)

## Matrix products and radii

- [Maximum row-sum seminorm of a matrix](maximum-row-sum-norm.md)
- [Bounded products of a finite matrix set](bounded-matrix-products.md)
- [Joint spectral radius of a finite matrix set](joint-spectral-radius.md)
- [The joint spectral radius is a norm-independent limit](joint-spectral-radius-limit.md)
- [Generalized spectral radius of a finite matrix set](generalized-spectral-radius.md)
- [A finite product bounds the generalized spectral radius from below](product-spectral-radius-bound.md)
- [The generalized and joint spectral radii agree](berger-wang-equality.md)

The joint spectral radius is independent of the matrix norm. For a submultiplicative norm, in particular an induced norm, the limit superior in its definition is a limit. The 2000 survey distinguishes approximation from a decision procedure: arbitrarily accurate approximations can distinguish a joint spectral radius above one from one below one, but the procedure need not terminate at equality. The survey reports that decidability of the strict test $\widehat\rho(\Sigma)<1$ was open at that time.

The same survey contrasts maximal growth with **minimal** growth. For the lower spectral radius it uses

$$
\check\rho(\Sigma)=\lim_{k\to\infty}\min_{A_1,\ldots,A_k\in\Sigma}\|A_1\cdots A_k\|^{1/k}.
$$

For integer matrices, this radius is zero exactly when some nonempty product is zero; otherwise it is at least one. The survey uses [undecidability of matrix mortality](../matrix-mortality-and-freeness/mortality-of-3-3-integer-matrices-is-undecidable.md) to rule out even arbitrarily accurate approximation of the lower spectral radius. This is a different reduction from the [probabilistic-automaton emptiness](../../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/emptiness-problem-for-probabilistic-automata.md) argument for the two problems above.

## Sources

- V. D. Blondel and J. N. Tsitsiklis, [“A survey of computational complexity results in systems and control”](https://web.mit.edu/people/jnt/Papers/J080-00-vb-survey.pdf), *Automatica* 36(9) (2000), 1249–1274, [doi:10.1016/S0005-1098(00)00050-9](https://doi.org/10.1016/S0005-1098%2800%2900050-9): the computational input conventions and §3.5, pp. 1259–1260, on switched systems, approximation, the two undecidable tests and the contrast with mortality.
- V. D. Blondel and J. N. Tsitsiklis, [“The boundedness of all products of a pair of matrices is undecidable”](https://web.mit.edu/people/jnt/Papers/J081-00-vb-products.pdf), *Systems & Control Letters* 41(2) (2000), 135–140, [doi:10.1016/S0167-6911(00)00049-9](https://doi.org/10.1016/S0167-6911%2800%2900049-9): §1, pp. 135–136, for the radii and the norm-independent limit; §2, Theorems 1–2, for the reductions and undecidability.
