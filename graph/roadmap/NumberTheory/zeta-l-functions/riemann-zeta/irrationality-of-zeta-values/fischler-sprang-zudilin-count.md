# Fischler–Sprang–Zudilin's irrationality-count bound

For an odd integer $s\ge3$, define

$$
N(s)=\#\{k\in\mathbb Z:3\le k\le s,\ k\text{ odd},\ \zeta(k)\notin\mathbb Q\}.
$$

For every real $\varepsilon$ with $0<\varepsilon<1$, there exists an integer $S\ge3$ such that every odd integer $s\ge S$ satisfies

$$
N(s)\ge 2^{(1-\varepsilon)\log s/\log\log s}.
$$

The logarithms are natural. This is the 2019 bound on the number of irrational values, not a lower bound of this size on the dimension of their rational span.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](zeta-series-at-integers.md)
- [FSZ shifted Hurwitz-zeta linear forms](hypergeometric-linear-forms/fsz-shifted-hurwitz-zeta-linear-forms.md)
- [FSZ denominators of the linear-form coefficients](hypergeometric-linear-forms/fsz-denominators-of-the-linear-form-coefficients.md)
- [Uniform asymptotics for Fischler–Sprang–Zudilin shifted linear forms](hypergeometric-linear-forms/fsz-uniform-asymptotics.md)
- [Generalized Vandermonde positivity and divisor-sum elimination of odd zeta values](hypergeometric-linear-forms/generalized-vandermonde-positivity-and-elimination.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Expansion

The simultaneous linear forms and arithmetic estimates below are the prerequisites to separate in an expansion.

Follow Theorem 2 and its proof in the cited paper. Construct the related linear forms obtained from shifted rational-function sums, prove their common-denominator and size estimates, and establish the elimination step using divisors of the auxiliary integer. Optimize that integer to produce the displayed lower bound. Track the number of eliminated zeta values, rather than replacing the argument with a linear-independence claim.

## Sources

- S. Fischler, J. Sprang and W. Zudilin, [*Many odd zeta values are irrational*](https://www.cambridge.org/core/journals/compositio-mathematica/article/many-odd-zeta-values-are-irrational/3F6B80B30009E47D75716A96E618779D), *Compositio Mathematica* 155 (2019), Theorem 2 and the comparison with Theorem 1 immediately following it.
