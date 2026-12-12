# Artstein–Ball–Barthe–Naor monotonicity of entropy in the central limit theorem

The differential entropy of normalized sums of independent identically distributed square-integrable random variables is nondecreasing in the number of summands, resolving a question of Shannon; the Fisher information of these sums is nonincreasing.

**Theorem (Artstein–Ball–Barthe–Naor, 2004).** For a real random variable $V$ with finite variance let $h(V) = -\int f \ln f$ if $V$ has a density $f$, and $h(V) = -\infty$ otherwise; finite variance gives $h(V) < \infty$, and the integral is then well defined in $[-\infty, \infty)$. Let $J(V) = \int (f')^2/f$ be the Fisher information when $f$ is absolutely continuous with this integral finite, and $J(V) = +\infty$ otherwise. Let $X_1, X_2, \ldots$ be independent copies of a real random variable $X$ with finite variance, and let $S_n = (X_1 + \cdots + X_n)/\sqrt{n}$. Then:

1. $h(S_{n+1}) \ge h(S_n)$ for all $n \ge 1$, as an inequality in $[-\infty, \infty)$;
2. $J(S_{n+1}) \le J(S_n)$ for all $n \ge 1$, as an inequality in $[0, \infty]$.

More generally, for independent real random variables $Y_1, \ldots, Y_{n+1}$ ($n \ge 1$) with finite variances, writing $N(V) = \frac{1}{2\pi e} e^{2h(V)} \in [0, \infty)$ with $e^{-\infty} = 0$,

$$
N\Bigl(\sum_{i=1}^{n+1} Y_i\Bigr) \ge \frac1n \sum_{j=1}^{n+1} N\Bigl(\sum_{i \ne j} Y_i\Bigr).
$$

## Expansion

The Fisher information statement is proved first: a variational characterization of $J$ of a sum, as the minimal $L^2$ norm of a function whose conditional expectations reproduce the score, combined with a projection argument over the $n + 1$ leave-one-out sums, gives $J(S_{n+1}) \le J(S_n)$ whenever $J(S_n) < \infty$. The entropy statement then follows in one direction only: applying the Fisher information inequality to the Gaussian-smoothed variables $S_n + \sqrt{t} Z$, which have finite Fisher information for $t > 0$, and integrating de Bruijn's identity over $t \in (0, \infty)$ gives $h(S_{n+1}) \ge h(S_n)$ after letting the smoothing vanish, using that $h(V + \sqrt{t} Z) \to h(V)$ as $t \to 0$ for finite-variance $V$ (with value $-\infty$ allowed). The leave-one-out entropy power inequality follows similarly.

Key unstated prerequisites needed before this node is ready for formalization:

- Differential entropy and Fisher information with the extended-value conventions for laws without a density.
- The variational characterization of the Fisher information of a sum and the leave-one-out projection argument.
- De Bruijn's identity and the continuity of entropy under vanishing Gaussian smoothing for finite-variance laws.

## Depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Lindeberg–Feller central limit theorem](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Proof depends on

- [Differential entropy of a real random variable](../../../Probability/high-dimensional-probability/supermodularity-of-entropy-power/entropy.md)
- [Lindeberg–Feller central limit theorem](../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)
- [Shannon–Stam entropy power inequality](shannon-stam-entropy-power-inequality.md)
- [de Bruijn identity](de-bruijn-identity.md)
- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Sources

- S. Artstein, K. M. Ball, F. Barthe and A. Naor, "Solution of Shannon's problem on the monotonicity of entropy", *Journal of the American Mathematical Society* 17(4) (2004), 975–982, [doi:10.1090/S0894-0347-04-00459-X](https://doi.org/10.1090/S0894-0347-04-00459-X) (main theorems).
