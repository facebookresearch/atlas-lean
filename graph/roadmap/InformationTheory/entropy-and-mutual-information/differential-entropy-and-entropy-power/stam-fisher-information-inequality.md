# Stam–Blachman Fisher information inequality

The reciprocal Fisher information of a sum of independent random variables is at least the sum of the reciprocal Fisher informations, with equality only for Gaussian variables.

**Theorem (Stam, 1959; Blachman, 1965).** For a real random variable $X$ with a differentiable density $f$, let $J(X) = \int (f'(x))^2 / f(x)\, dx$ be its Fisher information (location parameter), possibly infinite. If $X$ and $Y$ are independent with finite Fisher informations, then

$$
\frac{1}{J(X + Y)} \ge \frac{1}{J(X)} + \frac{1}{J(Y)},
$$

with equality if and only if $X$ and $Y$ are Gaussian.

## Expansion

Let $\rho_X = f'_X/f_X$ be the score of $X$. The score of $X + Y$ is the conditional expectation $\rho_{X+Y}(X + Y) = E[\lambda \rho_X(X) + (1 - \lambda)\rho_Y(Y) \mid X + Y]$ for every $\lambda \in [0, 1]$. Jensen's (or the $L^2$ projection) inequality gives $J(X + Y) \le \lambda^2 J(X) + (1 - \lambda)^2 J(Y)$, and optimizing over $\lambda$ yields the inequality. Equality forces the scores to be linear, hence Gaussian densities.

Key unstated prerequisites needed before this node is ready for formalization:

- Fisher information of a location family and the score function.
- Conditional expectation as an $L^2$ projection.

## Depends on

- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)

## Proof depends on

- [Fisher information](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/fisher-information.md)
- [Cramér–Rao inequality](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Sources

- A. J. Stam, "Some inequalities satisfied by the quantities of information of Fisher and Shannon", *Information and Control* 2(2) (1959), 101–112, [doi:10.1016/S0019-9958(59)90348-1](https://doi.org/10.1016/S0019-9958%2859%2990348-1) (inequality for Fisher information).
- N. M. Blachman, "The convolution inequality for entropy powers", *IEEE Transactions on Information Theory* 11(2) (1965), 267–271, [doi:10.1109/TIT.1965.1053768](https://doi.org/10.1109/TIT.1965.1053768) (proof and equality case).
