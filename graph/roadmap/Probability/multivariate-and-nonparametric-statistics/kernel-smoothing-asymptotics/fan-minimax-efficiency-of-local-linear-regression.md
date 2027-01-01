# Fan's minimax efficiency of local linear regression

Local linear regression with the Epanechnikov kernel is the best linear smoother in the minimax sense for functions close to linear at a point, and it loses at most about eleven percent of root risk relative to all estimators in the Gaussian regression model.

**Theorem (Fan).** Let $(X_i, Y_i)$, $i = 1, \dots, n$, be i.i.d. with $Y_i = m(X_i) + \sigma(X_i)\varepsilon_i$, where $\varepsilon_i$ are i.i.d. $N(0, 1)$ independent of the $X_i$, $X$ has a density $p$ continuous and positive at an interior point $x_0$, and $\sigma$ is continuous and positive at $x_0$. Let

$$
\mathcal{C}_2 = \bigl\{ m : |m(x) - m(x_0) - m'(x_0)(x - x_0)| \le \tfrac{C}{2}(x - x_0)^2 \text{ for all } x \bigr\},
$$

where $C > 0$, and consider the conditional risks $R(\hat m) = \sup_{m \in \mathcal{C}_2}\mathbb{E}[(\hat m - m(x_0))^2 \mid X_1, \dots, X_n]$. Let $R_L(n)$ be the infimum of $R$ over linear smoothers $\sum_i w_i(X_1, \dots, X_n) Y_i$ and $R_N(n)$ the infimum over all estimators. Then, in probability,

$$
R_L(n) = \frac34\, 15^{-1/5}\Bigl(\frac{\sqrt{C}\,\sigma^2(x_0)}{n\,p(x_0)}\Bigr)^{4/5}(1 + o_P(1)),
$$

this value is attained asymptotically by the local linear smoother with the Epanechnikov kernel $K(u) = \tfrac34(1 - u^2)_+$ and bandwidth $h_n = \bigl(15\sigma^2(x_0)/(p(x_0)C^2 n)\bigr)^{1/5}$ (with the estimator set to $0$ when the local design matrix is singular, an event of vanishing probability), and

$$
\liminf_{n \to \infty}\frac{R_N(n)}{R_L(n)} \ge (0.894)^2 \quad \text{in probability}.
$$

## Expansion

The node needs: the local linear estimator as a weighted least squares fit and its equivalent-kernel representation; conditional bias, when the local design matrix is nonsingular, bounded uniformly over $\mathcal{C}_2$ by $\tfrac{C}{2}\sum_i |w_i|(X_i - x_0)^2$ and conditional variance $\sum_i w_i^2\sigma^2(X_i)$; minimization of the worst-case conditional risk over kernels and bandwidths, where the Epanechnikov kernel solves the resulting variational problem; the linear minimax lower bound by solving the quadratic program over weights; and, for all estimators, a reduction via the modulus of continuity to the Gaussian bounded normal mean problem, which yields the constant $0.894$. Singular local design matrices occur with probability tending to zero and are handled by the stated convention.

## Depends on

- [Asymptotic normality of the Nadaraya–Watson estimator](asymptotic-normality-of-nadaraya-watson-estimator.md)

## Proof depends on

- [Asymptotic normality of the Nadaraya–Watson estimator](asymptotic-normality-of-nadaraya-watson-estimator.md)
- [Le Cam's two-point bound](../../statistical-estimation/minimax-lower-bounds/lecam-two-point.md)

## Sources

- J. Fan, "Local linear regression smoothers and their minimax efficiencies", *The Annals of Statistics*, 1993, Theorems 1 to 4, <https://doi.org/10.1214/aos/1176349022>.
