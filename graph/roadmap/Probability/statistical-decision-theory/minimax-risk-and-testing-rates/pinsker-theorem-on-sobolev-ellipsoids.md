# Pinsker's theorem on ellipsoids

In the Gaussian sequence model over an ellipsoid, linear estimators are asymptotically minimax among all estimators, and the linear minimax risk is given exactly by Pinsker's formula, yielding a sharp constant for Sobolev classes.

**Theorem (Pinsker).** In the Gaussian sequence model $y_j = \theta_j + \varepsilon \xi_j$, $j \ge 1$, with i.i.d. $\xi_j \sim N(0,1)$ and noise level $\varepsilon > 0$, let $\Theta(a, Q) = \{\theta \in \ell^2 : \sum_j a_j^2 \theta_j^2 \le Q\}$ with $0 \le a_1 \le a_2 \le \dots$, $a_j \to \infty$, $Q > 0$. The linear minimax risk is

$$
R_L(\varepsilon) = \inf_{c} \sup_{\theta \in \Theta(a,Q)} \mathbb{E}_\theta \sum_j (c_j y_j - \theta_j)^2 = \varepsilon^2 \sum_j \Bigl(1 - \frac{a_j}{\mu}\Bigr)_+ ,
$$

where $\mu = \mu(\varepsilon)$ solves $\varepsilon^2 \sum_j a_j (\mu - a_j)_+ = Q$, attained by $c_j^\ast = (1 - a_j/\mu)_+$. If $R_L(\varepsilon)/\varepsilon^2 \to \infty$ as $\varepsilon \to 0$, which holds for every Sobolev ellipsoid, then the minimax risk over all estimators satisfies

$$
\inf_{\hat\theta} \sup_{\theta \in \Theta(a, Q)} \mathbb{E}_\theta \|\hat\theta - \theta\|^2 = R_L(\varepsilon)(1 + o(1)) \quad (\varepsilon \to 0).
$$

For the Sobolev ellipsoid $a_j = (\pi j)^\beta$, $\beta > 0$, this equals $P(\beta, Q)\, \varepsilon^{4\beta/(2\beta+1)}(1 + o(1))$ with Pinsker's constant $P(\beta, Q) = \bigl((2\beta+1) Q\bigr)^{1/(2\beta+1)} \bigl(\beta/(\pi(\beta+1))\bigr)^{2\beta/(2\beta+1)}$.

## Expansion

The node needs: the computation of the linear minimax risk as a saddle point of a convex-concave problem in $(c, \theta^2)$, giving the formula with the Lagrange parameter $\mu$; for $a_j=0$, estimation by $y_j$ and the matching lower bound $\varepsilon^2$ from increasingly diffuse Gaussian priors; for $a_j>0$, independent Gaussian priors with variances $\varepsilon^2(\mu/a_j - 1)_+$, whose unshrunk Bayes risk equals the contribution of those coordinates to $R_L$. For Sobolev weights, shrink these variances slightly to obtain concentration on the ellipsoid via $\sum a_j^2\theta_j^2$; the resulting bound matches the linear risk only asymptotically. For general weights one coordinate can carry nearly all of $Q$, and this step needs a separate argument. The last step is the asymptotic evaluation of the sums for $a_j = (\pi j)^\beta$ by Riemann-sum approximation.

## Depends on

- [Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/brown-low-nonparametric-regression-equivalence.md)

## Proof depends on

- [Brown–Low asymptotic equivalence of nonparametric regression and Gaussian white noise](../../statistical-estimation/likelihood-fisher-information-and-efficiency/asymptotic-efficiency-and-adaptive-estimation/local-asymptotic-efficiency-and-equivalence/brown-low-nonparametric-regression-equivalence.md)
- [Finite unequal-cost binary risk](../../bayesian-statistics/decision-theory/finite-binary-risk-eq-avg-risk.md)

## Sources

- A. B. Tsybakov, "Introduction to Nonparametric Estimation", *Springer*, 2009, Chapter 3, <https://doi.org/10.1007/b13794>.
