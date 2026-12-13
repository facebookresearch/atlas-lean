# DirectLiNGAM exogenous-variable characterization via linear residuals

In a finite-variance LiNGAM, a variable $X_j$ is exogenous (a source vertex of the causal DAG) if and only if $X_j$ is independent of the linear least-squares residual of every other variable $X_i$ regressed on $X_j$.

Let $X = B X + \varepsilon$ be a $d$-variable LiNGAM ($d \ge 2$) on a DAG $G = (V, E)$ with mutually independent, zero-mean, non-Gaussian disturbances $\varepsilon_1, \dots, \varepsilon_d$ satisfying $0 < \operatorname{Var}(\varepsilon_k) < \infty$ for every $k \in V$. Write $X = A \varepsilon$ with $A = (I_d - B)^{-1}$.

For any distinct $i, j \in V$, define the population linear regression residual of $X_i$ on $X_j$ by

$$
r_i^{(j)} = X_i - \frac{\operatorname{Cov}(X_i, X_j)}{\operatorname{Var}(X_j)}\, X_j,
$$

which is well defined because $\operatorname{Var}(X_j) \ge \operatorname{Var}(\varepsilon_j) > 0$. Then:

1. A variable $X_j$ is **exogenous** ($\mathrm{pa}_G(j) = \emptyset$, so $X_j = \varepsilon_j$) if and only if $r_i^{(j)}$ is independent of $X_j$ for every $i \in V \setminus \{j\}$.
2. If $X_j$ is exogenous, then the residual vector $r^{(j)} = (r_i^{(j)})_{i \ne j}$ obeys a $(d - 1)$-variable LiNGAM on the induced sub-DAG $G_{V \setminus \{j\}}$ with the same structural coefficients among $V \setminus \{j\}$ and disturbances $(\varepsilon_i)_{i \ne j}$ independent of $X_j$.

Iterating this identification and regression-residual step recovers a valid causal ordering of all $d$ variables in at most $d - 1$ steps without iterative ICA optimization.

## Depends on

- [Linear non-Gaussian acyclic model (LiNGAM)](linear-non-gaussian-acyclic-model.md)
- [Darmois–Skitovich theorem for independent linear forms](darmois-skitovich-theorem.md)

## Proof depends on

- [Linear non-Gaussian acyclic model (LiNGAM)](linear-non-gaussian-acyclic-model.md)
- [Darmois–Skitovich theorem for independent linear forms](darmois-skitovich-theorem.md)

## Sources

- S. Shimizu, T. Inazumi, Y. Sogawa, A. Hyvärinen, Y. Kawahara, T. Washio, P. O. Hoyer, and K. Bollen, *DirectLiNGAM: A direct method for learning a linear non-Gaussian structural equation model*, Journal of Machine Learning Research 12 (2011), 1225–1248, [JMLR](https://jmlr.org/papers/v12/shimizu11a.html), Section 3 (Lemma 1, Lemma 2, Corollary 1, and Section 3.2).
