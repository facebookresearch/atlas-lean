# Ibragimov–Has'minskii theorem for densities with jumps

For location families whose density jumps at finitely many points, the likelihood ratio process at scale $1/n$ converges to a process driven by Poisson processes, so estimation proceeds at rate $n$; on a bounded parameter set the posterior mean has an explicit nonnormal limit.

**Theorem (Ibragimov–Has'minskii).** Let $f$ be a probability density on $\mathbb{R}$ that is continuously differentiable outside finitely many points $x_1 < \dots < x_m$, $m \ge 1$, with $\int |f'(x)|\, dx < \infty$ over the complement and with one-sided limits $p_j = f(x_j-)$ and $q_j = f(x_j+)$ satisfying $p_j > 0$, $q_j > 0$ and $p_j \ne q_j$. Fix the representative of $f$ that is right-continuous at each $x_j$, let $X_1, \dots, X_n$ be i.i.d. with density $f(\cdot - \theta)$, $\theta \in \mathbb{R}$, and define $Z_n(u) = \prod_{i=1}^n f(X_i - \theta - u/n)/f(X_i - \theta)$. Then the finite-dimensional distributions of $Z_n$ converge to those of the process $Z$ given by

$$
\log Z(u) = \begin{cases} \sum_{j=1}^m \bigl[ N_j^{+}(u) \log(p_j/q_j) + u\,(q_j - p_j) \bigr], & u \ge 0, \\ \sum_{j=1}^m \bigl[ N_j^{-}(|u|) \log(q_j/p_j) + |u|\,(p_j - q_j) \bigr], & u < 0, \end{cases}
$$

where $N_1^{+}, \dots, N_m^{+}, N_1^{-}, \dots, N_m^{-}$ are independent homogeneous Poisson processes on $[0, \infty)$, $N_j^{+}$ with rate $q_j$ and $N_j^{-}$ with rate $p_j$; note $\mathbb{E}Z(u) = 1$. Moreover, suppose the parameter set is a bounded open interval $\Theta = (\alpha, \beta) \ni \theta$ and $\tilde\theta_n$ is the posterior mean under a prior with a continuous density on $[\alpha, \beta]$ that is positive at $\theta$ (the posterior mean then exists, being an average over a bounded set). Then

$$
n\,(\tilde\theta_n - \theta) \rightsquigarrow \frac{\int_{\mathbb{R}} u\, Z(u)\, du}{\int_{\mathbb{R}} Z(u)\, du},
$$

## Expansion

For $u > 0$ an observation $Y_i = X_i - \theta$ in $(x_j, x_j + u/n)$ lies to the right of the jump (density $q_j$) while $Y_i - u/n$ lies to the left (density $p_j$), so each such observation contributes a factor tending to $p_j/q_j$, and their number is asymptotically Poisson with mean $q_j u$; symmetrically for $u < 0$ the windows $(x_j - |u|/n, x_j)$ contribute factors tending to $q_j/p_j$ at rate $p_j$. The smooth part contributes $-(u/n)\sum_i (f'/f)(Y_i) \to -u\int f' = u\sum_j (q_j - p_j)$. These steps give finite-dimensional convergence. For the posterior mean, Ibragimov and Has'minskii's general theorem on Bayes estimators requires, uniformly over the bounded parameter set, the Hellinger bounds $c\min(|v|, 1) \le \int (f^{1/2}(x - v) - f^{1/2}(x))^2 dx \le C|v|$: the upper bound follows from the jump structure and $\int|f'| < \infty$, and the lower bound from identifiability of location (a shifted density never equals the original) together with continuity of the Hellinger distance in $v$ and its linear growth near $0$ (for $|v| \le v_0$, with $v_0 > 0$ small, the jumps contribute at least $\tfrac12\sum_j(\sqrt{p_j} - \sqrt{q_j})^2|v|$, a fixed positive fraction of the first-order coefficient, because the one-sided limits are approached continuously). These give the moment and tail bounds on $Z_n$ needed to pass the limit through $\int uZ_n(u)\,du / \int Z_n(u)\,du$ over the rescaled bounded parameter set. Local Poisson convergence alone would not control these tails, which is why the posterior statement is restricted to a bounded parameter set.

## Depends on

None.

## Proof depends on

- [Poisson limit of binomial point probabilities](../../central-limit-theorems/tendsto-binomial-real-singleton-poisson.md)

## Sources

- I. A. Ibragimov and R. Z. Has'minskii, "Statistical Estimation: Asymptotic Theory", *Springer*, 1981, Chapter V, <https://doi.org/10.1007/978-1-4899-0027-2>.
