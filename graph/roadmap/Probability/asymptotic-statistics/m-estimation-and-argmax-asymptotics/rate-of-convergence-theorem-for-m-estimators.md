# Rate-of-convergence theorem for M-estimators

The rate at which an M-estimator converges is dictated by the balance between the curvature of the population criterion at its maximum and the modulus of continuity of the centred empirical criterion over shrinking neighbourhoods.

**Theorem (rate of convergence of M-estimators).** Let $(\Theta, d)$ be a semimetric space, $\theta_0 \in \Theta$, let $\mathbb{M}_n$ be random criterion functions and $M : \Theta \to \mathbb{R}$ deterministic. Suppose that for some $\delta_0 > 0$ and $C > 0$, every $\theta$ with $d(\theta, \theta_0) < \delta_0$ satisfies $M(\theta) - M(\theta_0) \le -C\, d(\theta, \theta_0)^2$, and that for all $n$ and $\delta < \delta_0$,

$$
\mathbb{E}^* \sup_{d(\theta, \theta_0) < \delta} \sqrt{n}\, \bigl| (\mathbb{M}_n - M)(\theta) - (\mathbb{M}_n - M)(\theta_0) \bigr| \le \phi_n(\delta),
$$

where $\delta \mapsto \phi_n(\delta)/\delta^\alpha$ is decreasing for some $\alpha < 2$ not depending on $n$. Let $r_n > 0$ satisfy $r_n^2 \phi_n(1/r_n) \le \sqrt{n}$ for every $n$. If $\hat\theta_n$ satisfies $\mathbb{M}_n(\hat\theta_n) \ge \mathbb{M}_n(\theta_0) - O_P(r_n^{-2})$ and converges in outer probability to $\theta_0$, then $r_n\, d(\hat\theta_n, \theta_0) = O_P^*(1)$.

## Expansion

Formalizing needs outer expectation and outer probability, the notion of near-maximizer up to $O_P(r_n^{-2})$, and a peeling device that partitions $\{\theta : 2^{j-1} < r_n d(\theta,\theta_0) \le 2^j\}$ into shells. First bound the optimization error by $A/r_n^2$ off an exceptional event of arbitrarily small probability. On this good event, for sufficiently large shells, the curvature condition bounds the criterion gap from below by $C 2^{2j-2}/r_n^2$ and Markov's inequality with the modulus bound gives probability at most a constant times $2^{j(\alpha-2)}$; summing the geometric series over $j \ge M$ yields the tightness. Consistency enters only to restrict to $d(\hat\theta_n,\theta_0) < \delta_0$.

## Depends on

- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)

## Proof depends on

- [Argmax continuous mapping theorem](argmax-continuous-mapping-theorem.md)

## Sources

- A. W. van der Vaart and J. A. Wellner, "Weak Convergence and Empirical Processes", *Springer*, 1996, Theorem 3.2.5, <https://doi.org/10.1007/978-1-4757-2545-2>.
- A. W. van der Vaart, "Asymptotic Statistics", *Cambridge University Press*, 1998, Theorem 5.52, <https://doi.org/10.1017/cbo9780511802256>.
