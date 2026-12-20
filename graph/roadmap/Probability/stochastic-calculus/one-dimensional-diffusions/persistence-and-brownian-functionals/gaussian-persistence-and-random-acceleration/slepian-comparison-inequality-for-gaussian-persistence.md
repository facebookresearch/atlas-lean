# Slepian's comparison inequality and existence of the persistence exponent

Increasing the pairwise covariances of a centered Gaussian process can only increase the probability that its supremum stays below a threshold, yielding supermultiplicativity and existence of the persistence exponent whenever the correlation function is nonnegative.

Let $(X_t)_{t \in I}$ and $(Y_t)_{t \in I}$ be two centered, separable (or continuous-path) real Gaussian processes indexed by a set $I$ such that $\mathbb{E}[X_t^2] = \mathbb{E}[Y_t^2]$ for every $t \in I$ and

$$
\mathbb{E}[X_s X_t] \ge \mathbb{E}[Y_s Y_t] \qquad \text{for all } s, t \in I.
$$

**Slepian's lemma.** For every real threshold $u \in \mathbb{R}$,

$$
\mathbb{P}\!\left(\sup_{t \in I} X_t \le u\right) \ge \mathbb{P}\!\left(\sup_{t \in I} Y_t \le u\right).
$$

**Supermultiplicativity and existence of $\theta$.** If $(X_t)_{t \ge 0}$ is a continuous centered stationary Gaussian process with nonnegative correlation function $C(t) = \mathbb{E}[X_0 X_t] \ge 0$ for all $t \ge 0$ and $C(0) = 1$, then comparing $X$ on $[0, T_1 + T_2]$ to two independent copies of $X$ on $[0, T_1]$ and $(T_1, T_1 + T_2]$ gives $P_X(T_1 + T_2) \ge P_X(T_1) P_X(T_2)$ for all $T_1, T_2 > 0$. By Fekete's subadditivity lemma, the persistence exponent

$$
\theta = -\lim_{T \to \infty} \frac{1}{T} \ln P_X(T) = \inf_{T > 0} \left(-\frac{1}{T} \ln P_X(T)\right) \in [0, \infty]
$$

exists, and is finite whenever $P_X(T_0) > 0$ for some $T_0 > 0$.

## Depends on

- [Persistence probability and persistence exponent of Gaussian processes](stationary-gaussian-persistence-exponent.md)

## Proof depends on

- [Persistence probability and persistence exponent of Gaussian processes](stationary-gaussian-persistence-exponent.md)
- [Closure of Gaussian processes under $L^2$ limits](../../../../distributions/continuous/gaussian-and-log-normal-laws/closure-of-gaussian-laws-under-l-limits/of-tendsto-e-lp-norm-2.md)

## Sources

- D. Slepian, *The one-sided barrier problem for Gaussian noise*, Bell Syst. Tech. J. 41(2) (1962), 463–501, Theorem 1, [Wiley](https://doi.org/10.1002/j.1538-7305.1962.tb02419.x).
- W. V. Li and Q.-M. Shao, *Lower tail probabilities for Gaussian processes*, Ann. Probab. 32(1A) (2004), 216–242, Section 2, [Project Euclid](https://doi.org/10.1214/aop/1078415834).
- F. Aurzada and T. Simon, *Persistence probabilities and exponents*, in *Lévy Matters V*, Lecture Notes in Mathematics 2149, Springer (2015), 183–224, Section 2.2, [Springer](https://doi.org/10.1007/978-3-319-23138-9_3).
