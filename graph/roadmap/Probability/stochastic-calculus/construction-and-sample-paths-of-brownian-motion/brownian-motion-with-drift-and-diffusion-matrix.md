# Brownian motion with drift and diffusion matrix

Let $d \ge 1$, let $\mu \in \mathbb R^d$ and let $\Sigma$ be a real $d \times d$ matrix. A stochastic process
$\{B(t) : t \ge 0\}$ with values in $\mathbb R^d$ is a *Brownian motion with drift $\mu$ and diffusion matrix
$\Sigma$* if it has the following properties:

1. independent increments: for all times $0 \le t_1 \le t_2 \le \dots \le t_n$ the random variables
   $B(t_n) - B(t_{n-1}), B(t_{n-1}) - B(t_{n-2}), \dots, B(t_2) - B(t_1)$ are
   [independent](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md);
2. stationary increments: the law of the increment $B(t + h) - B(t)$ does not depend on $t$;
3. almost surely, the path $t \mapsto B(t)$ is continuous;
4. for every $t \ge 0$ and $h \ge 0$ the increment $B(t + h) - B(t)$ is [multivariate normal](../../distributions/continuous/multivariate-normal-distribution/multivariate-gaussian.md) with mean
   $h \mu$ and covariance matrix $h \Sigma \Sigma^{\mathsf T}$.

The law of $B(0)$ is the *initial distribution* of the process, $\mu$ its *drift vector* and $\Sigma$ its *diffusion
matrix*. With drift $\mu = 0$ and diffusion matrix $\Sigma = I_d$, the $d \times d$ identity matrix, the process is a
*Brownian motion*, and a *standard Brownian motion* when moreover $B(0) = 0$.

## Depends on

- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Multivariate normal distribution](../../distributions/continuous/multivariate-normal-distribution/multivariate-gaussian.md)

## Sources

- P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and Probabilistic Mathematics 30, Cambridge University Press (2010), Motivation, pp. 1–2: properties (1)–(4) of a process with values in $\mathbb R^d$ and the names given after them (copy read: the authors' revised manuscript of January 2010, linked from the book's web page; its chapter page ranges agree with the published edition's).
