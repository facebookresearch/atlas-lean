# Gaussian Markov transition of the unit Brownian bridge

Let $Y_t=W_t-tW_1$ for standard
real Brownian motion $W$ with measurable coordinates. For $0\le s\le t<1$, the law of $Y_t$
conditional on the entire bridge history through $s$ is Gaussian with mean
$Y_s(1-t)/(1-s)$ and variance $(t-s)(1-t)/(1-s)$. Equivalently, for every Borel $f$ with
$E|f(Y_t)|\lt \infty$, the conditional expectation of $f(Y_t)$ is its integral against this law.

## Sources

- Durrett, *Probability: Theory and Examples*, 5th ed., [§8.4, (8.4.4), p. 412](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=420) and [Exercise 8.4.3, p. 416](https://services.math.duke.edu/~rtd/PTE/PTE5_011119.pdf#page=424), for the finite-dimensional densities and the finite-history Markov exercise; the variance here follows the covariance computation preceding (8.4.7). The full-history identity for integrable Borel payoffs includes the degenerate case $s=t$.
