# Contractive semigroups of the Yosida approximations

Let $A$ be a closed, densely defined linear operator on a real Banach space $X$. Assume $R_\lambda=(\lambda I-A)^{-1}$ exists as a bounded operator on $X$ for every $\lambda>0$, with $\|R_\lambda\|\le 1/\lambda$. For the bounded [Yosida approximations](strong-convergence-of-yosida-approximations.md) $A_\lambda=\lambda^2R_\lambda-\lambda I$, set $S_\lambda(t)=\exp(tA_\lambda)$, where the exponential is defined by the norm-convergent power series.

Each $(S_\lambda(t))_{t\ge 0}$ is a semigroup of contractions, continuous in operator norm. For all $t\ge 0$, $x\in X$ and $\lambda,\mu>0$,

$$\|S_\lambda(t)x-S_\mu(t)x\|\le t\|(A_\lambda-A_\mu)x\|.$$

For every $x\in X$, $S_\lambda(t)x$ converges in norm as $\lambda\to\infty$, uniformly for $t$ in each bounded interval of $[0,\infty)$. The limit $S(t)x$ defines a strongly continuous contraction semigroup on $X$.

## Proof

Use $A_\lambda=\lambda(J_\lambda-I)$ with $J_\lambda=\lambda R_\lambda$ and $\|J_\lambda\|\le 1$. The exponential series gives

$$\|S_\lambda(t)\|\le e^{-\lambda t}e^{\lambda t\|J_\lambda\|}\le 1.$$

For fixed $t$, differentiate $S_\lambda(t-s)S_\mu(s)x$ in $s$ and integrate from $0$ to $t$. The approximants commute, so the derivative is $S_\lambda(t-s)S_\mu(s)(A_\mu-A_\lambda)x$, whose norm is at most $\|(A_\mu-A_\lambda)x\|$. This gives the estimate.

For $x\in D(A)$, the estimate and $A_\lambda x\to Ax$ give a uniform Cauchy family on every bounded time interval. For arbitrary $x\in X$, using $y\in D(A)$ in the estimate costs at most $2\|x-y\|$ for the two semigroup values. Density and completeness then give the stated locally uniform strong limit. This limit is linear and contractive, and each orbit is continuous by uniform convergence on bounded intervals. Also $S(0)=I$. To pass the semigroup law to the limit, for $s,t\ge0$ use

$$\|S_\lambda(s)S_\lambda(t)x-S(s)S(t)x\|
\le \|S_\lambda(t)x-S(t)x\|+\|(S_\lambda(s)-S(s))S(t)x\|.$$

Both terms tend to zero, proving $S(s+t)=S(s)S(t)$.

## Depends on

- [Strong convergence of the scaled resolvent and Yosida approximations](strong-convergence-of-yosida-approximations.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)

## Sources

- A. Pazy, *Semigroups of Linear Operators and Applications to Partial Differential Equations*, Applied Mathematical Sciences 44, Springer (1983), Chapter 1, Lemma 3.4 and the sufficiency proof of Theorem 3.1, equations (3.11)–(3.14), [DOI:10.1007/978-1-4612-5561-1](https://doi.org/10.1007/978-1-4612-5561-1).
