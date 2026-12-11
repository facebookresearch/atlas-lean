# Binary Cramér rate function and magnetization-shell bounds

The symmetric Rademacher rate function $I(m) = \frac{1+m}{2}\log(1+m) + \frac{1-m}{2}\log(1-m)$ is strictly convex on $[-1, 1]$ with $I'(m) = \operatorname{artanh}(m)$ and controls uniform binomial magnetization shells via $\frac{1}{N+1}e^{-N I(m_k)} \le 2^{-N}\binom{N}{k} \le e^{-N I(m_k)}$.

Define the binary Cramér rate function $I : [-1, 1] \to [0, \log 2]$ by

$$
I(m) = \frac{1 + m}{2} \log(1 + m) + \frac{1 - m}{2} \log(1 - m),
$$

with the continuous endpoint convention $0 \log 0 = 0$ (equivalently $I(m) = \mathrm{kl}(\frac{1+m}{2} \,\|\, \frac{1}{2})$, the binary Kullback–Leibler divergence of $\mathrm{Bernoulli}(\frac{1+m}{2})$ relative to $\mathrm{Bernoulli}(\frac{1}{2})$).

**Lemma.**

1. (Analytical properties of $I$.) $I$ is even ($I(-m) = I(m)$), continuous on $[-1, 1]$, smooth and strictly convex on $(-1, 1)$, satisfies $I(0) = 0$ and $I(\pm 1) = \log 2$, and for every $m \in (-1, 1)$ has derivatives

$$
I'(m) = \frac{1}{2} \log\frac{1 + m}{1 - m} = \operatorname{artanh}(m),
\qquad
I''(m) = \frac{1}{1 - m^2} \ge 1,
$$

with $\lim_{m \uparrow 1} I'(m) = +\infty$ and $\lim_{m \downarrow -1} I'(m) = -\infty$.

2. (Two-sided finite-$N$ magnetization-shell bounds.) For every integer $N \ge 1$ and every $k \in \{0, 1, \dots, N\}$, setting $m_k = (2k - N) / N \in [-1, 1]$ yields

$$
\frac{1}{N + 1}\, e^{-N I(m_k)} \le 2^{-N} \binom{N}{k} \le e^{-N I(m_k)}.
$$

The upper bound is the binomial binary-KL inequality at $p = 1/2$. For the lower bound, set $q = k / N$ (trivial at $k \in \{0, N\}$ since $I(\pm 1) = \log 2$); the $\mathrm{Binomial}(N, q)$ distribution attains its mode at $j = k$, so among its $N + 1$ probabilities summing to $1$ the $k$-th term satisfies $\binom{N}{k} q^k (1 - q)^{N - k} \ge (N + 1)^{-1}$, and multiplying by $2^{-N} q^{-k}(1 - q)^{-(N-k)} = e^{-N I(m_k)}$ gives the $(N + 1)^{-1}$ lower bound (sharpening the generic binary type-class bound $(N + 1)^{-2}$).

3. (Legendre–Fenchel conjugate.) For every $\theta \in \mathbb{R}$,

$$
\sup_{m \in [-1, 1]} \big(\theta m - I(m)\big) = \log\cosh\theta,
$$

with unique maximizer $m = \tanh\theta \in (-1, 1)$.

## Expansion

Statement prerequisites:

- [Binomial probabilities are bounded by the exponential of binary relative entropy](../../../InformationTheory/information-inequalities/binary-relative-entropy/binomial-mass-binary-kl-bound.md): upper bound $2^{-N}\binom{N}{k} \le \exp(-N\,\mathrm{kl}(k/N \|\, 1/2))$

Proof prerequisites:

- [Binomial probabilities are bounded by the exponential of binary relative entropy](../../../InformationTheory/information-inequalities/binary-relative-entropy/binomial-mass-binary-kl-bound.md): upper bound on $2^{-N}\binom{N}{k}$ and binary-KL change of measure for the mode lower bound

## Background

- [Lower bound on the size of a type class, polynomial form](../../../InformationTheory/entropy-and-mutual-information/method-of-types/exp-le-pow-mul-card-type-class.md): generic binary type-class lower bound $(N + 1)^{-2} e^{-N I(m_k)}$
- [Robbins bounds for the Stirling remainder](../../../NumberTheory/special-numbers/binomial-coefficients/products-of-factorials-and-binomial-coefficients/stirling-remainder-bounds.md): Robbins–Stirling factorial bounds giving the $O(N^{-1/2})$ sharp asymptotic prefactor

## Sources

- S. Friedli and Y. Velenik, *Statistical Mechanics of Lattice Systems*, Cambridge University Press, 2017, Chapter 2, §2.2, Eq. (2.11) and Exercise 2.1, [doi:10.1017/9781316882603](https://doi.org/10.1017/9781316882603).
- R. S. Ellis, *Entropy, Large Deviations, and Statistical Mechanics*, Springer, 1985, §II.3, [doi:10.1007/978-1-4613-8533-2](https://doi.org/10.1007/978-1-4613-8533-2).
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006, Chapter 11, Theorem 11.1.3, [doi:10.1002/047174882X](https://doi.org/10.1002/047174882X).
