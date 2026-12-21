# Multivariate normal distribution

Let $\iota$ be a finite index set with $n$ elements, and give $\mathbb R^\iota$ its Euclidean inner product. The
*standard Gaussian distribution* on $\mathbb R^\iota$ is the image of the product measure $\mathcal N(0, 1)^{\otimes n}$
on $\mathbb R^n$ under the map $x \mapsto \sum_{k=1}^n x_k e_k$, where $\mathcal N(0, 1)$ is the normal distribution
on $\mathbb R$ with mean $0$ and variance $1$ and $e_1, \dots, e_n$ is a fixed orthonormal basis of $\mathbb R^\iota$.

For $\mu \in \mathbb R^\iota$ and a real $\iota \times \iota$ matrix $S$, the *multivariate normal distribution*
$\mathcal N(\mu, S)$ on $\mathbb R^\iota$ with mean $\mu$ and covariance matrix $S$ is the image of the standard
Gaussian distribution under the map $x \mapsto \mu + S^{1/2} x$. Here $S^{1/2}$ is the positive semidefinite square
root of $S$ when $S$ is positive semidefinite, and $S^{1/2} = 0$ otherwise.
