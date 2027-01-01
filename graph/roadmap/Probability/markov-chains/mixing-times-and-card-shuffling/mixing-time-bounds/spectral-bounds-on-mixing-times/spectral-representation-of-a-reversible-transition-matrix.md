# Spectral representation of a reversible transition matrix

Let $X$ be a finite nonempty set and $P$ a [stochastic matrix](../../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md) on $X$: its entries are nonnegative
and each row sums to $1$. Let $\pi$ be a probability vector on $X$ with $\pi(x) > 0$ for every
$x \in X$, in [detailed balance](../../../finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)
with $P$: $\pi(x) P(x, y) = \pi(y) P(y, x)$ for all $x, y \in X$. For $f, g : X \to \mathbb{R}$
put $\langle f, g \rangle_\pi = \sum_{x \in X} f(x) g(x) \pi(x)$ and
$(Pf)(x) = \sum_{y \in X} P(x, y) f(y)$, and let $D = \operatorname{diag}(\pi)$. Then:

1. The matrix $A = D^{1/2} P D^{-1/2}$, with entries
   $A(x, y) = \pi(x)^{1/2} \pi(y)^{-1/2} P(x, y)$, is symmetric.
2. There are real numbers $\lambda_1, \ldots, \lambda_{|X|}$ and functions
   $f_1, \ldots, f_{|X|} : X \to \mathbb{R}$, orthonormal for $\langle \cdot, \cdot \rangle_\pi$
   (so they form a basis of $\mathbb{R}^X$), with $P f_j = \lambda_j f_j$ for every $j$.
3. These functions satisfy, for every integer $t \ge 0$ and all $x, y \in X$,

    $$\frac{P^t(x, y)}{\pi(y)} = \sum_{j=1}^{|X|} f_j(x) f_j(y) \lambda_j^t ,$$

    where $P^0 = I$ and $\lambda^0 = 1$; at $t = 0$ the left side is $1/\pi(x)$ if $x = y$
    and $0$ otherwise.
4. The family can be chosen with $f_1 = \mathbf{1}$, the constant function $1$, and
   $\lambda_1 = 1$.

When $|X| = 1$, $P = (1)$, $\pi = (1)$, and the families in item 2 are $f_1 = \mathbf{1}$ and
$f_1 = -\mathbf{1}$, both with $\lambda_1 = 1$.

## Depends on

- [Stochastic matrix](../../../stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Detailed balance](../../../finite-continuous-time-markov-chains/stationarity-and-detailed-balance-for-finite-con/is-detailed-balance.md)

## Proof depends on

- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical Society, 2017, Section 12.1, Lemma 12.2 (i)–(iii), p. 161 (items 2 to 4), and its proof, p. 162 (item 1).
