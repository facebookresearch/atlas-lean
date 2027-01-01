# Lévy's characterization of self-decomposable laws

Self-decomposable laws are exactly the infinitely divisible laws whose Lévy measure has a density k(x)/|x| with k monotone on each half-line, and they are the limit laws of normalized sums of independent negligible summands.

**Theorem (Lévy).** A probability measure $\mu$ on $\mathbb{R}$ is called self-decomposable if for every $c\in(0,1)$ there is a probability measure $\mu_c$ with $\mu=\mu\circ m_c^{-1}*\mu_c$, where $m_c(x)=cx$; equivalently a random variable $X\sim\mu$ satisfies $X\overset d=cX'+X_c$ with $X'\sim\mu$ independent of $X_c\sim\mu_c$. Then the following are equivalent:

1. $\mu$ is self-decomposable;
2. $\mu$ is infinitely divisible with Lévy-Khintchine triplet $(b,\sigma^2,\nu)$ such that

$$
\nu(dx)=\frac{k(x)}{|x|}\,dx
$$

for a function $k\ge0$ that is nondecreasing on $(-\infty,0)$ and nonincreasing on $(0,\infty)$;
3. $\mu$ is the limit in distribution of $(Y_1+\dots+Y_n)/a_n-b_n$ for some independent (not necessarily identically distributed) $Y_j$ and constants $a_n>0$, $b_n$, such that the array $(Y_j/a_n)_{j\le n}$ is uniformly asymptotically negligible (class $L$).

## Expansion

Each component $\mu_c$ is infinitely divisible because self-decomposable laws are limits of negligible arrays; so $\mu$ is infinitely divisible and the decomposition identity translates into $\nu-\nu\circ m_c^{-1}\ge0$ for all $c\in(0,1)$, which, writing $\nu$ in the variable $\log|x|$ on each half-line, says that $\nu$ has a density $k(x)/|x|$ with $|x|\mapsto k(x)$ nonincreasing on each half-line, i.e. the stated form. Class $L$ is identified via Khintchine's theorem and the ratio $a_{n+1}/a_n\to1$. Pages needed: the definition of class $L$, the Lévy-measure inequality under dilation, and the logarithmic-monotonicity lemma.

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)

## Proof depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Khintchine's theorem on limits of infinitesimal triangular arrays](../infinitely-divisible-limit-theorems/khintchine-limits-of-infinitesimal-arrays.md)

## Sources

- F. W. Steutel and K. van Harn, Infinite Divisibility of Probability Distributions on the Real Line, Marcel Dekker (2004), Chapter V (Self-Decomposability and Stability), <https://doi.org/10.1201/9780203014127>
