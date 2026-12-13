# Rudelson-Vershynin smallest singular value theorem

A square matrix with independent subgaussian entries has smallest singular value of order n^{-1/2}, with the optimal small-ball estimate C epsilon plus an exponentially small term.

**Theorem (Rudelson and Vershynin).** For every $K\ge1$ there are constants $C>0$ and $c\in(0,1)$ such that the following holds. Let $A$ be an $n\times n$ random matrix whose entries are independent identically distributed real random variables with mean $0$, variance $1$ and subgaussian norm at most $K$. Then for every $\varepsilon\ge0$,

$$
P\big(\sigma_{\min}(A)\le\varepsilon n^{-1/2}\big)\le C\varepsilon+c^n .
$$

In particular random $\pm1$ matrices are singular with probability at most $c^n$, and the condition number $\kappa(A)=\sigma_{\max}(A)/\sigma_{\min}(A)$, set to $+\infty$ when $A$ is singular, satisfies $\kappa(A)=O_{\mathbb P}(n)$: for every $\eta>0$ there are $M<\infty$ and $n_0$ with $P(\kappa(A)>Mn)\le\eta$ for all $n\ge n_0$.

## Expansion

Decompose the unit sphere into compressible vectors (close to sparse) and incompressible ones. For compressible vectors a net argument and the small-ball probability of $\|Ax\|$ give an exponentially small bound. For incompressible vectors one reduces to the distance between a column and the span of the others, $\operatorname{dist}(A_k,H_k)=|\langle A_k,v\rangle|$ for a unit normal $v$, and bounds the small-ball probability of $\langle A_k,v\rangle$ by Littlewood-Offord theory: the least common denominator of $v$ is exponentially large with overwhelming probability. Pages needed: compressible/incompressible decomposition, the invertibility-via-distance lemma and the small-ball Littlewood-Offord inequality.

## Depends on

- [Smallest singular value of a matrix](../../high-dimensional-probability/singularity-of-random-bernoulli-matrices/min.md)

## Proof depends on

- [Smallest singular value of a matrix](../../high-dimensional-probability/singularity-of-random-bernoulli-matrices/min.md)
- [Singularity probability of Bernoulli matrices](../../high-dimensional-probability/singularity-of-random-bernoulli-matrices/corollary-1.md)

## Sources

- M. Rudelson and R. Vershynin, The Littlewood-Offord problem and invertibility of random matrices, Advances in Mathematics 218(2) (2008), 600-633, Theorem 1.2, <https://doi.org/10.1016/j.aim.2008.01.010>
