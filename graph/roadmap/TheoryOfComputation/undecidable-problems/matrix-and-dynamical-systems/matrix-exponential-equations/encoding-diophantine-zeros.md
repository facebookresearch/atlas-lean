# Encoding a Diophantine zero by exponential times

Given an integer polynomial $P$ in $k$ variables, one can construct a matrix-exponential instance with periodic, linear and multiplication constraints that has a solution in nonnegative real times exactly when $P$ has a zero in $\mathbb N^k$, where $0\in\mathbb N$. The matrix equation itself imposes no restriction in this instance.

For $P$ of total degree $d$, the proof uses its homogenization $Q$, characterized for $\lambda\ne0$ by

$$
Q(t_1,\ldots,t_k,\lambda)=\lambda^d P(t_1/\lambda,\ldots,t_k/\lambda).
$$

The constraints encode $t_0=Q(t_1,\ldots,t_k,\lambda)$ and $t_0=0$. They require $t_1,\ldots,t_k,\lambda\in\pi\mathbb Z$ and $1\le\lambda\le4$; the interval is imposed by $\lambda=1+u^2$ and $\lambda=4-v^2$ for auxiliary nonnegative times $u,v$. Its only multiple of $\pi$ is $\pi$. Thus the times $t_i$ are $\pi n_i$ with $n_i\in\mathbb N$, and homogeneity gives

$$
Q(\pi n_1,\ldots,\pi n_k,\pi)=\pi^d P(n_1,\ldots,n_k).
$$

The encoded zero condition therefore holds exactly for the nonnegative integer zeros of $P$.

## Depends on

- [The matrix-exponential problem with constraints](constrained-matrix-exponential-problem.md)

## Proof depends on

- [Expressing polynomial constraints on nonnegative times](expressing-polynomial-constraints.md)

## Sources

- Joël Ouaknine, Amaury Pouly, João Sousa-Pinto and James Worrell, [*Solvability of Matrix-Exponential Equations*](https://doi.org/10.1145/2933575.2934538), LICS 2016, pp. 798–806; [arXiv:1601.05002v2](https://arxiv.org/abs/1601.05002v2), §2.6, Definition 7, and §5.2, proof of Theorem 15.
