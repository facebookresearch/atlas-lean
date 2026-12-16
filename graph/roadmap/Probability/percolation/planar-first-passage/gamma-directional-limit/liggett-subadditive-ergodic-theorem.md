# Liggett's subadditive ergodic theorem

Let $(X_{m,n})_{0\le m<n}$ be real random variables on a probability space such that

1. $X_{0,n}\le X_{0,m}+X_{m,n}$ for all $0<m<n$;
2. for every $m\ge0$ the sequences $(X_{m,m+k})_{k\ge1}$ and $(X_{m+1,m+k+1})_{k\ge1}$ have the same joint distribution;
3. for each $k\ge1$ the sequence $(X_{nk,(n+1)k})_{n\ge0}$ is stationary, that is, it has the same joint distribution as $(X_{(n+1)k,(n+2)k})_{n\ge0}$;
4. $\mathbb E X_{0,1}<\infty$, and $\mathbb E X_{0,n}>-cn$ for all $n\ge1$ and some finite constant $c$.

Then $X_{0,n}/n$ converges almost surely and in $L^1$ as $n\to\infty$. If moreover each stationary sequence in 3 is ergodic, that is, every event invariant under its shift has probability $0$ or $1$, the limit is almost surely the constant

$$
\lim_{n\to\infty}\frac{\mathbb E X_{0,n}}{n}=\inf_{n\ge1}\frac{\mathbb E X_{0,n}}{n}.
$$

Auffinger, Damron and Hanson state this without proof, citing Liggett (1985), where it is proved.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017); [authors’ copy dated 8 November 2015](https://sites.math.northwestern.edu/~auffing/FPPSurvey.pdf), §2.1, Theorem 2.2, p. 8; T. Liggett, *An improved subadditive ergodic theorem*, Ann. Probab. 13 (1985), 1279–1285.
