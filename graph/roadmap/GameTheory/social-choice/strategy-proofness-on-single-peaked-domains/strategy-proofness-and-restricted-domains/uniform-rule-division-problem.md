# Uniform rule for the division problem

The uniform rule divides a fixed amount of a good among agents with single-peaked preferences by capping everyone at a common level when the good is scarce, and by raising everyone to a common floor when it is abundant.

**Setting.** Let $N=\{1,\dots,n\}$ with $n\ge 1$ and let $M>0$ be the amount to divide. An *allocation* is $x\in\mathbb R_+^N$ with $\sum_{i\in N}x_i=M$. Each agent $i$ has a *single-peaked* preference $R_i$ on $[0,M]$: there is a peak $p_i\in[0,M]$ such that $y\,P_i\,x$ whenever $x<y\le p_i$ or $p_i\le y<x$.

**Definition (uniform rule).** The uniform rule $U$ assigns

$$
U_i(R)=\begin{cases}\min\{p_i,\lambda\} & \text{if } \sum_{j}p_j\ge M,\\ \max\{p_i,\lambda\} & \text{if } \sum_{j}p_j\le M,\end{cases}
$$

where $\lambda\in[0,M]$ solves $\sum_{j}\min\{p_j,\lambda\}=M$ in the first case and $\sum_{j}\max\{p_j,\lambda\}=M$ in the second. The left sides are continuous and nondecreasing in $\lambda$, so a solution exists, and the allocation it defines is unique even when $\lambda$ is not. When $\sum_j p_j=M$ both cases give $U_i(R)=p_i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Sprumont (1991), The division problem with single-peaked preferences: a characterization of the uniform allocation rule, Econometrica 59, 509-519](https://doi.org/10.2307/2938268)
