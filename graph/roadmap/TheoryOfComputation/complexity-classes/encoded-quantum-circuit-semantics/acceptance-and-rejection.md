# Total weight of acceptance and rejection

Let $N\ge 0$ be an integer and $\psi\in\mathbb C^{2^N}$. The
[acceptance weight](../time-and-space-complexity-classes/accept-prob.md) $A$ is the
sum of $|\psi(s)|^2$ over odd indices $0\le s<2^N$, and the rejection weight $R$
is the corresponding sum over even indices. They satisfy

$$
A+R=\sum_{s=0}^{2^N-1}|\psi(s)|^2.
$$

For a unit vector the acceptance and rejection probabilities sum to $1$.
When $N=0$ the only index is $0$, and the acceptance weight is zero.
