# Upper bound on the acceptance probability

Let $N\ge 0$ be an integer and let $\psi\in\mathbb C^{2^N}$ satisfy
$\sum_{s=0}^{2^N-1}|\psi(s)|^2=1$. Its
[acceptance probability](../time-and-space-complexity-classes/accept-prob.md) satisfies

$$
\sum_{\substack{0\le s<2^N\\ s\text{ odd}}}|\psi(s)|^2\le 1.
$$

The sum is empty when $N=0$.
