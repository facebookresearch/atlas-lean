# Large zero of an integer linear recurrence

**Definition (Luca, Ouaknine and Worrell, §3, Eq. (2)).** Let $u=(u_n)_{n\ge 0}$ be specified by an integer $k\ge 1$, integer coefficients $a_1,\ldots,a_k$, and integer initial values $u_0,\ldots,u_{k-1}$, with $u_{n+k}=a_1u_{n+k-1}+\cdots+a_ku_n$ for every $n\ge 0$. The height of these data is

$$
H_u=\max\{k,|a_1|,\ldots,|a_k|,|u_0|,\ldots,|u_{k-1}|\}.
$$

An index $n\ge 0$ is a *large zero* of $u$ for these data if $u_n=0$ and

$$
n\ge \exp\!\bigl(\exp(10H_u\log H_u)\bigr),
$$

where $\log$ is the natural logarithm.

## Sources

- F. Luca, J. Ouaknine and J. Worrell, *Conjectural decidability of the Skolem problem*, arXiv:2607.15510v1, §1, Eq. (1), p. 2, and §3, height definition and Eq. (2), p. 6. <https://arxiv.org/abs/2607.15510v1>
