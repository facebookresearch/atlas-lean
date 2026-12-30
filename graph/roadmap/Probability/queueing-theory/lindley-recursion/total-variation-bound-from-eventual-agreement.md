# Total variation bound from eventual agreement

Let $(U_n)_{n\ge 0}$ and $(W_n)_{n\ge 0}$ be real-valued processes on a common probability space with probability measure $\mathbb P$. Suppose they eventually agree almost surely with cutoff $\tau$. Write $\operatorname{Law}(U)$ for the distribution of a random variable $U$, and for probability laws $\mu,\nu$ on the real Borel sets $\mathcal B(\mathbb R)$ use $d_{\mathrm{TV}}(\mu,\nu)=\sup_{A\in\mathcal B(\mathbb R)}|\mu(A)-\nu(A)|$. Then for each integer $n\ge 0$,

$$
d_{\mathrm{TV}}(\operatorname{Law}(U_n),\operatorname{Law}(W_n))\le\mathbb P(\tau\ge n),\qquad \lim_{n\to\infty}\mathbb P(\tau\ge n)=0.
$$

## Proof

For each Borel set $A$, the indicators of $U_n\in A$ and $W_n\in A$ differ only on $\{U_n\ne W_n\}$. Taking expectations bounds the absolute difference of the two probabilities by $\mathbb P(U_n\ne W_n)$. Up to a null event, $\{U_n\ne W_n\}\subseteq\{\tau\ge n\}$, giving the bound uniformly over $A$. The events $\{\tau\ge n\}$ decrease to $\{\tau=\infty\}$, which has probability zero.

## Depends on

- [Eventual agreement of two processes](eventual-agreement-of-two-processes.md): the agreement after $\tau$ and its almost-sure finiteness. No stationarity assumption is needed for the bound.

## Sources

- László Györfi and Gusztáv Morvai, “Queueing for ergodic arrivals and services,” in *Limit Theorems in Probability and Statistics*, Vol. II, 2002, pp. 127–141, [open copy](https://arxiv.org/pdf/0709.2330), §2.1, Definition 1 and Theorem 1, proof Step 3 (numbered pp. 1 and 3–4). The inequality is an elementary consequence of the eventual equality established there.
