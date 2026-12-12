# Centered allocation counts in the two-colour urn

In the [randomized play-the-winner urn](randomized-play-the-winner-urn-model.md), let $Z_k=U_A(k)/(U_A(k)+U_B(k))$ be the colour-A proportion after $k$ observations. Let $N_A(n)=\sum_{i=1}^n\mathbf 1_{\{T_i=A\}}$. The process

$$
M_n=N_A(n)-\sum_{k=0}^{n-1} Z_k
$$

is a martingale starting at zero for the observation filtration $\mathcal F_n$. Each increment is $\mathbf 1_{\{T_{n+1}=A\}}-Z_n$, hence is in $[-1,1]$. Almost surely $M_n/n\to0$ as $n\to\infty$ through $n\ge1$. Consequently, if $Z_n$ converges almost surely to a real constant $r$, then $N_A(n)/n$ converges almost surely to $r$ as well. This transfer uses the conditional draw probabilities, not independence of the draws.

## Depends on

- [Randomized play-the-winner urn model](randomized-play-the-winner-urn-model.md)
- [Martingales, submartingales and supermartingales](../../../martingales/martingales-submartingales-and-supermartingales/martingale.md)

## Proof depends on

- [Almost-sure convergence of a martingale series](../../../martingales/martingale-convergence-theorems/ae-exists-tendsto-sum-div-succ.md), with increments bounded by one, followed by Kronecker's lemma and ordinary Cesàro convergence of the proportions.

## Sources

- Z. D. Bai and F. Hu, [*Asymptotics in randomized urn models*](https://arxiv.org/abs/math/0503521v1), *Annals of Applied Probability* 15 (2005), 914–940, §2, the allocation-count decomposition and bounded-martingale-difference limit immediately before Theorem 2.3; take the first coordinate and the exponent $1$. The same decomposition with the Cesàro average of a convergent urn proportion gives the transfer.
