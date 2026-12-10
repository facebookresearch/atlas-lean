# Additivity and quartic homogeneity of the fourth-order cumulant

The fourth-order cumulant of a linear combination of mutually independent random variables with finite fourth moments splits into the quartic weighted sum of the individual fourth-order cumulants, giving an explicit polynomial contrast on whitened ICA mixtures.

**Lemma.** Let $S_1, \dots, S_d$ be mutually independent real-valued random variables with finite fourth moments $\mathbb{E}[S_j^4] < \infty$, and let $u = (u_1, \dots, u_d)^{\mathsf{T}} \in \mathbb{R}^d$. Then:

$$
\kappa_4\!\left(\sum_{j=1}^d u_j S_j\right) = \sum_{j=1}^d u_j^4\,\kappa_4(S_j).
$$

In particular, if $Z = Q S$ is a whitened linear ICA mixture with $Q \in O(d)$ and $\mathbb{E}[S] = 0$, $\operatorname{Cov}(S) = I_d$, then for every unit vector $w \in \mathbb{R}^d$ ($\|w\|_2 = 1$), writing $u = Q^{\mathsf{T}} w \in S^{d-1}$ gives $\mathbb{E}[(w^{\mathsf{T}} Z)^2] = \|u\|_2^2 = 1$ and

$$
\kappa_4(w^{\mathsf{T}} Z) = \mathbb{E}\bigl[(w^{\mathsf{T}} Z)^4\bigr] - 3 = \sum_{j=1}^d u_j^4\,\kappa_4(S_j).
$$

**Proof sketch.** By translation invariance of central moments, replace each $S_j$ by $\tilde{S}_j = S_j - \mathbb{E}[S_j]$ with variance $\sigma_j^2$. Expanding $\mathbb{E}[(\sum_j u_j \tilde{S}_j)^4]$ and discarding every odd-power term by independence and $\mathbb{E}[\tilde{S}_j] = 0$ leaves $\sum_j u_j^4 \mathbb{E}[\tilde{S}_j^4] + 3 \sum_{j \ne k} u_j^2 u_k^2 \sigma_j^2 \sigma_k^2$. Subtracting $3(\sum_j u_j^2 \sigma_j^2)^2 = 3\sum_j u_j^4 \sigma_j^4 + 3\sum_{j \ne k} u_j^2 u_k^2 \sigma_j^2 \sigma_k^2$ cancels all cross terms and yields $\sum_{j=1}^d u_j^4 \kappa_4(S_j)$.

## Depends on

- [Fourth-order cumulant and excess kurtosis](fourth-order-cumulant-and-excess-kurtosis.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)

## Proof depends on

- [Fourth-order cumulant and excess kurtosis](fourth-order-cumulant-and-excess-kurtosis.md)
- [Whitening and orthogonal reduction of linear ICA](whitening-and-orthogonal-reduction.md)

## Sources

- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Section 3.1, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
- A. Hyvärinen, J. Karhunen and E. Oja, *Independent Component Analysis*, Wiley, 2001, Section 8.2.1, Equations (8.9)–(8.10), [doi:10.1002/0471221317](https://doi.org/10.1002/0471221317).
