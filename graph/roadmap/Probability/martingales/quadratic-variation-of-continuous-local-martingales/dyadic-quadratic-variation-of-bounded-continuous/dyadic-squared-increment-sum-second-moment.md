# Uniform second-moment bound for dyadic squared increments

Let $M$ be a real martingale with continuous paths for a filtration satisfying the usual conditions. Suppose $M_0=0$ almost surely and, outside a single null set, $|M_t|\le K$ for every $t\ge0$, where $K>0$. For an integer $n\ge0$ and $T\ge0$, define

$$
Q_T^n=\sum_{j\ge0}\bigl(M_{T\wedge(j+1)2^{-n}}-M_{T\wedge j2^{-n}}\bigr)^2.
$$

The sum has only finitely many nonzero terms. If $T$ is not already a grid point, the last interval ends at $T$. Then

$$\mathbb E[(Q_T^n)^2]\le48K^4.$$

## Expansion

Proof prerequisites:

- [Orthogonality of martingale increments](../../square-integrable-martingales/integral-sub-mul-eq-zero.md)

## Proof outline

Write $\Delta_j=M_{s_{j+1}}-M_{s_j}$ for the increments on the deterministic partition obtained by truncating the dyadic grid at $T$. Orthogonality gives $\mathbb E\sum_j\Delta_j^2=\mathbb E[(M_T-M_0)^2]\le4K^2$. The same calculation conditional on $\mathcal F_{s_{j+1}}$ gives

$$
\mathbb E\!\left[\sum_{k>j}\Delta_k^2\mid\mathcal F_{s_{j+1}}\right]
=\mathbb E\!\left[(M_T-M_{s_{j+1}})^2\mid\mathcal F_{s_{j+1}}\right]\le4K^2.
$$

In the square of $\sum_j\Delta_j^2$, the diagonal terms satisfy $\Delta_j^4\le4K^2\Delta_j^2$. For the off-diagonal terms, take the conditional expectation above after factoring out $\Delta_j^2$. The total is bounded by $12K^2\mathbb E\sum_j\Delta_j^2\le48K^4$.

The times in this sum are deterministic, including the final time `T` when it falls between
mesh points. If `S` is the sum of each left endpoint value times the following increment, then
`Q = M_final² − 2S` almost surely. Orthogonality gives `E[S²] ≤ K⁴`, so `E[Q²] ≤ 10 K⁴`,
which implies the stated estimate without extending the last increment beyond `T`.

## Sources

- Dexter Chua, *Part III — Stochastic Calculus and Applications*, [§2.4, Quadratic variation](https://dec41.user.srcf.net/h/III_L/stochastic_calculus_and_applications/2_4), proof of the bounded-martingale case, second-moment estimate. Chua takes the final observation at the ceiling mesh point in the displayed $48K^4$ estimate. The argument above instead samples at $T$ itself when the last interval is partial.
