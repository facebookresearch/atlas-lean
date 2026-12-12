# Luby–Mitzenmacher–Shokrollahi–Spielman capacity-achieving erasure codes

Irregular LDPC codes with suitable degree distributions, decoded by peeling, achieve the capacity of the binary erasure channel with linear-time encoding and decoding, and a simple inequality on the degree distributions characterizes success.

**Theorem (Luby–Mitzenmacher–Shokrollahi–Spielman, 2001).** For edge-perspective degree distributions $\lambda(x) = \sum_i \lambda_i x^{i-1}$ and $\rho(x) = \sum_i \rho_i x^{i-1}$, a random LDPC code from the corresponding ensemble, used over the binary erasure channel with erasure probability $\delta$ and decoded by the peeling (iterative erasure) decoder, recovers all but an arbitrarily small fraction of erasures with high probability as the length tends to infinity if

$$
\delta\, \lambda\bigl(1 - \rho(1 - x)\bigr) < x \quad \text{for all } x \in (0, \delta],
$$

and fails to do so if this inequality is violated on an interval. There are explicit sequences of degree distributions (heavy-tail/Poisson pairs) of design rate $R$ satisfying the condition for every $\delta < 1 - R$, so these codes achieve capacity; combined with a cascade of graphs, they yield codes of rate $R$ correcting a $(1 - R)(1 - \epsilon)$ fraction of erasures with encoding and decoding time $O(n \ln(1/\epsilon))$.

## Expansion

Model the peeling decoder as a random process on the residual graph; Wormald's differential-equation method shows the fraction of degree-one check nodes follows the solution of an ODE, which stays positive exactly under the stated inequality. Expander arguments handle the last small fraction of erasures (or a small outer code finishes). The heavy-tail/Poisson pair is designed so that the inequality holds up to capacity with average degrees growing like $\ln(1/\epsilon)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Degree distributions of irregular bipartite graphs and LDPC design rate.
- Peeling decoding on the erasure channel and the differential-equation method for random processes.
- Expansion of random bipartite graphs to finish decoding.

## Depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)

## Proof depends on

- [Gallager's $(n, j, k)$ matrix with $n = mk$](gallager-matrix.md)
- [Capacity of BSC, BEC and symmetric channels](../../channel-coding/capacity-of-bsc-bec-and-symmetric-channels.md)
- [Rate of a regular low-density parity-check code](one-sub-div-le-rate.md)
- [Expander code distance](../expander-code-distance.md)

## Sources

- M. G. Luby, M. Mitzenmacher, M. A. Shokrollahi and D. A. Spielman, "Efficient erasure correcting codes", *IEEE Transactions on Information Theory* 47(2) (2001), 569–584, [doi:10.1109/18.910575](https://doi.org/10.1109/18.910575) (main theorems).
