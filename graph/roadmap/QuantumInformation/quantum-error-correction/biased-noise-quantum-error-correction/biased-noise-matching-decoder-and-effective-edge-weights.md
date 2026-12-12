# Bias-aware minimum-weight perfect matching decoder for the $XZZX$ code

The bias-aware minimum-weight perfect matching (MWPM) decoder for the $XZZX$ surface code assigns anisotropic log-likelihood edge weights $w_Z = \ln((1 - p) / p_Z)$ along $Z$-error chains and $w_X = \ln((1 - p) / p_X)$ along orthogonal $X$-error chains, reducing smoothly to exact decoupled 1D matching as $\eta \to \infty$.

Consider the $XZZX$ surface code (on the periodic torus $\Lambda_{L_x, L_z}$, unrotated $d_x \times d_z$ patch, or rotated $d \times d$ patch) under i.i.d. biased Pauli noise with total rate $p \in (0, 1/2)$, Pauli-$Z$ errors at rate $p_Z = p\eta / (\eta + 1)$ and Pauli-$X$ and Pauli-$Y$ errors each at rate $p_X = p_Y = p / (2(\eta + 1))$.

**(1) Anisotropic matching graph and edge weights.** Construct the weighted syndrome graph $G = (V, E, w)$ whose vertices $V$ are the stabilizer checks (plus boundary nodes on open patches), and whose edges $E = E_Z \cup E_X$ consist of:

- *$Z$-chain edges* $e_Z(q)$ joining the two stabilizers that carry $X$ on qubit $q$ (along diagonals $r - c = \text{const}$ on the rotated lattice, or horizontal rows on the unrotated patch), assigned log-likelihood weight

$$
w_Z = \ln\!\left(\frac{1 - p}{p_Z}\right) > 0;
$$

- *$X$-chain edges* $e_X(q)$ joining the two stabilizers that carry $Z$ on qubit $q$ (along anti-diagonals $r + c = \text{const}$ on the rotated lattice, or vertical columns on the unrotated patch), assigned weight

$$
w_X = \ln\!\left(\frac{1 - p}{p_X}\right) > 0.
$$

(A $Y_q = i X_q Z_q$ error excites all four incident checks and is decomposed into the crossing pair $(e_Z(q), e_X(q))$.)

**(2) Minimum-weight matching rule and infinite-bias limit.** Given a syndrome defect set $D \subseteq V$, the decoder computes a minimum-weight perfect matching of $D$ in the shortest-path metric induced by $(w_Z, w_X)$ and applies the corresponding Pauli correction. Because $w_X / w_Z = \ln((1 - p)/p_X) / \ln((1 - p)/p_Z) \to \infty$ as $\eta = p_Z / (p_X + p_Y) \to \infty$, matching paths across distinct $Z$-chains become infinitely penalized, so the 2D polynomial-time MWPM decoder automatically reduces to exact decoupled 1D maximum-likelihood decoding on each $Z$-chain with threshold $p_c = 1/2$.

## Depends on

- [$XZZX$ surface code](xzzx-surface-code.md)
- [Threshold for minimum-weight decoding of the toric code](../topological-codes/threshold-for-minimum-weight-decoding-of-the-toric-code.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results and Methods. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
