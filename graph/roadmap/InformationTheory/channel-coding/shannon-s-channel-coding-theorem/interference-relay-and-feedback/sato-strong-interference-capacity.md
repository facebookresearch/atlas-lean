# Sato–Carleial capacity of the interference channel under strong interference

Under strong interference, the capacity region of the two-user Gaussian interference channel is the intersection of the two multiple-access capacity regions, so each receiver can decode both messages at no loss.

**Theorem (Sato, 1981; Carleial, 1975).** Consider the Gaussian interference channel $Y_1 = X_1 + a X_2 + Z_1$, $Y_2 = b X_1 + X_2 + Z_2$ with real gains $a, b$, independent i.i.d. noises $Z_j \sim \mathcal{N}(0, 1)$, and power constraints $\frac1n\sum_i x_{ji}^2 \le P_j$. Write $\mathsf{C}(t) = \tfrac12 \log_2(1 + t)$. If $a^2 \ge 1$ and $b^2 \ge 1$ (strong interference), the capacity region is the set of $(R_1, R_2)$ with

$$
R_1 \le \mathsf{C}(P_1), \quad R_2 \le \mathsf{C}(P_2), \quad R_1 + R_2 \le \min\{\mathsf{C}(P_1 + a^2 P_2),\ \mathsf{C}(b^2 P_1 + P_2)\}.
$$

If moreover $a^2 \ge 1 + P_1$ and $b^2 \ge 1 + P_2$ (very strong interference), the sum-rate constraints are inactive and the capacity region is $[0, \mathsf{C}(P_1)] \times [0, \mathsf{C}(P_2)]$.

## Expansion

Achievability: each receiver decodes both messages, which is possible in the intersection of the two Gaussian multiple-access regions. Converse: under strong interference, a receiver that can decode its own message can also reconstruct a less noisy version of the other sender's signal, since $a^2 \ge 1$ means receiver 1 sees $X_2$ at least as well as receiver 2 after removing $X_1$; hence any achievable pair is achievable for both multiple-access channels. Carleial's very strong interference case follows by successive decoding of the interference first.

Key unstated prerequisites needed before this node is ready for formalization:

- Capacity region of the two-user Gaussian multiple-access channel.
- The strong-interference condition $I(X_2; Y_2 \mid X_1) \le I(X_2; Y_1 \mid X_1)$ for all product inputs and its Gaussian form.

## Depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Single-letter capacity region of the two-user multiple-access channel](../../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)

## Proof depends on

- [Capacity of the scalar additive Gaussian noise channel](../../scalar-gaussian-channel/capacity-of-the-scalar-additive-gaussian-noise-channel.md)
- [Single-letter capacity region of the two-user multiple-access channel](../../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)
- [Fano's inequality](../../../information-inequalities/fano-s-inequality/fano-inequality.md)
- [Differential entropy and Gaussian maximum entropy](../../differential-entropy-and-gaussian-maximum-entropy.md)

## Sources

- H. Sato, "The capacity of the Gaussian interference channel under strong interference", *IEEE Transactions on Information Theory* 27(6) (1981), 786–788, [doi:10.1109/TIT.1981.1056416](https://doi.org/10.1109/TIT.1981.1056416) (main theorem).
- A. B. Carleial, "A case where interference does not reduce capacity", *IEEE Transactions on Information Theory* 21(5) (1975), 569–570.
