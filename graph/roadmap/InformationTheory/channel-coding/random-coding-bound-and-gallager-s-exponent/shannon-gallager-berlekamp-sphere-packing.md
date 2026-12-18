# Shannon–Gallager–Berlekamp sphere-packing bound

Every code of rate R for a discrete memoryless channel has error probability at least exponentially small with the sphere-packing exponent, which matches Gallager's random-coding exponent between the critical rate and capacity.

**Theorem (Shannon–Gallager–Berlekamp, 1967).** Let $W$ be a discrete memoryless channel with finite alphabets and capacity $C > 0$ (in bits), let $E_0(\rho, P) = -\log_2 \sum_{y} \bigl(\sum_{x} P(x) W(y \mid x)^{1/(1+\rho)}\bigr)^{1+\rho}$ for $\rho \ge 0$, and define, with values in $[0, +\infty]$,

$$
E_{\mathrm{sp}}(R) = \sup_{\rho \ge 0} \Bigl[\max_{P} E_0(\rho, P) - \rho R\Bigr], \qquad E_r(R) = \max_{0 \le \rho \le 1} \Bigl[\max_{P} E_0(\rho, P) - \rho R\Bigr].
$$

Let $R_\infty = \inf\{R : E_{\mathrm{sp}}(R) < \infty\}$ and let $R_{\mathrm{cr}}$ be the smallest rate $R$ for which the supremum defining $E_{\mathrm{sp}}(R)$ is attained at some $\rho \le 1$, so that $E_{\mathrm{sp}} = E_r$ on $[R_{\mathrm{cr}}, C]$. For every $R$ with $R_\infty < R < C$ and every code of blocklength $n$ with at least $2^{nR}$ messages, the maximal error probability, and also the average error probability, is at least $2^{-n [E_{\mathrm{sp}}(R - o(1)) + o(1)]}$, where the $o(1)$ terms tend to $0$ as $n \to \infty$ uniformly in the code. Consequently the reliability function $E(R)$, the optimal exponent of the error probability, equals $E_{\mathrm{sp}}(R) = E_r(R)$ for $R_{\mathrm{cr}} \le R < C$.

## Expansion

First reduce to fixed-composition codes, losing only a polynomial factor in the number of codewords. For a fixed composition $P$, compare the channel output law with a tilted output law $Q$: some codeword's decoding region must have small $Q$-probability, and a change-of-measure argument (a Chernoff-type bound on the log-likelihood ratio between $W(\cdot \mid x)$ and $Q$) converts this into a lower bound on the error probability with exponent $\min_V\{D(V\|W \mid P) : I(P, V) \le R\}$, which equals the expression above by convex duality.

Key unstated prerequisites needed before this node is ready for formalization:

- Fixed-composition codes and the method of types for channel output sequences.
- Convex duality between the type-based sphere-packing exponent and the $E_0$ formulation.
- Gallager's random-coding exponent and the critical rate.

## Depends on

- [Gallager's function $E_0(\rho, p)$](gallager-e0.md)
- [Gallager's coding theorem, rate form](exists-code-avg-error-le-exp-rate.md)

## Proof depends on

- [Gallager's function $E_0(\rho, p)$](gallager-e0.md)
- [Gallager's coding theorem, rate form](exists-code-avg-error-le-exp-rate.md)
- [Type class](../../entropy-and-mutual-information/method-of-types/type-class.md)
- [Strong converse for discrete memoryless channels](../shannon-s-channel-coding-theorem/channel-coding-strong-converse.md)

## Sources

- C. E. Shannon, R. G. Gallager and E. R. Berlekamp, "Lower bounds to error probability for coding on discrete memoryless channels I", *Information and Control* 10(1) (1967), 65–103, [doi:10.1016/S0019-9958(67)90052-6](https://doi.org/10.1016/S0019-9958%2867%2990052-6) (sphere-packing lower bound and the resulting reliability function above the critical rate).
