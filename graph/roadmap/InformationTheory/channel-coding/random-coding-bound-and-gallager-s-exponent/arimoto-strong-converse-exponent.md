# Arimoto strong converse exponent

Above capacity, the probability of correct decoding of every code for a discrete memoryless channel decays exponentially in the blocklength, with an explicit exponent expressed through Gallager's function at negative arguments.

**Theorem (Arimoto, 1973).** Let $W$ be a discrete memoryless channel with finite alphabets and capacity $C$, and for $-1 < \rho \le 0$ and input law $P$ let $E_0(\rho, P) = -\log_2 \sum_{y} \bigl(\sum_{x} P(x) W(y \mid x)^{1/(1+\rho)}\bigr)^{1+\rho}$. Define

$$
E_{\mathrm{sc}}(R) = \sup_{-1 < \rho < 0} \Bigl[-\rho R + \min_{P} E_0(\rho, P)\Bigr].
$$

Then every code of blocklength $n$ with $M \ge 2^{nR}$ messages has average probability of correct decoding at most $2^{-n E_{\mathrm{sc}}(R)}$, and $E_{\mathrm{sc}}(R) > 0$ for every $R > C$.

## Expansion

Fix a code with $M$ codewords $x_1, \ldots, x_M \in \mathcal{X}^n$, maximum-likelihood decoding, and let $Q$ be the uniform law on the codewords, a law on $\mathcal{X}^n$ that is in general not a product. Then $P_c = \frac1M \sum_{y^n} \max_m W^n(y^n \mid x_m)$. For $s = 1/(1+\rho) > 1$ (that is, $-1 < \rho < 0$) use $\max_m a_m \le (\sum_m a_m^{s})^{1/s}$ to get

$$
P_c \le M^{\rho} \sum_{y^n} \Bigl(\sum_{x^n} Q(x^n)\, W^n(y^n \mid x^n)^{1/(1+\rho)}\Bigr)^{1+\rho}.
$$

The right-hand sum is at most its maximum over all laws $Q$ on $\mathcal{X}^n$, and for $-1 < \rho < 0$ this maximum for the product channel $W^n$ equals the $n$-th power of the single-letter maximum $\max_P 2^{-E_0(\rho, P)}$ (Arimoto's product lemma; equivalently, additivity of Rényi capacity of order $1/(1+\rho) > 1$). With $M \ge 2^{nR}$ and $\rho < 0$ this gives $P_c \le 2^{-n[-\rho R + \min_P E_0(\rho, P)]}$, and optimizing over $\rho$ gives the theorem. Positivity above capacity follows because $E_0(0, P) = 0$ and $\partial E_0/\partial \rho$ at $\rho = 0$ equals $I(P, W)$, so for $R > C$ small negative $\rho$ make the bracket positive. All logarithms are base $2$ and $C$ is in bits.

Key unstated prerequisites needed before this node is ready for formalization:

- Gallager's function $E_0(\rho, P)$ for negative $\rho$ and its derivative at $\rho = 0$.
- The power-sum bound on a maximum and its application to the block codeword law.
- Arimoto's product lemma: the maximum over laws on $\mathcal{X}^n$ of the $n$-letter quantity factorizes for product channels when $-1 < \rho < 0$.

## Depends on

- [Gallager's function $E_0(\rho, p)$](gallager-e0.md)

## Proof depends on

- [Gallager's function $E_0(\rho, p)$](gallager-e0.md)

## Sources

- S. Arimoto, "On the converse to the coding theorem for discrete memoryless channels", *IEEE Transactions on Information Theory* 19(3) (1973), 357–359, [doi:10.1109/TIT.1973.1055007](https://doi.org/10.1109/TIT.1973.1055007) (main theorem).
