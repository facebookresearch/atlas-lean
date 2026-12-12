# Polyanskiy–Poor–Verdú normal approximation and channel dispersion

For a discrete memoryless channel, the logarithm of the maximal code size at blocklength n and error probability epsilon is n times capacity minus the square root of n times the dispersion times the inverse Gaussian tail at epsilon, up to O(log n).

**Theorem (Polyanskiy–Poor–Verdú, 2010).** Let $W$ be a discrete memoryless channel with finite input and output alphabets, capacity $C$ (bits per use), and set $\Pi$ of capacity-achieving input distributions. For $P \in \Pi$ let $PW$ be the output law and $\imath(x;y) = \log_2 \frac{W(y \mid x)}{PW(y)}$ the information density (the same output law for all $P \in \Pi$). Define the channel dispersion

$$
V = \min_{P \in \Pi} E_{X \sim P}\Bigl[\operatorname{Var}\bigl(\imath(X;Y) \mid X\bigr)\Bigr], \qquad Y \mid X \sim W(\cdot \mid X),
$$

where the conditional variance is taken under $W(\cdot \mid X)$ and the expectation is outside it, and assume $V > 0$. Fix $0 < \varepsilon < 1/2$ and let $M^*(n, \varepsilon)$ be the largest number of messages of a code of blocklength $n$ with average error probability at most $\varepsilon$. Then, as $n \to \infty$ with $\varepsilon$ fixed,

$$
\log_2 M^*(n, \varepsilon) = nC - \sqrt{nV}\, Q^{-1}(\varepsilon) + O(\log n),
$$

where $Q(t) = \int_t^\infty (2\pi)^{-1/2} e^{-u^2/2}\, du$. The same expansion holds for maximal error probability.

## Expansion

Achievability uses the random-coding union (or dependence-testing) bound: for any input law, some code has error at most $E\min\{1, (M-1) P[\imath(\bar X;Y) \ge \imath(X;Y) \mid X, Y]\}$, evaluated with the Berry–Esseen theorem for the i.i.d. sum $\sum_i \imath(X_i;Y_i)$ under a capacity-achieving law attaining $V$. The converse is the meta-converse: any code yields a binary hypothesis test between $P_{XY}$ and $P_X \times Q_Y$, so $\log_2 M$ is bounded by the Neyman–Pearson function; choosing $Q_Y$ as the product of the capacity-achieving output law and applying Berry–Esseen to each codeword composition gives the matching term.

Key unstated prerequisites needed before this node is ready for formalization:

- Information density, its conditional variance and the definition of channel dispersion.
- The random-coding union bound and the meta-converse (Neyman–Pearson) bound for one-shot channel codes.
- The Berry–Esseen theorem for sums of independent non-identically distributed variables.

## Depends on

- [Shannon's channel coding theorem, achievability](channel-coding-achievability.md)
- [Law of large numbers for information density](../law-of-large-numbers-for-information-density.md)

## Proof depends on

- [Shannon's channel coding theorem, achievability](channel-coding-achievability.md)
- [Law of large numbers for information density](../law-of-large-numbers-for-information-density.md)
- [Strong converse for discrete memoryless channels](channel-coding-strong-converse.md)
- [One-shot achievability (Shannon/Feinstein/DT bounds)](../one-shot-achievability.md)

## Sources

- Y. Polyanskiy, H. V. Poor and S. Verdú, "Channel coding rate in the finite blocklength regime", *IEEE Transactions on Information Theory* 56(5) (2010), 2307–2359, [doi:10.1109/TIT.2010.2043769](https://doi.org/10.1109/TIT.2010.2043769) (normal approximation for discrete memoryless channels).
