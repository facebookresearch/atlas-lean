# Cover–El Gamal–Salehi correlated sources over the MAC

Correlated sources can be sent losslessly over a multiple-access channel under single-letter conditions that exploit the correlation and its common part, and source–channel separation can then be strictly suboptimal.

**Theorem (Cover–El Gamal–Salehi, 1980).** Let $(U_i, V_i)$ be i.i.d. with law $p(u, v)$ on finite alphabets, and let $K = f(U) = g(V)$ be their Gács–Körner common part. A pair of encoders observing $U^n$ and $V^n$ respectively, with encoder $1$ sending $X_1^n$ as a function of $U^n$ and encoder $2$ sending $X_2^n$ as a function of $V^n$ over a discrete memoryless multiple-access channel $p(y \mid x_1, x_2)$, can make the receiver recover $(U^n, V^n)$ with vanishing error probability if, for some joint law

$$
p(u, v)\, p(w \mid k)\, p(x_1 \mid u, w)\, p(x_2 \mid v, w), \qquad k = f(u) = g(v),
$$

with $W$ on a finite alphabet,

$$
\begin{aligned}
H(U \mid V) &< I(X_1; Y \mid X_2, V, W), \qquad H(V \mid U) < I(X_2; Y \mid X_1, U, W),\\
H(U, V \mid K) &< I(X_1, X_2; Y \mid K, W), \qquad H(U, V) < I(X_1, X_2; Y).
\end{aligned}
$$

There are sources and channels for which these conditions hold although $H(U, V) > \max_{p(x_1)p(x_2)} I(X_1, X_2; Y)$, so separate source coding followed by multiple-access channel coding is strictly suboptimal.

## Expansion

The common part $K^n$ is computed by both encoders, which share a codebook of sequences $W^n$ indexed by $K^n$; each encoder then maps its source sequence into a channel codeword generated conditionally on $W^n$ and on its own source (correlation-preserving codebooks), and the receiver uses joint typicality decoding of $(U^n, V^n)$ against $Y^n$. The error analysis enumerates the four error events (only $U^n$ wrong, only $V^n$ wrong, both wrong with common part right, all wrong), which give the four inequalities. The separation counterexample uses the binary adder channel with correlated binary sources.

Key unstated prerequisites needed before this node is ready for formalization:

- Gács–Körner common part of a pair of random variables.
- Joint source–channel typicality decoding and its error events.

## Depends on

- [Operational capacity region of a two-user discrete memoryless channel](mac-capacity-region.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)

## Proof depends on

- [Operational capacity region of a two-user discrete memoryless channel](mac-capacity-region.md)
- [Conditional Shannon entropy given a sub-$\sigma$-algebra](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/conditional-shannon-entropy.md)
- [Gács–Körner common information](../../entropy-and-mutual-information/conditional-mutual-information/gacs-korner-common-information.md)
- [Joint typicality (finite iid)](../../source-coding/joint-typicality.md)
- [Slepian–Wolf theorem](../../source-coding/slepianwolf-theorem.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Sources

- T. M. Cover, A. El Gamal and M. Salehi, "Multiple access channels with arbitrarily correlated sources", *IEEE Transactions on Information Theory* 26(6) (1980), 648–657, [doi:10.1109/TIT.1980.1056273](https://doi.org/10.1109/TIT.1980.1056273) (main theorem and example).
