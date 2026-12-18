# Han–Kobayashi achievable region for the interference channel

Splitting each message of a two-user interference channel into a common part decoded by both receivers and a private part decoded only by its own receiver yields the Han–Kobayashi achievable region.

**Theorem (Han–Kobayashi, 1981).** Let $p(y_1, y_2 \mid x_1, x_2)$ be a two-user discrete memoryless interference channel with finite alphabets, where sender $j$ has a message $M_j$ for receiver $j$ only; rates are in bits per channel use. For a time-sharing variable $Q$ and auxiliaries with finite alphabets and joint law $p(q)p(u_1, x_1 \mid q)p(u_2, x_2 \mid q)$, let $\mathcal{R}_{\mathrm{HK}}(p)$ be the set of rate pairs $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ satisfying

$$
\begin{aligned}
R_1 &\le I(X_1; Y_1 \mid U_2, Q), \qquad R_2 \le I(X_2; Y_2 \mid U_1, Q),\\
R_1 + R_2 &\le I(X_1, U_2; Y_1 \mid Q) + I(X_2; Y_2 \mid U_1, U_2, Q),\\
R_1 + R_2 &\le I(X_2, U_1; Y_2 \mid Q) + I(X_1; Y_1 \mid U_1, U_2, Q),\\
R_1 + R_2 &\le I(X_1, U_2; Y_1 \mid U_1, Q) + I(X_2, U_1; Y_2 \mid U_2, Q),\\
2R_1 + R_2 &\le I(X_1, U_2; Y_1 \mid Q) + I(X_1; Y_1 \mid U_1, U_2, Q) + I(X_2, U_1; Y_2 \mid U_2, Q),\\
R_1 + 2R_2 &\le I(X_2, U_1; Y_2 \mid Q) + I(X_2; Y_2 \mid U_1, U_2, Q) + I(X_1, U_2; Y_1 \mid U_1, Q).
\end{aligned}
$$

Then every $\mathcal{R}_{\mathrm{HK}}(p)$ is contained in the capacity region (the closure of the set of achievable rate pairs), so their union over all such laws is an inner bound; it is not claimed to be the capacity region. In the scheme, $U_j$ carries a common part of $M_j$; receiver $j$ must recover its whole message $M_j$ (common and private parts) correctly, while the other user's common part is decoded non-uniquely, i.e. its errors are not counted.

## Expansion

Each sender superimposes a private codebook on a common codebook. Receiver $j$ looks for the unique pair of own common and private indices that is jointly typical with some common index of the other sender (simultaneous non-unique decoding). The error analysis gives a polytope in the four component rates with strict inequalities; Fourier–Motzkin elimination of the rate splits yields the compact form above, in which constraints whose right-hand side is zero simply force the corresponding rate to zero. Strict inequalities give achievability, and taking the closure of the achievable set gives the non-strict form, including zero-rate boundary points.

Key unstated prerequisites needed before this node is ready for formalization:

- Superposition coding and simultaneous non-unique joint-typicality decoding.
- Fourier–Motzkin elimination of auxiliary rate-split variables.
- Time sharing via a coded time-sharing variable $Q$.

## Depends on

- [Single-letter capacity region of the two-user multiple-access channel](../../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Single-letter capacity region of the two-user multiple-access channel](../../remaining-clauses-of-two-user-discrete-memoryless-mac-and-ac.md)
- [Mutual information of a finite joint law](../../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Shannon's channel coding theorem, achievability](../channel-coding-achievability.md)
- [Joint typicality (finite iid)](../../../source-coding/joint-typicality.md)

## Sources

- T. S. Han and K. Kobayashi, "A new achievable rate region for the interference channel", *IEEE Transactions on Information Theory* 27(1) (1981), 49–60, [doi:10.1109/TIT.1981.1056307](https://doi.org/10.1109/TIT.1981.1056307) (main theorem).
- A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press (2011), [doi:10.1017/CBO9781139030687](https://doi.org/10.1017/CBO9781139030687) (Chapter 6, the Han–Kobayashi inner bound in the compact form stated above, with simultaneous non-unique decoding).
