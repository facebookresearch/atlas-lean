# Lugannani–Rice tail approximation

Tail probabilities of a sample mean are approximated, with relative error $O(1/n)$ over compact ranges of thresholds, by a normal tail at the signed root of the saddlepoint exponent plus a simple correction term.

**Theorem (Lugannani–Rice).** Under the assumptions of the Daniels saddlepoint approximation, let $\mu = \mathbb{E}X_1$, and for $x \in \mathcal{I} = K'((a, b))$, $x \ne \mu$, let $\hat s$ solve $K'(\hat s) = x$ and

$$
\hat w = \operatorname{sgn}(\hat s) \sqrt{2 n \bigl( \hat s x - K(\hat s) \bigr)}, \qquad \hat u = \hat s \sqrt{n K''(\hat s)}, \qquad L_n(x) = 1 - \Phi(\hat w) + \varphi(\hat w) \Bigl( \frac{1}{\hat u} - \frac{1}{\hat w} \Bigr),
$$

extended continuously to $x = \mu$ by $L_n(\mu) = \tfrac12 - \kappa_3/(6\sqrt{2\pi n}\,\kappa_2^{3/2})$ with $\kappa_j = K^{(j)}(0)$. Then: (i) $P(\bar X_n \ge x) = L_n(x)\,\bigl(1 + O(n^{-1})\bigr)$ uniformly for $x$ in compact subsets of $\mathcal{I}$; (ii) in the normal-deviation range, $P(\bar X_n \ge x) = L_n(x) + O(n^{-3/2})$ uniformly for $|x - \mu| \le C n^{-1/2}$, for each $C > 0$.

## Expansion

The proof writes the upper tail as the inversion integral $\frac{1}{2\pi i}\int_{\tau - i\infty}^{\tau + i\infty} e^{n(K(s) - sx)}\, s^{-1}\, ds$ along a vertical line through $\tau = \hat s$, valid for $\hat s > 0$; for $x < \mu$ (so $\hat s < 0$) moving the contour across the pole at $s = 0$ contributes the residue $1$, which is how the same formula covers lower thresholds. One changes variables by $n(K(s) - s x) = \tfrac12 w^2 - \hat w w$, which maps $s = 0$ to $w = 0$ and the saddlepoint $s = \hat s$ to $w = \hat w$ (where both sides equal $-\hat w^2/2$), and splits $s^{-1}\, ds/dw = w^{-1} + (s^{-1}\, ds/dw - w^{-1})$. The first part integrates exactly to $1 - \Phi(\hat w)$; the second is regular at $w = \hat w$ and Laplace's method gives the leading term $\varphi(\hat w)(1/\hat u - 1/\hat w)$ with the stated relative and absolute remainders.

## Depends on

- [Daniels' saddlepoint approximation for the density of a mean](daniels-saddlepoint-approximation.md)

## Proof depends on

- [Daniels' saddlepoint approximation for the density of a mean](daniels-saddlepoint-approximation.md)

## Sources

- R. Lugannani and S. Rice, "Saddle point approximation for the distribution of the sum of independent random variables", *Advances in Applied Probability*, 1980, Section 2, <https://doi.org/10.2307/1426607>.
- H. E. Daniels, "Tail probability approximations", *International Statistical Review*, 1987, Sections 2 and 3, <https://doi.org/10.2307/1403269>.
