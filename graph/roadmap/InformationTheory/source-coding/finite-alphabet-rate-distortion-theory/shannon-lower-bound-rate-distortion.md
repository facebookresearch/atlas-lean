# Shannon lower bound on the rate-distortion function

For a real source with a density and mean-squared error, the rate-distortion function is at least the differential entropy minus that of a Gaussian of variance D; equality holds for Gaussian sources and the bound is asymptotically tight as D tends to zero.

**Theorem (Shannon, 1959; Linder–Zamir, 1994).** Let $X$ be a real random variable with a density, finite variance and finite differential entropy $h(X)$ (in bits). For mean-squared-error distortion the rate-distortion function satisfies, for every $D > 0$,

$$
R(D) \ge h(X) - \tfrac12 \log_2(2\pi e D),
$$

with equality for all $0 < D \le \operatorname{Var}(X)$ when $X$ is Gaussian. Moreover, if $h(X) > -\infty$ and $E X^2 < \infty$, then $R(D) - \bigl[h(X) - \tfrac12\log_2(2\pi e D)\bigr] \to 0$ as $D \to 0$.

## Expansion

For any test channel with $E(X - \hat X)^2 \le D$, write $I(X; \hat X) = h(X) - h(X \mid \hat X) \ge h(X) - h(X - \hat X)$ and bound $h(X - \hat X)$ by the maximum entropy of a real variable with second moment at most $D$, which is the Gaussian value $\tfrac12\log_2(2\pi e D)$. Asymptotic tightness, due to Linder and Zamir, uses the additive-noise test channel $\hat X = X + N$ with small Gaussian or uniform $N$ and a continuity argument for $h(X + N)$ as the noise vanishes.

Key unstated prerequisites needed before this node is ready for formalization:

- Differential entropy and the maximum-entropy property of the Gaussian under a second-moment constraint.
- The rate-distortion function for real-valued sources as an infimum of mutual informations.
- Continuity of differential entropy under vanishing additive noise.

## Depends on

- [Gaussian rate-distortion function](../the-gaussian-rate-distortion-function-at-every-d/rate-distortion-eq-ite.md)
- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)

## Proof depends on

- [Gaussian rate-distortion function](../the-gaussian-rate-distortion-function-at-every-d/rate-distortion-eq-ite.md)
- [Differential entropy and Gaussian maximum entropy](../../channel-coding/differential-entropy-and-gaussian-maximum-entropy.md)
- [Converse for lossy source coding](../converse-for-lossy-source-coding.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)

## Sources

- C. E. Shannon, "Coding theorems for a discrete source with a fidelity criterion", *IRE National Convention Record* 7(4) (1959), 142–163 (Section 4, lower bound for difference distortion measures).
- T. Linder and R. Zamir, "On the asymptotic tightness of the Shannon lower bound", *IEEE Transactions on Information Theory* 40(6) (1994), 2026–2031, [doi:10.1109/18.340474](https://doi.org/10.1109/18.340474) (Theorem 1).
