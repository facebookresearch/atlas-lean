# Wagner–Tavildar–Viswanath quadratic Gaussian two-terminal rate region

For two jointly Gaussian sources encoded separately under mean-squared-error constraints, the Berger–Tung inner bound with Gaussian auxiliary descriptions is the exact rate region.

**Theorem (Wagner–Tavildar–Viswanath, 2008).** Let $(X_{1i}, X_{2i})$ be i.i.d. zero-mean jointly Gaussian with unit variances and correlation coefficient $\rho \in (-1, 1)$. Encoders $1$ and $2$ observe $X_1^n$ and $X_2^n$ separately and send at rates $R_1, R_2$ (in bits per symbol); a joint decoder outputs $\hat{X}_1^n, \hat{X}_2^n$, and $(R_1, R_2)$ is achievable at $(D_1, D_2)$ if $\limsup_n \frac1n \sum_i E(X_{ji} - \hat X_{ji})^2 \le D_j$ for $j = 1, 2$. Let $\mathcal{R}(D_1, D_2)$ be the closure of the set of achievable pairs. For $0 < D_1 < 1$ and $0 < D_2 < 1$, $\mathcal{R}(D_1, D_2)$ equals the set of $(R_1, R_2) \in \mathbb{R}_{\ge 0}^2$ satisfying

$$
R_1 \ge \tfrac12 \log_2^+ \frac{1 - \rho^2 + \rho^2 2^{-2R_2}}{D_1}, \quad R_2 \ge \tfrac12 \log_2^+ \frac{1 - \rho^2 + \rho^2 2^{-2R_1}}{D_2}, \quad R_1 + R_2 \ge \tfrac12 \log_2^+ \frac{(1-\rho^2)\beta(D_1, D_2)}{2 D_1 D_2},
$$

where $\log_2^+ t = \max(\log_2 t, 0)$ and $\beta(D_1, D_2) = 1 + \sqrt{1 + 4\rho^2 D_1 D_2 / (1-\rho^2)^2}$. This region coincides with the Berger–Tung inner bound evaluated with jointly Gaussian auxiliaries. (For $\rho = 0$ it reduces to $R_j \ge \frac12 \log_2(1/D_j)$; distortion levels $D_j \ge 1$, met by the zero reconstruction, are outside the stated range.)

## Expansion

Achievability is the Berger–Tung scheme with $U_j = X_j + N_j$ for independent Gaussian noises $N_j$. The individual-rate converses are Oohama's one-helper bounds. The sum-rate converse embeds the problem into a remote-source (CEO-type) problem in which both sources are noisy observations of a common Gaussian variable, and uses an entropy-power-inequality argument to show Gaussian auxiliaries are optimal there; tuning the remote source to make the bounds meet closes the gap.

Key unstated prerequisites needed before this node is ready for formalization:

- The Berger–Tung inner bound and its evaluation with Gaussian test channels.
- The Gaussian rate-distortion function and Oohama's one-helper converse.
- The entropy power inequality, used in the remote-source sum-rate converse.

## Depends on

- [Gaussian rate-distortion function](../the-gaussian-rate-distortion-function-at-every-d/rate-distortion-eq-ite.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)

## Proof depends on

- [Gaussian rate-distortion function](../the-gaussian-rate-distortion-function-at-every-d/rate-distortion-eq-ite.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Berger–Tung bounds for multiterminal source coding](berger-tung-multiterminal-bounds.md)
- [Differential entropy of a centred normal law](../../entropy-and-mutual-information/gaussian-entropy/gauss-entropy-eq.md)
- [Shannon–Stam entropy power inequality](../../entropy-and-mutual-information/differential-entropy-and-entropy-power/shannon-stam-entropy-power-inequality.md)

## Sources

- A. B. Wagner, S. Tavildar and P. Viswanath, "Rate region of the quadratic Gaussian two-encoder source-coding problem", *IEEE Transactions on Information Theory* 54(5) (2008), 1938–1961, [doi:10.1109/TIT.2008.920343](https://doi.org/10.1109/TIT.2008.920343) (Theorem 1).
