# Wyner–Ziv rate-distortion with decoder side information

When side information correlated with a memoryless source is available only at the decoder, the minimal rate for a distortion constraint is given by a single-letter auxiliary-variable formula, generally exceeding the rate when both terminals see the side information.

**Theorem (Wyner–Ziv, 1976).** Let $(X_i, Y_i)$ be i.i.d. pairs with law $P_{XY}$ on finite alphabets $\mathcal{X} \times \mathcal{Y}$, let $\hat{\mathcal{X}}$ be a finite reconstruction alphabet and $d : \mathcal{X} \times \hat{\mathcal{X}} \to [0, \infty)$ a distortion measure, and let $D_{\min} = E\bigl[\min_{\hat x} d(X, \hat x)\bigr]$. A rate $R \ge 0$ is achievable at distortion $D$ if for every $\varepsilon > 0$ and all large $n$ there are an encoder $f : \mathcal{X}^n \to \{1, \ldots, \lfloor 2^{n(R+\varepsilon)} \rfloor\}$ and a decoder $g : \{1, \ldots, \lfloor 2^{n(R+\varepsilon)} \rfloor\} \times \mathcal{Y}^n \to \hat{\mathcal{X}}^n$ such that $E\,\frac1n\sum_i d(X_i, g(f(X^n), Y^n)_i) \le D + \varepsilon$. For $D \ge D_{\min}$ the infimum of achievable rates is

$$
R_{\mathrm{WZ}}(D) = \min \bigl[I(X;U) - I(Y;U)\bigr],
$$

the minimum over conditional laws $P_{U|X}$ on a finite alphabet with $|\mathcal{U}| \le |\mathcal{X}| + 1$ (the joint law being $P_{XY} P_{U|X}$, so that $U - X - Y$ is a Markov chain) and functions $\phi : \mathcal{U} \times \mathcal{Y} \to \hat{\mathcal{X}}$ with $E\,d(X, \phi(U, Y)) \le D$; this feasible set is nonempty and compact for $D \ge D_{\min}$ (take $U = X$), so the minimum is attained. For $D < D_{\min}$ no rate is achievable and $R_{\mathrm{WZ}}(D) = +\infty$. Moreover $R_{\mathrm{WZ}}(D) \ge R_{X|Y}(D)$, the conditional rate-distortion function when the encoder also sees $Y^n$.

## Expansion

Achievability combines covering and binning: generate about $2^{nI(X;U)}$ codewords $U^n$, distribute them into about $2^{n(I(X;U)-I(Y;U))}$ bins, send the bin index of a codeword jointly typical with $X^n$, and let the decoder pick the unique codeword in the bin jointly typical with $Y^n$, then apply $\phi$ letterwise. The converse defines $U_i = (M, Y^{i-1}, Y_{i+1}^n)$ and uses the chain rule and the Markov structure; the cardinality bound follows from the support lemma, preserving $P_X$, the objective and the distortion. A separate theorem of Wyner extends the formula to general (including Gaussian) sources: for jointly Gaussian $(X, Y)$ under squared error, $R_{\mathrm{WZ}}(D) = R_{X|Y}(D) = \max\{\frac12 \log_2(\sigma^2_{X|Y}/D), 0\}$ for $D > 0$, where $\sigma^2_{X|Y}$ is the conditional variance of $X$ given $Y$; that continuous-alphabet statement is not part of the finite-alphabet theorem above.

Key unstated prerequisites needed before this node is ready for formalization:

- Covering and binning with joint typicality decoding using decoder side information.
- The converse with $U_i = (M, Y^{i-1}, Y_{i+1}^n)$ and the support lemma for the cardinality bound.
- Feasibility of the distortion constraint: $D \ge D_{\min}$ and compactness of the feasible set.

## Depends on

- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Converse for lossy source coding](../converse-for-lossy-source-coding.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)

## Proof depends on

- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Converse for lossy source coding](../converse-for-lossy-source-coding.md)
- [Mutual information of a finite joint law](../../entropy-and-mutual-information/conditional-mutual-information/finite-mutual-information.md)
- [Covering lemma](../covering-lemma.md)
- [Slepian–Wolf theorem](../slepianwolf-theorem.md)
- [Joint typicality (finite iid)](../joint-typicality.md)

## Sources

- A. D. Wyner and J. Ziv, "The rate-distortion function for source coding with side information at the decoder", *IEEE Transactions on Information Theory* 22(1) (1976), 1–10, [doi:10.1109/TIT.1976.1055508](https://doi.org/10.1109/TIT.1976.1055508) (the main theorem for finite alphabets).
- A. D. Wyner, "The rate-distortion function for source coding with side information at the decoder—II: general sources", *Information and Control* 38(1) (1978), 60–80, [doi:10.1016/S0019-9958(78)90034-7](https://doi.org/10.1016/S0019-9958%2878%2990034-7) (extension to general sources, including the Gaussian case).
