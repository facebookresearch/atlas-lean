# El Gamal–Cover achievable region for multiple descriptions

For two descriptions of a memoryless source decoded separately and jointly, the El Gamal–Cover region is achievable, and for the Gaussian source with squared error it gives exactly the Ozarow rate region.

**Theorem (El Gamal–Cover, 1982; Ozarow, 1980).** Let $X_1, X_2, \ldots$ be i.i.d. with law $P_X$ on a finite alphabet with distortion measure $d$. An encoder observing $X^n$ produces two descriptions at rates $R_1, R_2$; decoder $j \in \{1, 2\}$ sees message $j$ and must achieve expected distortion $D_j$, and decoder $0$ sees both and must achieve $D_0$. For any reconstruction variables $(\hat X_0, \hat X_1, \hat X_2)$ jointly distributed with $X$ such that $E\,d(X, \hat X_j) \le D_j$ for $j = 0, 1, 2$, all rate pairs with

$$
R_1 > I(X; \hat X_1), \quad R_2 > I(X; \hat X_2), \quad R_1 + R_2 > I(X; \hat X_0 \hat X_1 \hat X_2) + I(\hat X_1; \hat X_2)
$$

are achievable. For a Gaussian source $X \sim \mathcal{N}(0, 1)$ with squared-error distortion and $0 < D_0 \le D_j \le 1$, the achievable region is exactly the set of $(R_1, R_2)$ with $D_j \ge 2^{-2R_j}$ for $j = 1, 2$ and $D_0 \ge 2^{-2(R_1+R_2)}/\gamma$ (Ozarow's region), where $\gamma = 1$ if $D_1 + D_2 \ge 1 + 2^{-2(R_1+R_2)}$ and otherwise

$$
\gamma = 1 - \Bigl(\sqrt{(1 - D_1)(1 - D_2)} - \sqrt{D_1 D_2 - 2^{-2(R_1+R_2)}}\Bigr)^2 .
$$

## Expansion

Achievability generates two codebooks for $\hat X_1$ and $\hat X_2$ at rates $R_1, R_2$ and a refinement codebook for $\hat X_0$; the excess $I(\hat X_1; \hat X_2)$ in the sum rate pays for finding a pair of codewords that are jointly typical with each other and with the source (a mutual covering lemma). Ozarow's converse for the Gaussian case introduces an auxiliary noisy version of the source and uses the entropy power inequality to bound the joint description.

Key unstated prerequisites needed before this node is ready for formalization:

- The mutual covering lemma for pairs of codebooks.
- The Gaussian rate-distortion function $\sigma^2 2^{-2R}$.
- The entropy power inequality for the Gaussian converse.

## Depends on

- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Finite Rate Distortion](finite-rate-distortion.md)

## Proof depends on

- [Achievability of the rate-distortion function](../achievability-of-the-rate-distortion-function.md)
- [Finite Rate Distortion](finite-rate-distortion.md)
- [Covering lemma](../covering-lemma.md)
- [Gaussian rate-distortion function](../the-gaussian-rate-distortion-function-at-every-d/rate-distortion-eq-ite.md)
- [Shannon–Stam entropy power inequality](../../entropy-and-mutual-information/differential-entropy-and-entropy-power/shannon-stam-entropy-power-inequality.md)

## Sources

- A. El Gamal and T. M. Cover, "Achievable rates for multiple descriptions", *IEEE Transactions on Information Theory* 28(6) (1982), 851–857, [doi:10.1109/TIT.1982.1056588](https://doi.org/10.1109/TIT.1982.1056588) (Theorem 1).
- L. Ozarow, "On a source-coding problem with two channels and three receivers", *Bell System Technical Journal* 59(10) (1980), 1909–1921, [doi:10.1002/j.1538-7305.1980.tb03344.x](https://doi.org/10.1002/j.1538-7305.1980.tb03344.x) (main theorem).
