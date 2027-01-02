# Grid approximation for the auxiliary circular maximum

Fix $\beta>0$ and use the [coupled auxiliary field](cmn-auxiliary-circular-field-coupling.md) $Z_N(\theta)$ built from the circular $\beta$-ensemble Prüfer phases and complex Gaussian coefficients. For each $\sigma\in\{1,i,-i\}$, almost surely

$$
\sup_{N\ge 1}\left(
  \sup_{0\le\theta<2\pi}\operatorname{Re}(\sigma Z_N(\theta))
  -\max_{0\le j<2N}\operatorname{Re}(\sigma Z_N(\pi j/N))\right)<\infty.
$$

The grid consists of the angles of the $2N$-th roots of unity. The upper bound on the error is random but uniform in $N$; the statement is not a deterministic sampling inequality for $Z_N$.

## Depends on

- [Uniform approximation by the auxiliary circular field](cmn-auxiliary-circular-field-coupling.md)

## Proof depends on

- [Uniform approximation by the auxiliary circular field](cmn-auxiliary-circular-field-coupling.md)

## Expansion

State the deterministic root-of-unity polynomial bound of Lemma 4.3 and the boundary argument bound of Lemma 4.4, retaining their distinct degree, normalization, and nonvanishing hypotheses. The comparison with the reversed polynomial is the other prerequisite for the grid error.

## Sources

- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the CβE field*, Duke Math. J. 167 (2018), 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016), read in [arXiv:1607.00243v2](https://arxiv.org/abs/1607.00243v2), §4.2, Lemmas 4.3–4.4, pp. 25–27, and Proposition 4.5, p. 27.
