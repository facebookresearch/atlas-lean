# Tightness of the centered maximum of the CUE and circular beta-ensemble characteristic polynomial

Fix $\beta>0$. For each integer $N\ge 2$, let $\lambda_1,\ldots,\lambda_N$ have the [circular $\beta$-ensemble](circular-beta-ensemble-and-prufer-phases.md) law on the unit circle $\mathbb U=\{z\in\mathbb C:|z|=1\}$, and set

$$
X_N(z)=\prod_{j=1}^N(1-\lambda_j z),\qquad \mathbb U'_N=\{z\in\mathbb U:X_N(z)\ne 0\}.
$$

On $\mathbb U'_N$, take $\log X_N(z)=\sum_j\log(1-\lambda_j z)$, with each logarithm the radial boundary value of the branch normalized to vanish at $z=0$. In particular, its real part is $\log|X_N(z)|$. For each $\sigma\in\{1,i,-i\}$, the family of real random variables

$$
\left(\sqrt{\frac\beta2}\,\sup_{z\in\mathbb U'_N}\operatorname{Re}\bigl(\sigma\log X_N(z)\bigr)-\log N+\frac34\log\log N\right)_{N\ge 2}
$$

has [tight laws on the real line](../../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md). The three choices of $\sigma$ give the real maximum and the suprema of the two signs of the imaginary part. At $\beta=2$ the eigenvalues are those of a Haar unitary matrix, and the real maximum is the maximum of $\log|\det(I-e^{-i\theta}U_N)|$ over the circle with the zeros omitted.

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)
- [Tightness on the real line](../../../../convergence-of-measures/tightness-of-probability-measures/is-tight-family-real.md)

## Proof depends on

- [Tight transfer after the last Verblunsky coefficient](cmn-last-verblunsky-coefficient-transfer.md)
- [Uniform approximation by the auxiliary circular field](cmn-auxiliary-circular-field-coupling.md)
- [Upper tightness bound for the auxiliary circular maximum](cmn-auxiliary-circular-maximum-upper-bound.md)
- [Lower tightness bound for the auxiliary circular maximum](cmn-auxiliary-circular-maximum-lower-bound.md)

## Remarks

For the original prediction, see the [Fyodorov–Hiary–Keating maximum conjecture](fyodorov-hiary-keating-maximum-conjecture.md). For the later distributional limit, see [Paquette–Zeitouni convergence in law of the CUE and CbetaE maximum](cbe-characteristic-polynomial-maximum-limit-law.md).

Related pages are the [Fisher–Hartwig asymptotics for CUE moments](fisher-hartwig-toeplitz-asymptotics-for-cue-moments.md) and the [Bramson–Aïdékon branching-random-walk maximum](bramson-aidekon-maximum-of-branching-random-walk.md).

## Sources

- R. Chhaibi, T. Madaule, and J. Najnudel, *On the maximum of the CβE field*, Duke Math. J. 167 (2018), no. 12, 2243–2345, [DOI](https://doi.org/10.1215/00127094-2018-0016). In the [authors' version, arXiv:1607.00243v2](https://arxiv.org/abs/1607.00243v2), §1, equations (1.1)–(1.2), p. 2 (ensemble, polynomial, and logarithm), and Theorem 1.2, p. 7 (tightness for the three projections). The centering follows the abstract, p. 1, and Propositions 3.1, 4.1, and 5.1, pp. 18, 24, and 32.
- E. Paquette and O. Zeitouni, *The maximum of the CUE field*, Int. Math. Res. Not. IMRN 2018 (2018), no. 16, 5028–5119, [DOI](https://doi.org/10.1093/imrn/rnx033). The [authors' version, arXiv:1602.08875v2](https://arxiv.org/abs/1602.08875v2), §1, Theorem 1.2 and the paragraph following it, p. 2, gives the earlier second-order CUE result and credits Chhaibi–Madaule–Najnudel for tightness.
- L.-P. Arguin, D. Belius, and P. Bourgade, *Maximum of the characteristic polynomial of random unitary matrices*, Comm. Math. Phys. 349 (2017), no. 2, 703–751, [DOI](https://doi.org/10.1007/s00220-016-2740-6). The [authors' copy](https://math.nyu.edu/~bourgade/papers/ABB.pdf), §1, Theorem 1.2, p. 2, gives the earlier leading-order CUE result; Conjecture 1.1 gives the predicted centering.
