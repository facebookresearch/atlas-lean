# Infinite divisibility and Lévy measures of the extrema at an exponential time

Let $X=(X_t)_{t\ge 0}$ be a real Lévy process starting at zero, with càdlàg paths.
Let $T$ have density $q e^{-qt}$ on $t>0$, where $q>0$, and suppose $\sigma(T)$ is
independent of $\sigma(X_t:t\ge 0)$. Put $M=\sup_{0\le t\le T} X_t$ and
$m=\inf_{0\le t\le T} X_t$.

Kuznetsov (§1) records that the laws of $M$ and $m$ are infinitely divisible.
The restrictions of Sato's time mixture (45.4) to the two open half-lines give
their respective Lévy measures
$\nu_q^+$ and $\nu_q^-$: for each Borel set $B\subseteq\mathbb R$,

$$
\nu_q^\pm(B)=\int_0^\infty\frac{e^{-qt}}{t}\,
\mathbb P(X_t\in B,\ \pm X_t>0)\,dt,
\qquad
\int_{\mathbb R}\min(1,|x|)\,\nu_q^\pm(dx)<\infty.
$$

The law of $-m$ is also infinitely divisible, with Lévy measure
$B\mapsto\nu_q^-(-B)$, where $-B=\{-x:x\in B\}$. The open half-lines in the
formula exclude any atom of $X_t$ at zero.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Exponential law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Independent random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md): independence of $T$ and the path of $X$, through the σ-fields they generate
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Law of a random element](../../foundations/probability-measures/probability-measure-map.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Weighted Riemann sums for the laws of a Lévy process](weighted-riemann-sums-for-levy-laws.md)
- [Fristedt–Spitzer formulas for Lévy extrema at an exponential time](fristedt-spitzer-transforms-at-an-exponential-time.md)
- [Tonelli's theorem for a measure and a kernel](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/lintegral-comp-prod.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)
- [Lévy–Khintchin representation on the real line](../levy-khintchin.md)
- [Uniqueness of the Lévy–Khintchin triple](../uniqueness-of-the-levy-khintchin-triple.md)
- [Sample-path variation of Lévy processes](variation-and-activity-classification-of-levy-paths.md): the drift formula for truncation at $|x|\le 1$

## Sources

- K. Sato, [*Lévy Processes and Infinitely Divisible Distributions*](https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf), Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9, Theorem 45.2(ii), p. 334, (45.2)–(45.3), for the two integral representations; their Lévy measures are the two open-half-line restrictions of the time mixture in (45.4). Theorem 45.7 and Corollary 45.8, p. 341, with (45.7)–(45.8), for identification of the factors with the extrema. Lemma 45.6, p. 337, (45.16), contains the discrete transforms; the proof of Theorem 45.7, pp. 344–345, gives the compound Poisson passage and the weighted convergence.
- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), [arXiv:1011.1790v1](https://arxiv.org/abs/1011.1790v1), §1, p. 2 (journal p. 1802), for infinite divisibility of the two extrema.
