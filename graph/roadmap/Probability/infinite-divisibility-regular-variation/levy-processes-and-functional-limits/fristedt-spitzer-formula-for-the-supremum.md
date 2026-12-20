# Fristedt–Spitzer formulas for the supremum and infimum at an independent exponential time

Let $X = (X_t)_{t \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md). Write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$. Let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$, with density $q e^{-qx}$ on $(0,\infty)$. Assume that $\sigma(\mathbf{e}_q)$ is independent of $\sigma(X_t : t \ge 0)$. Both $\overline{X}_{\mathbf{e}_q}$ and $-\underline{X}_{\mathbf{e}_q}$ are [infinitely divisible](../infinitely-divisible-distributions/is-infinitely-divisible.md). For any $\xi\in\mathbb R$, let $\Phi_q^+(\xi) = \mathbb E[e^{i\xi\overline{X}_{\mathbf{e}_q}}]$ and $\Phi_q^-(\xi) = \mathbb E[e^{i\xi\underline{X}_{\mathbf{e}_q}}]$ be the [characteristic functions](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md) of the supremum and the signed infimum, respectively. Then

$$
\Phi_q^+(\xi) = \exp\left(\int_0^\infty t^{-1} e^{-qt}\, \mathbb E\bigl[(e^{i \xi X_t} - 1)\mathbf{1}_{\{X_t > 0\}}\bigr] \,dt\right)
$$

and

$$
\Phi_q^-(\xi) = \exp\left(\int_0^\infty t^{-1} e^{-qt}\, \mathbb E\bigl[(e^{i \xi X_t} - 1)\mathbf{1}_{\{X_t < 0\}}\bigr] \,dt\right).
$$

## Depends on

- [Infinitely divisible measures](../infinitely-divisible-distributions/is-infinitely-divisible.md)
- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Characteristic function of a measure](../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Exponential Law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)
- [Measurable characteristic function as a bounded function](../../../MeasureTheory/measurable-spaces/pointwise-bounded-measurable-functions-and-unifo/indicator.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Spitzer's combinatorial identity for random-walk maxima](../../random-walks/fluctuations-and-first-passage/first-passage-and-arcsine-universality/fluctuation-theory-and-sparre-andersen/spitzer-baxter-combinatorial-identity.md)
- [Multivariate Lévy–Khintchine representation and uniqueness of the generating triplet](levy-khintchine-uniqueness-and-multivariate.md)

## Expansion

The discrete route still needs the extrema transforms for a random walk observed at an independent geometric time, with both sign conventions; convergence of the extrema on dyadic grids stopped at the independent exponential horizon; and convergence of the weighted transform sums. The last step needs bounds uniform in the grid spacing at both ends of the time interval, including the small-time contribution with weight $t^{-1}$. The infinite-divisibility step needs the Lévy-measure integrability of the two restricted time mixtures. Sato's compound Poisson route, Theorem 45.7, gives a different approximation with the corresponding weighted-integral convergence in (45.29) and its proof.

## Sources

- K. Sato, [*Lévy Processes and Infinitely Divisible Distributions*](https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf), Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9, Theorem 45.2(ii), p. 334, (45.2)–(45.3), for the two integral representations; their Lévy measures are the two open-half-line restrictions of the time mixture in (45.4). Theorem 45.7 and Corollary 45.8, p. 341, with (45.7)–(45.8), for identification of the factors with the extrema. Lemma 45.6, p. 337, (45.16), contains the discrete transforms; the proof of Theorem 45.7, pp. 344–345, gives the compound Poisson passage and the weighted convergence.
- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), [arXiv:1011.1790v1](https://arxiv.org/abs/1011.1790v1), §1, p. 2 (journal p. 1802), for infinite divisibility of the two extrema.
- Further reading carried from the retired node: J. Bertoin, [*Lévy Processes*](https://www.cambridge.org/9780521646321), Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), Chapter VI, §2, Theorem 5, pp. 165–167.
