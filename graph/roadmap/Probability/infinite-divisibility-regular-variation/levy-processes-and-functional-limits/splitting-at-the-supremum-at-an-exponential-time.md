# Splitting a Lévy process at its supremum at an independent exponential time

At an independent exponential time $\mathbf{e}_q$, the supremum $\overline{X}_{\mathbf{e}_q}$ of a real Lévy process is independent of its distance $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ from the supremum, and that distance has the law of $-\underline{X}_{\mathbf{e}_q}$.

Let $X = (X_t)_{t \ge 0}$ be a real-valued [Lévy process](levy-process-definition.md), write $\overline{X}_t = \sup_{0 \le s \le t} X_s$ and $\underline{X}_t = \inf_{0 \le s \le t} X_s$, and let $\mathbf{e}_q$ be an exponential random variable of rate $q > 0$, with density $q e^{-qx}$ on $(0, \infty)$. Assume that $\sigma(\mathbf{e}_q)$ is independent of $\sigma(X_t : t \ge 0)$. Then:

1. $\overline{X}_{\mathbf{e}_q}$ and $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ are independent;
2. $\overline{X}_{\mathbf{e}_q} - X_{\mathbf{e}_q}$ has the same law as $-\underline{X}_{\mathbf{e}_q}$.

## Depends on

- [Lévy process and characteristic exponent](levy-process-definition.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md)
- [Exponential Law](../../stochastic-processes/coalescence-and-consensus-limit-laws/exponential-law.md)

## Proof depends on

- [Characteristic functions determine finite measures](../../characteristic-functions/characteristic-functions-of-finite-measures/inversion-formula/char-fun-determines-finite-measures.md): item 1, identification of the product law
- [Duality of a Lévy process under time reversal](duality-of-levy-processes-under-time-reversal.md): item 2, fixed-time duality for $-X$
- [Law of a Lévy process started at $x$](../../foundations/laws-of-random-variables-and-identical-distribut/levy-process-law.md)
- [Evaluation events are measurable](../../stochastic-calculus/markov-properties-and-paths-of-brownian-motion/markov-property-of-processes-with-independent-in/measurable-set-pi-eval-preimage.md)
- [Joint law of a finite independent family of random variables](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Product integral as an iterated integral](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md): mixing over the independent horizon

## Expansion

For item 1, Sato's route still needs the joint transforms of the maximum and the signed remainder (terminal value minus maximum) for a random walk at an independent geometric time, allowing repeated maxima, and for a compound Poisson process at an independent exponential time. The passage to a general Lévy process also needs convergence of the joint transform and of both factors with weight $e^{-qt}/t$, including control near $t=0$.

## Sources

- A. Kuznetsov, *Wiener–Hopf factorization and distribution of extrema for a family of Lévy processes*, Ann. Appl. Probab. 20 (2010), 1801–1830, [DOI](https://doi.org/10.1214/09-AAP673), read in arXiv:1011.1790v1, Section 1, p. 2 (p. 1802 of the journal), which states both items with $S_\tau$ for $\overline{X}_{\mathbf{e}_q}$ and $I_\tau$ for $\underline{X}_{\mathbf{e}_q}$, citing the monographs of Bertoin, Doney, Kyprianou and Sato.
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization", p. 14, for the splitting at the infimum of a general Lévy process: $X_{\mathbf{e}_q} - \underline{X}_{\mathbf{e}_q}$ and $-\underline{X}_{\mathbf{e}_q}$ are independent.
- K. Sato, [*Lévy Processes and Infinitely Divisible Distributions*](https://www.cmat.edu.uy/~mordecki/digital-library/Sato_LevyProcessesInfinitelyDivisibleDistributions_1999.pdf), Cambridge Studies in Advanced Mathematics 68, Cambridge University Press (1999), Chapter 9, Theorem 45.7, p. 341, (45.22), for the joint transform of the supremum and the signed remainder; Corollary 45.8 and Remark 45.9, pp. 341–342, for the marginal and fixed-time identities. Theorem 45.5, (45.9), and Lemma 45.6, (45.16), give the compound Poisson and discrete joint transforms; Lemma 45.12 and the proof of Theorem 45.7, pp. 343–345, give the approximation.
- Further reading carried from the retired node: J. Bertoin, [*Lévy Processes*](https://www.cambridge.org/9780521646321), Cambridge Tracts in Mathematics 121, Cambridge University Press (1996), Chapter VI, §2, Theorem 5, pp. 165–167.
