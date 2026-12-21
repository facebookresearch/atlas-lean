# Palm inversion formula and Neveu's exchange formula

Stationary quantities can be recovered from the Palm distribution by averaging over a typical interpoint interval, and Palm expectations of two jointly stationary point processes are linked by Neveu's exchange formula.

**Theorem (Palm inversion and exchange formulas).** Let $(\Omega,\mathcal F,\Pr)$ carry a measurable flow $(\theta_t)_{t\in\mathbb R}$ preserving $\Pr$, and let $N$ be a simple point process on $\mathbb R$ compatible with the flow ($N\circ\theta_t=N(\cdot+t)$), with finite positive intensity $\lambda=\mathbb E N((0,1])$ and with $N(\mathbb R)>0$ almost surely; by stationarity $N$ then has infinitely many points in both directions almost surely. Index its points as $\cdots<T_0\le0<T_1<\cdots$ and let $\Pr^0$ be its Palm probability, $\Pr^0(A)=\lambda^{-1}\mathbb E\sum_{T_n\in(0,1]}\mathbf 1_A\circ\theta_{T_n}$. Then for every measurable $f:\Omega\to[0,\infty]$,

$$\mathbb E[f]=\lambda\,\mathbb E^0\Bigl[\int_0^{T_1}f\circ\theta_t\,dt\Bigr]\qquad(\text{Palm inversion}).$$

If $N'$ is another compatible simple point process with finite positive intensity $\lambda'$, points $T'_n$ and Palm probability $\Pr'^0$, then for every measurable $f\ge0$,

$$\lambda\,\mathbb E^0\Bigl[\sum_{n:\,0\le T'_n<T_1}f\circ\theta_{T'_n}\Bigr]=\lambda'\,\mathbb E'^0[f]\qquad(\text{Neveu's exchange formula}).$$

## Expansion

- Define compatible simple point processes, stationary marks and Palm
  probabilities on a flow. Establish two-sided unboundedness for the
  nonempty process and specify the point indexing on nonempty paths.
- State and prove the refined Campbell theorem and the inversion formula,
  including measurability of the integral over the next interval.
- The exchange formula follows from the
  [window balance](weight-balance-for-successive-point-intervals.md),
  including paths on which $N'$ is empty.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Measure Preserving Flow](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/von-neumann-mean-ergodic-theorem/measure-preserving-flow.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Counting measure of a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)

## Proof depends on

- [Balance of weights assigned to successive point intervals](weight-balance-for-successive-point-intervals.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)

## Related topics

- [Renewal processes](../renewal-processes/renewal-processes.md)
- [Slivnyak's theorem on Palm distributions of Poisson processes](slivnyak-palm-distribution-of-poisson-process.md)
- [Little's law](../../queueing-theory/littles-law/littles-law.md)

## Sources

- F. Baccelli and P. Bremaud, Elements of Queueing Theory: Palm Martingale Calculus and Stochastic Recurrences, 2nd ed., Springer (2003), Chapter 1, Sections 1.2-1.3, <https://doi.org/10.1007/978-3-662-11657-9> (not read; unverified).
- J. Neveu, Processus ponctuels, Ecole d'Ete de Probabilites de Saint-Flour VI-1976, Lecture Notes in Mathematics 598, Springer (1977), 249-445, <https://doi.org/10.1007/BFb0097494> (not read; unverified).
