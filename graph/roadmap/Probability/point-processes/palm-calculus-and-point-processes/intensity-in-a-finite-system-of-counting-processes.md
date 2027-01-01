# Intensity in a finite system of counting processes

Let $R=(R_1,\ldots,R_m)$, $m\ge 1$, be a finite family of counting processes adapted to a filtration $(\mathcal F_t)_{t\ge 0}$ on a probability space. Each count starts at zero and its paths are constant between jumps of size one, counting an event at its time of occurrence. Write $\tau_k$ for the time of the $k$th jump of the vector $R$, with $\tau_k=\infty$ if there are fewer than $k$ jumps. The stopping times refer to the whole system, not just to the coordinate under consideration.

For $1\le i\le m$, a nonnegative adapted process $\lambda_i$ is an **intensity of $R_i$ relative to this filtration** if, for every integer $k\ge 1$, the process

$$
M_{i,k}(t)=R_i(t\wedge\tau_k)-\int_0^{t\wedge\tau_k}\lambda_i(s)\,ds,\qquad t\ge 0,
$$

is an $(\mathcal F_t)$-martingale. Here $t\wedge\tau_k$ means the smaller time, the integral is with respect to Lebesgue measure in time, and the martingale condition requires integrable values at every finite time.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

None.

## Sources

- D. F. Anderson and T. G. Kurtz, [*Continuous time Markov chain models for chemical reaction networks*](https://people.math.wisc.edu/~dfanderson/papers/SURVEY_AndKurtz.pdf), authors’ copy, Chapter 1, §1, paragraph following (1.2) for counting paths; §2.3, paragraph after (2.7) for the system jump times and the paragraph immediately before Lemma 1.4 for the intensity definition.
