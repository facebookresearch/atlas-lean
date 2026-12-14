# Optional stopping at bounded stopping times for right-continuous martingales

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$ be a filtered probability space, so that $\mathcal F_s\subseteq\mathcal F_t\subseteq\mathcal F$ for $0\le s\le t$. Let $M=(M_t)_{t\ge0}$ be a real martingale: each $M_t$ is $\mathcal F_t$-measurable and integrable, and $\mathbb E[M_t\mid\mathcal F_s]=M_s$ almost surely for $0\le s\le t$. Suppose that every path $t\mapsto M_t(\omega)$ is right-continuous. Let $\sigma$ and $\tau$ be stopping times, maps $\Omega\to[0,\infty]$ with $\{\sigma\le t\}\in\mathcal F_t$ and $\{\tau\le t\}\in\mathcal F_t$ for every $t\ge0$, and suppose that there is a real number $a$ with $\sigma(\omega)\le\tau(\omega)\le a$ for every $\omega\in\Omega$. Write $M_\sigma(\omega)=M_{\sigma(\omega)}(\omega)$ and $M_\tau(\omega)=M_{\tau(\omega)}(\omega)$, and let

$$\mathcal F_\sigma=\bigl\{A\in\mathcal F:A\cap\{\sigma\le t\}\in\mathcal F_t\text{ for every }t\ge0\bigr\}.$$

Then $M_\sigma$ and $M_\tau$ are integrable, and

$$M_\sigma=\mathbb E\bigl[M_\tau\bigm|\mathcal F_\sigma\bigr]\quad\text{almost surely}.$$

Only right-continuity of the paths is assumed, and no condition is put on the filtration; when every path is continuous, [Optional stopping theorem in continuous time](../optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md) states the same identity. The bound $\tau\le a$ takes the place of uniform integrability: the martingale $(M_{t\wedge a})_{t\ge0}$ is closed by $M_a$.

## Depends on

- [Filtrations and stopping times](filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional optional stopping with UI of the stopped process](../optional-stopping-theorem/stopped-value-at-top-ae-eq-cond-exp-stop.md)
- [Equivalent conditions for uniform integrability of a martingale](../martingale-convergence-theorems/uniform-integrable-tfae-2.md)
- [Backwards martingales are uniformly integrable](../backwards-martingales-and-l-vy-s-downward-theore/uniform-integrable.md)
- [Uniform integrability](../uniform-integrability/uniform-integrability.md)
- [Convergence in probability via subsequential a.s. convergence](../../convergence-of-measures/convergence-in-probability/convergence-in-probability-iff-subsequen.md)
- [Convergence in measure in the textbook ε-formulation](../../convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md)
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md)
- [Uniform integrability equivalences](../../../MeasureTheory/integration/scheff-s-lemma/uniform-integrable-tfae-of-tendsto-in-me.md)

## Sources

- A. Etheridge, *Continuous martingales and stochastic calculus*, lecture notes, University of Oxford, version dated March 11, 2018, <https://www.stats.ox.ac.uk/~etheridg/ctsmartingales.pdf>, Corollary 5.21 and its proof, with Theorem 5.20 and its proof, Definitions 4.1, 4.4, 4.6 and 5.1, and the standing assumption at the start of Section 5.
