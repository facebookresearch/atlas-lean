# Left-point sums against an Itô integral

Let $B$ be a real Brownian motion on a filtered probability space
$(\Omega,\mathcal F,(\mathcal F_t)_{t\ge0},\mathbb P)$. Assume $B$ is adapted and $B_t-B_s$ is
independent of $\mathcal F_s$ for $0\le s\le t$. Fix $0<a<\infty$. Let $H$ be a real progressively
measurable process with $\mathbb E\int_0^a H_r^2\,dr<\infty$, and let $G$ be a real adapted process
with continuous paths and $|G_s(\omega)|\le C$ for some finite constant $C$ and all $s\ge0$, $\omega\in\Omega$.
For $0\le t\le a$ define the $L^2$ Itô integrals

$$
I_t=\int_0^t H_r\,dB_r,\qquad J_t=\int_0^t G_rH_r\,dB_r.
$$

Let $\pi_n$ be deterministic partitions of $[0,\infty)$, each given by a strictly increasing sequence
starting at zero and tending to infinity. Write $s^+$ for the point after $s$ in $\pi_n$.
If $\sup_{s\in\pi_n}(s^+-s)\to0$ as $n\to\infty$, then

$$
\lim_{n\to\infty}\sup_{0\le t\le a}\mathbb E\left[
\left|\sum_{s\in\pi_n,\ s<t}G_s\bigl(I_{\min\{s^+,t\}}-I_s\bigr)-J_t\right|^2\right]=0.
$$

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Itô integral process](../it-integral/ito-integral-2.md)

## Proof depends on

- [Density of elementary integrands](../it-integral/is-ito-approximable-of-is-progressive.md)
- [Itô integral agrees with the elementary integral on elementary integrands](../it-integral/ito-integral-to-process-ae-eq.md)
- [Difference isometry](../it-integral/ito-integral-isometry-sub.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- A. Eberle, [*Introduction to Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/IntroStoAn1516/IntroStochAnalysis2015.pdf), University of Bonn lecture notes, February 23, 2016, §8.1, (8.1.3) and the first step of the proof of Theorem 8.1(1), pp. 249–250. The step on p. 250 takes $H$ in $L^2_a([0,a))$ and $G$ bounded, left-continuous and adapted; here $H$ is progressive and $G$ is continuous. See §5.1, pp. 154 and 159 (partitions and martingale norm), and §5.2, pp. 171–172 (integrand space and Theorem 5.9).
