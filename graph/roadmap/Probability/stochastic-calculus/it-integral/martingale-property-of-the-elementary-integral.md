# The elementary stochastic integral against a continuous martingale is a continuous martingale

Let $(\Omega, \mathcal A, P)$ be a [probability space](../../foundations/probability-measures/is-probability-measure.md) with a [filtration](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) $(\mathcal F_t)_{t \ge 0}$, and let $M = (M_t)_{t \ge 0}$ be a real-valued [martingale](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md) with respect to $(\mathcal F_t)$ and $P$ whose paths $t \mapsto M_t(\omega)$ are continuous. Let $H$ be an [elementary integrand](elementary-integrand.md) for $(\mathcal F_t)$ whose times are strictly increasing, $0 \le t_0 < t_1 < \dots < t_n$ with $n \ge 1$, and whose coefficients $A_0, \dots, A_{n-1}$ are bounded random variables with each $A_i$ measurable with respect to $\mathcal F_{t_i}$, so that $H$ represents the process $\sum_{i=0}^{n-1} A_i \mathbf 1_{(t_i, t_{i+1}]}$. Let

$$(H \bullet M)_t = \int_0^t H_s \, dM_s = \sum_{i=0}^{n-1} A_i \bigl(M_{t_{i+1} \wedge t} - M_{t_i \wedge t}\bigr), \qquad t \ge 0,$$

be its [elementary Itô integral](ito-integral.md) against $M$. Then $H \bullet M$ is a martingale with respect to $(\mathcal F_t)$ and $P$ with continuous paths: each $(H \bullet M)_t$ is $\mathcal F_t$-measurable and integrable, each path $t \mapsto (H \bullet M)_t(\omega)$ is continuous, and

$$E\bigl[(H \bullet M)_t \mid \mathcal F_s\bigr] = (H \bullet M)_s \quad \text{almost surely, for all } 0 \le s \le t .$$

## Remarks

The source's claims beyond the statement above. The source defines $(H \bullet M)_t$ for $t \in [0, \infty]$ (Definition 3.4, p. 31), and its Lemma 3.5 gives the martingale property up to time $t = \infty$ (p. 32). Just before the lemma it notes that the map $(H, M) \mapsto H \bullet M$ is bilinear (p. 32).

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)
- [Elementary integrand](elementary-integrand.md)
- [Itô integral of an elementary integrand](ito-integral.md)

## Proof depends on

- [Filtration sampled on a finite schedule](../../martingales/finite-schedule-filtration.md)
- [Discrete stochastic integrals of bounded integrands are martingales](../../nonparametric-survival/survival-regression-and-large-sample-theory/counting-processes-and-compensators/part-05/martingale-stochastic-integral-of-bdd.md)
- [Taking out what is known](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Conditional expectation of a difference](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-sub.md)
- [Conditional expectation of a function measurable for the conditioning σ-algebra](../../foundations/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-of-strongly-measurable.md)
- [Tower property of conditional expectation](../../foundations/conditional-expectation/tower-property/tower-property.md)
- [Every term of a martingale is integrable](../../martingales/martingales-submartingales-and-supermartingales/martingale-integrable.md)
- [The sum of two integrable functions is integrable](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-add.md)
- [Integrability of a constant left multiple](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-const-mul.md)
- [Integrability of a finite pointwise sum](../../../MeasureTheory/integration/integrability-of-sums-and-constant-multiples/integrable-finset-sum.md)
- [Hölder's inequality with an essentially bounded factor](../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/e-lp-norm-le-e-lp-norm-mul-e-lp-norm-top.md)

## Sources

- A. Eberle, *Introduction to Stochastic Analysis*, lecture notes, University of Bonn, version of July 14, 2025, <https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay> (file `IntroStochAnalysis2025.pdf`), Section 3.2, Definition 3.4 (p. 31) and Lemma 3.5 with its proof (p. 32).
