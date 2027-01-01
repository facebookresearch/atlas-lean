# Exponential compensation for a continuous deterministic counting clock

Let $(\Omega,\mathcal F,(\mathcal F_t)_{t\ge 0},\Pr)$ be a filtered probability space.
Let $N$ be an adapted counting process with $N_0=0$. Its paths are right-continuous and
nondecreasing with values in $\{0,1,2,\ldots\}$. Every jump has size one.

Let $\Lambda:[0,\infty)\to[0,\infty)$ be deterministic, continuous and nondecreasing,
with $\Lambda(0)=0$. It may have flat intervals or be singular continuous. Suppose that
$M_t=N_t-\Lambda(t)$ is a martingale for $(\mathcal F_t)$.

For every $u\in\mathbb R$ and every finite $T\ge 0$, the process

$$
Z_t=\exp\!\bigl(iuN_t-(e^{iu}-1)\Lambda(t)\bigr),\qquad 0\le t\le T,
$$

is a complex martingale for the same filtration. Here $i^2=-1$. In particular, $Z_t$ is
integrable and $\mathbb E[Z_t\mid\mathcal F_s]=Z_s$ almost surely for $0\le s\le t\le T$,
with conditional expectation taken on real and imaginary parts.

## Depends on

- [Filtrations and adapted processes](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md)
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Addition law](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md), [modulus](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/modulus-of-the-complex-exponential.md) and [derivative](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md) of the complex exponential
- [Stieltjes measure of a nondecreasing right-continuous function](../../../MeasureTheory/measures/regular-measures/the-measure-associated-to-a-stieltjes-function/the-borel-measure-induced-by-a-monotone-right-co.md)
- [Strict left limits of càdlàg functions](../../convergence-of-measures/skorokhod-space/cadlag-strict-left-limit.md)
- [Taking out what is known](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md) for each real component
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Uniqueness of conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

The exponential martingale for a continuous deterministic clock is derived here. The following
references are cited only for context on counting processes and compensators.

- S. Watanabe, *On discontinuous additive functionals and Lévy measures of a Markov process*, Japanese Journal of Mathematics 34 (1964), [pp. 53–70](https://www.jstage.jst.go.jp/article/jjm1924/34/0/34_0_53/_article/-char/en) (not read; unverified).
- P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer (1981), Chapter II (not read; unverified).
