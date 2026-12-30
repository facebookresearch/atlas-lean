# Weak convergence by successive approximation

For positive integers $n$ and $k$, let $X_n$ and $Y_{n,k}$ be real random variables on a
probability space with probability measure $P$. Let $Y_k$ and $Y$ be real random variables.
Write $\Rightarrow$ for convergence in distribution. Suppose that

- for each fixed $k$, $Y_{n,k} \Rightarrow Y_k$ as $n \to \infty$;
- $Y_k \Rightarrow Y$ as $k \to \infty$; and
- for every $\varepsilon > 0$,

    $$
    \lim_{k\to\infty}\limsup_{n\to\infty}
    P\bigl(|X_n-Y_{n,k}|>\varepsilon\bigr)=0.
    $$

Then $X_n \Rightarrow Y$ as $n \to \infty$.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Law of a random element](../../../foundations/probability-measures/probability-measure-map.md)
- [Convergence in distribution through bounded continuous functions](../../../convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Characteristic function of a random variable](../../../characteristic-functions/characteristic-functions-of-finite-measures/characteristic-function/characteristic-function-random-variable.md)
- [Characteristic functions detect a specified weak limit](../../../characteristic-functions/testing-weak-convergence-against-a-known-charact/characteristic-functions-detect-a-specified-weak.md)

## Sources

- Karl Gregory, *Preliminary Asymptotic Results under $m$-Dependence*, STAT 720, Time Series Analysis, University of South Carolina, Spring 2019, Lecture 3, [p. 3, proposition above the proof of (ii)](https://people.stat.sc.edu/gregorkb/STAT_720_sp_2019/STAT_720_sp_2019_Lec_03.pdf#page=3).
