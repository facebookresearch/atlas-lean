# Martingale transfer by a density process

Let $0<T<\infty$ and let $(\mathcal F_t)_{0\le t\le T}$ be a filtration on a measurable space $(\Omega,\mathcal A)$. Let $P$ and $Q$ be probability measures on this space with the same null sets on $\mathcal F_T$. For $0\le t\le T$, let $Z_t$ be the density of $Q$ relative to $P$ on $\mathcal F_t$: it is nonnegative and $\mathcal F_t$-measurable, and

$$
Q(A)=\int_A Z_t\,dP\qquad(A\in\mathcal F_t).
$$

Thus $Z_t=\mathbb E_P[Z_T\mid\mathcal F_t]$ and $Z_t>0$ almost surely at each time. Use right-continuous versions of the density processes in both directions, $Z$ and its reciprocal.

For every real-valued, adapted process $M$ with right-continuous paths on $[0,T]$,

$$
M\text{ is a }Q\text{-martingale}\quad\Longleftrightarrow\quad
(Z_t M_t)_{0\le t\le T}\text{ is a }P\text{-martingale},
$$

both with respect to $(\mathcal F_t)$.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Martingales indexed by a preordered set](../../martingales/martingales-submartingales-and-supermartingales/martingale-indexed-by-a-preorder.md): use the real-valued case on $[0,T]$.
- [Conditional expectation given a σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): the density at each time is the conditional expectation of the terminal density.

## Proof depends on

- [Integrating against a measure with a density](../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): apply the identity on $\mathcal F_t$ to absolute values and to the positive and negative parts restricted to an earlier event.
- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md)
- [Uniqueness of the conditional expectation](../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Sources

- Andreas Eberle, [*Introduction to Stochastic Analysis*](https://uni-bonn.sciebo.de/s/kzTUFff5FrWGAay/download?path=%2F&files=IntroStochAnalysis2025.pdf), University of Bonn lecture notes, version of July 14, 2025, §7.3, Lemma 7.11(2)(i) and the preceding density conventions, pp. 132–133. Here $P$ denotes the reference measure and $Q$ the new one, reversing the letters in the notes.
