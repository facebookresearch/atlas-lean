# The coefficient-tail test in one variable

Let $R$ be a normed ring, $c\in\mathbb R$, and $f=\sum_{n\ge0}a_nX^n$ a formal power series. Then $f$ is restricted at $c$ if and only if the real sequence $\bigl(\lVert a_n\rVert c^n\bigr)_{n\ge0}$ tends to zero as $n\to\infty$. Equivalently, for every $\varepsilon>0$ there is $N$ such that $|\lVert a_n\rVert c^n|<\varepsilon$ for every $n\ge N$. Here [restrictedness](weighted-decay.md) at $c$ means that for each $\varepsilon>0$, only finitely many $n$ satisfy $|\lVert a_n\rVert c^n|\ge\varepsilon$.

For the coefficient condition, see [Restrictedness as decay outside finite sets of monomials](weighted-decay.md).

## Sources

- Robert L. Benedetto, [*Non-Archimedean Dynamics in Dimension One: Lecture Notes*](https://swc-math.github.io/aws/2010/2010BenedettoNotes-09Mar.pdf), 2010 Arizona Winter School, March 9 version, Definition 3.7 and the paragraph following it, p. 16, for the coefficient limit on a rational closed disk in the complete valued-field setting. The pinned result uses the usual sequence limit for any real weight and any normed ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.isRestricted_iff'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Restricted.lean#L44 "PowerSeries.isRestricted_iff'").
