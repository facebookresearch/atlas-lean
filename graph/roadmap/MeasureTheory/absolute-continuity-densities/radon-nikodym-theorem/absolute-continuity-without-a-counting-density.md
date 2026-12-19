# Absolute continuity without a counting density

On the Borel sets of $\mathbb R$, let $m$ be Lebesgue measure and let $\kappa$ be counting measure: $\kappa(E)$ is the number of points of $E$ if $E$ is finite, and $+\infty$ otherwise. Then $m\ll\kappa$, but there is no nonnegative measurable $h:\mathbb R\to[0,\infty]$ such that

$$m(E)=\int_E h\,d\kappa\qquad\text{for every Borel set }E.$$

Thus null-set absolute continuity does not by itself imply the existence of a density for a reference measure that is not $\sigma$-finite.

## Depends on

- [Measurable function](../../measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Absolute continuity of a vector measure with respect to another](../../signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md): for these nonnegative measures the condition says that every $\kappa$-null Borel set is $m$-null. Only the empty set is $\kappa$-null.
- [σ-finite measure](../../measures/measures-and-countable-additivity/measures/sigma-finite.md): each set of finite counting measure is finite, so no countable collection of such sets covers the real line.
- [Lebesgue measure on the real line](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md): restrict real Lebesgue measure to the Borel sets.

## Proof depends on

- [Integral of a constant on a set](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): on the singleton $\{x\}$ the proposed mass is $h(x)\kappa(\{x\})=h(x)$. No exceptional point can be removed as counting-null.
- [Lebesgue measure of a half-open interval](../../lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure-of-a-half-open-interval.md): $m(\{x\})=0$, since the singleton is contained in $(x-\varepsilon,x]$ of length $\varepsilon$ for every $\varepsilon>0$. The singleton identity would force $h$ to vanish everywhere, contradicting $m((0,1])=1$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=345), 2nd ed., AMS Graduate Studies in Mathematics 157, Appendix A.9, Theorem A.38, (A.71), p. 332, and the counting-measure example following its proof on p. 333.
- Pinned Mathlib: [the null sets of counting measure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Count.lean#L105-L109), [singleton counting mass](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Count.lean#L123-L129) and [the setwise meaning of a density](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/WithDensity.lean#L43-L46). These are individual inputs rather than the counterexample as a whole.
