# Extending vague convergence beyond compactly supported tests

Let $\mu_n$ and $\mu$ be finite positive Borel measures on $\mathbb R$. Suppose $\mu_n$ converges vaguely to $\mu$: $\int h\,d\mu_n\to\int h\,d\mu$ for every continuous $h:\mathbb R\to\mathbb C$ of compact support (the closure of its nonzero set is compact). If $\sup_n\mu_n(\mathbb R)<\infty$, then

$$\int f\,d\mu_n\longrightarrow\int f\,d\mu$$

for every continuous $f$ vanishing at infinity. If in addition $\mu_n(\mathbb R)\to\mu(\mathbb R)$, the same conclusion holds for **every bounded continuous** $f$. Here $f:\mathbb R\to\mathbb C$, and vanishing at infinity means $f(x)\to0$ as $|x|\to\infty$.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): all measures are on the Borel sets of the real line.
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): all test integrals are with respect to the specified finite measure.
- [Measure](../measures-and-countable-additivity/measures/measure.md): these are nonnegative measures; finiteness means that their total mass on the real line is finite. The zero measure is allowed.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md) and [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md): all three test classes consist of continuous functions; only the starting class requires compact support.

## Proof depends on

- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md): cut off between $[-R,R]$ and the complement of $(-R-1,R+1)$ by a continuous $0\le\chi_R\le1$. The product $\chi_R f$ is a compactly supported test.
- [Norm of an integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): if $f$ vanishes at infinity, choose $R$ so that $\|(1-\chi_R)f\|_\infty$ is small. Each integral of this error is bounded by that norm times the total mass, uniformly in $n$.
- [Continuity from below for increasing families of sets](../measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): for finite $\mu$, the masses of $[-R,R]$ increase to the total mass. Thus $\int(1-\chi_R)\,d\mu$ can be made arbitrarily small.
- [Monotonicity of the integral of integrable functions](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for bounded $f$ the error after cutting off is at most $\|f\|_\infty\int (1-\chi_R)\,d\mu_n$. For fixed $R$ this last integral equals $\mu_n(\mathbb R)-\int\chi_R\,d\mu_n$ and converges to the same expression for $\mu$ by the extra mass hypothesis and vague convergence.
- [Integral of a constant](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-const.md) and [Additivity of the integral of integrable functions](../../integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md): split $1=\chi_R+(1-\chi_R)$ and $f=\chi_R f+(1-\chi_R)f$. All the terms are bounded continuous functions and hence integrable against each finite measure. Vague convergence applies to $\chi_R$ and $\chi_R f$, not to $1-\chi_R$ itself.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=342), 2nd ed., AMS Graduate Studies in Mathematics 157, Appendix A.8, definition (A.67), p. 328, and Lemma A.36 with proof and following example, p. 330. The source writes $C_\infty$ for continuous functions vanishing at infinity and $C_b$ for bounded continuous functions. The two test-class conclusions are proved in Lemma A.36. Problem A.32 separately poses the bounded-continuous conclusion under convergence of finite total masses. The continuous-cutoff mass subtraction in the proof inputs verifies the tail step without assuming convergence of the mass of an arbitrary sharp interval.
