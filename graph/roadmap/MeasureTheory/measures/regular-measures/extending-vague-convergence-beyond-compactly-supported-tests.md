# Extending vague convergence beyond compactly supported tests

Let $\mu_n$ and $\mu$ be finite positive Borel measures on $\mathbb R$. Suppose $\mu_n$ converges vaguely to $\mu$: $\int h\,d\mu_n\to\int h\,d\mu$ for every continuous compactly supported $h$. If $\sup_n\mu_n(\mathbb R)<\infty$, then

$$\int f\,d\mu_n\longrightarrow\int f\,d\mu$$

for every continuous $f$ vanishing at infinity. If in addition $\mu_n(\mathbb R)\to\mu(\mathbb R)$, the same conclusion holds for **every bounded continuous** $f$. These tests may be complex-valued. Vanishing at infinity means $f(x)\to0$ as $|x|\to\infty$, not smoothness.

## Depends on

- [Borel σ-algebra](../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md): all measures are on the Borel sets of the real line.
- [Bochner integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): all test integrals are with respect to the specified finite measure.

## Proof depends on

- [Urysohn's lemma](../../../Topology/general-topology/urysohn-lemma.md): cut off between $[-R,R]$ and the complement of $(-R-1,R+1)$ by a continuous $0\le\chi_R\le1$. The product $\chi_R f$ is a compactly supported test.
- [Norm of an integral](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md): if $f$ vanishes at infinity, choose $R$ so that $\|(1-\chi_R)f\|_\infty$ is small. Each integral of this error is bounded by that norm times the total mass, uniformly in $n$.
- [Continuity from below for increasing families of sets](../measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): for finite $\mu$, the masses of $[-R,R]$ increase to the total mass. Thus $\int(1-\chi_R)\,d\mu$ can be made arbitrarily small.
- [Monotonicity of the integral of integrable functions](../../integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md): for bounded $f$ the error after cutting off is at most $\|f\|_\infty\int (1-\chi_R)\,d\mu_n$. For fixed $R$ this last integral equals $\mu_n(\mathbb R)-\int\chi_R\,d\mu_n$ and converges to the same expression for $\mu$ by the extra mass hypothesis and vague convergence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=342), 2nd ed., AMS Graduate Studies in Mathematics 157, Appendix A.8, definition (A.67), p. 328, and Lemma A.36 with proof and following example, p. 330. The source writes $C_\infty$ for continuous functions vanishing at infinity and $C_b$ for bounded continuous functions.
