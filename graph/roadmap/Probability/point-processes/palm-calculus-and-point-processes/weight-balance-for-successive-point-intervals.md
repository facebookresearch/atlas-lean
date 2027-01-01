# Balance of weights assigned to successive point intervals

On a probability space $(\Omega,\mathcal F,P)$, let each outcome determine
two subsets $A,B$ of the real line and weights $w:\mathbb R\to[0,\infty]$.
Both sets meet every bounded interval in finitely many points. Assume $A$
is unbounded in both directions. The set $B$ may be empty or share points
with $A$. Write $a^+$ for the least point of $A$ strictly greater than
$a\in A$, and $I_a=[a,a^+)$. Let $\nu$ be the counting measure of $B$:
for each Borel set $S$, $\nu(S)$ counts the points of $B\cap S$, with
value $\infty$ for infinitely many points.

For integers $i,j$ let $J_i=(i,i+1]$ and define the weight from window
$i$ to window $j$ by

$$
X_{ij}=\sum_{a\in A\cap J_i}\int^-_{B\cap I_a\cap J_j} w\,d\nu .
$$

Here the integrals are lower Lebesgue integrals for each outcome.
Assume that each $X_{ij}$ is measurable on $\Omega$ and that its mean
is invariant under simultaneous integer shifts of the two indices:

$$
\mathbb E[X_{i+k,j+k}]=\mathbb E[X_{ij}]
\qquad(i,j,k\in\mathbb Z).
$$

Then the expected weight assigned to intervals starting in $(0,1]$ equals
the expected weight of the points of $B$ in $(0,1]$:

$$
\mathbb E\!\left[\sum_{a\in A\cap J_0}\int^-_{B\cap I_a} w\,d\nu\right]
=\mathbb E\!\left[\sum_{b\in B\cap J_0} w(b)\right].
$$

Both expectations are nonnegative integrals with respect to $P$ and may
be infinite. An empty sum is zero.

## Expansion

Formalize the half-open interval assignment, the two window totals as
measurable functions, and their equality in expectation. Include shared
endpoints, empty windows and infinite weights.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Counting measure of a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/counting-measure.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

- [Lower integral over a countable set](lower-integral-over-a-countable-set.md)
- [Pointwise sum of measurable maps](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/sum.md)
- [Suprema of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Integrating a countable sum of nonnegative functions](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)

## Sources

- The window balance is derived here. The lower integral on a countable
  set and integration of a nonnegative series are the two integral
  identities used in the proof.
