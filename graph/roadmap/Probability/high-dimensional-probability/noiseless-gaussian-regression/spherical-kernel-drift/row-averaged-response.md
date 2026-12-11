# Row-averaged response of a local transition rule

Fix $k$, $d$ and $N$, and use the labels $Xs$ of a vector $s\in\mathbb R^d$ under a $k\times d$ matrix $X$ and the Gaussian row law of the [row and label models](../gaussian-projection-density-model.md). A local transition rule $q$ gives, for each $k\times d$ matrix $X$ and each label vector $y\in\mathbb R^k$, nonnegative numbers $q(X,y;w)$, $w\in[N]$, where $[N]$ is a set of $N$ states; each $(X,y)\mapsto q(X,y;w)$ is measurable, and $\sum_wq(X,y;w)=1$ for every $(X,y)$. Its row-averaged response at $s\in\mathbb R^d$ is

$$
r_w(s)=\int q(X,Xs;w)\,d\gamma_k(X),
$$

where $\gamma_k$ is the law of a $k\times d$ matrix with independent standard Gaussian entries and $Xs=\bigl(\sum_{j=1}^dX_{ij}s_j\bigr)_{i\le k}$.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Standard Gaussian test matrix](../../../../LinearAlgebra/matrix-decompositions/randomized-range-finder/frobenius-error/gaussian-matrix-law.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Sources

- OpenAI, [`OAI.KernelPotential.NoisyDrift.LocalRule` and `LocalRule.response`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/LocalRules.lean#L17-L28), with [`gaussianRows` and `projectVector`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/ProjectionMoments.lean#L20-L25).
