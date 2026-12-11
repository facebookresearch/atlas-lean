# Row slices of a block rule

Use block rules from the [spherical potential model](../models/gaussian-block-spherical-potential.md), with $k=\lfloor d/16\rfloor$ rows per block, and the labels $Xs$ of $s\in\mathbb R^d$ under a $k\times d$ matrix $X$ from the [row and label models](../gaussian-projection-density-model.md). Let $\gamma_k$ be the law of a $k\times d$ matrix with independent standard Gaussian entries. For a measure $\mu$ on $\mathbb R^d\times[N]$, where $[N]$ is a set of $N$ states, a block rule $P$ and a state $w\in[N]$, the row slice $R_w$ is the image under $(s,v,X)\mapsto s$ of the measure on $\mathbb R^d\times[N]\times\mathbb R^{k\times d}$ that has density $(s,v,X)\mapsto P(v,X,Xs;w)$ with respect to $\mu\otimes\gamma_k$.

## Depends on

- [Spherical kernel potential and outgoing posterior laws](../models/gaussian-block-spherical-potential.md)
- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Standard Gaussian test matrix](../../../../LinearAlgebra/matrix-decompositions/randomized-range-finder/frobenius-error/gaussian-matrix-law.md)
- [Independence of σ-fields, random variables and events](../../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- OpenAI, [`OAI.KernelPotential.FiniteMessage.rowSlice`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/GaussianInformation/Kernel/OutgoingLaws.lean#L23-L25).
