# Almost computable random variables

Give Cantor space $\{0,1\}^{\mathbb N}$ its Borel σ-algebra and the product $\Pr$ of the fair coin measures. Let $S$ be a computable Polish space. An $S$-valued random variable is a Borel measurable function $X:\{0,1\}^{\mathbb N}\to S$, with law $\Pr_X(B)=\Pr(X^{-1}(B))$ for Borel $B\subseteq S$.

The variable $X$ is *$\Pr$-almost computable* if it is computable on a set of $\Pr$-measure one. A single program with oracle access to the input bits must output, for almost every input $\omega$, ideal points whose $k$th term lies at distance strictly less than $2^{-k}$ from $X(\omega)$.

## Depends on

- [Computable Polish spaces](computable-polish-presentation.md)
- [Computability on a subset of a computable Polish space](computability-on-a-subset.md)
- [The Cantor space $\{0,1\}^{\mathbb{N}}$](../../../Dynamics/topological-symbolic-dynamics/orbit-equivalence-of-cantor-minimal-systems/cantor-space.md)
- [Bernoulli product measure on configuration space](../../../Probability/random-fields/bernoulli-product-measures-and-cylinder-events/bernoulli-product-measure.md)
- [Law of a random element](../../../Probability/foundations/probability-measures/probability-measure-map.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)

## Proof depends on

None.

## Sources

- N. L. Ackerman, C. E. Freer and D. M. Roy, [*On the Computability of Conditional Probability*](https://doi.org/10.1145/3321699), *Journal of the ACM* 66(3), Article 23 (2019); [arXiv:1005.3014v4](https://arxiv.org/abs/1005.3014v4), §2.2, Definition 2.3; §2.3, Definition 2.8; §2.4, Definition 2.12 and the following paragraph.
