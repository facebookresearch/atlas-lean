# Continuous and nonzero derivative at the planar Gamma unit level

Let $\mu$ be a deterministic [planar Gamma time-constant norm](directional-time-constant-for-planar-gamma-weights.md) that is [Fréchet differentiable at every nonzero vector](frechet-differentiability-of-the-planar-gamma-time-constant.md). Write $S=\{v\in\mathbb R^2:\mu(v)=1\}$, the boundary of its [unit sublevel set](limit-shape.md).

**Proposition.** The norm $\mu$ is $C^1$ on $\mathbb R^2\setminus\{0\}$. For every $v\in S$, its derivative satisfies $D\mu(v)[v]=1$, so the derivative at $v$ is a nonzero linear functional and hence is onto $\mathbb R$.

## Depends on

- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md)
- [Fréchet differentiability of the planar Gamma time constant, as a statement](frechet-differentiability-of-the-planar-gamma-time-constant.md)
- [Limit shape](limit-shape.md)

## Proof depends on

- [Euler's homogeneous function theorem](../../../Analysis/real-functions/multivariable-calculus/euler-s-identity-for-positively-homogeneous-func/sum-mul-deriv-axis.md)

## Expansion

At each $v\ne0$, the derivative is the unique supporting linear functional $g$ with $g\le\mu$ and $g(v)=\mu(v)$. Indeed, differentiating positive homogeneity in the radial direction gives $D\mu(v)[v]=\mu(v)$, and convexity gives the supporting inequality. Conversely, applying the inequality for any support $g$ to $v+th$ for positive and negative $t$ forces $g(h)=D\mu(v)[h]$ in every direction $h$.

The supporting functionals lie in the compact dual unit ball. If $v_j\to v\ne0$, every subsequential limit $g$ of derivatives at $v_j$ still has $g\le\mu$ and $g(v)=\mu(v)$, so uniqueness forces $g=D\mu(v)$. This proves continuity of the derivative. The radial identity gives the nonzero derivative on $S$ without a strict convexity assumption. This step is conditional on differentiability of the same norm; it does not prove the first-passage differentiability claim.

## Sources

- R. T. Rockafellar, [*Convex Analysis*](https://press.princeton.edu/books/ebook/9781400873173/convex-analysis-pdf), Princeton University Press, 1970, §25, Theorem 25.5: the gradient of a proper convex function is continuous on its set of differentiability. Apply this to the finite convex function $\mu$, which is differentiable off zero.
- OpenAI, [*Strict convexity and differentiability of the planar exponential first-passage limit shape*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf), preprint, September 24, 2026, §7, proof of Lemma 7.1 (continuity of the derivative and the unit-level radial identity).
