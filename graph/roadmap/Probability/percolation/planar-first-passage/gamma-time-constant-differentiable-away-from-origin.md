# Fréchet differentiability of the planar Gamma time constant

Let the unoriented nearest-neighbor edges of $\mathbb Z^2$ have independent, identically distributed measurable Gamma passage times with shape $a>0$ and rate $r>0$. Let $T(x,y)$ be the infimum of passage costs along finite walks from $x$ to $y$. There exists a deterministic norm $\mu$ on $\mathbb R^2$ such that for every fixed $v\in\mathbb R^2$,

$$
\frac{T(0,\lfloor tv\rfloor)}{t}\longrightarrow\mu(v)\quad\text{almost surely as }t\to+\infty,
$$

and $\mu$ is Fréchet differentiable at every $v\ne 0$. The floor is taken coordinatewise, time tends to infinity through real values, and the exceptional null set may depend on $v$. It is the same norm in the limit and differentiability assertions. There is no regularity assertion at the origin or boundary-chart conclusion here.

## Depends on

- [Gamma environment](gamma-environment.md).
- [Passage time](passage-time.md).
- [Lattice floor](lattice-floor.md).
- [Directional time-constant norm for planar Gamma weights](directional-time-constant-for-planar-gamma-weights.md).
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md).

## Proof depends on

- [Matching transverse slopes of the planar Gamma time constant](gamma-time-constant-matching-transverse-slopes.md).
- [Extending differentiability of a planar norm from the slope wedge](planar-norm-differentiability-from-slope-wedge.md).

## Proof

The checked proof uses the Gamma mean norm, which satisfies the directional passage-time limit. The i.i.d. law on unoriented edges is invariant under exchanging the two coordinate axes; the lattice expectation limits inherit this symmetry, as does their continuous extension, so $\mu(x,y)=\mu(y,x)$. Apply the matching-slope result for $|s|\le 1$ and then the analytic extension to this norm. The proof does not assume a candidate norm, a shape theorem, or a differentiability hypothesis.

## Sources

- OpenAI, [`OAI.GammaFPP.gamma_differentiability`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/Differentiability.lean#L20-L27), the first three conclusions of the [exact Comparator statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GammaPassage.lean#L96-L108), and [`gammaMeanNorm_swap`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/GammaPassage/MeanNormSwap.lean#L32-L53). The [GammaPassage certificate](https://github.com/carlostoledo1891/cert-machine/blob/250a6ce116bcb511254582ec10ee91667dfb8a8c/certs/openai-math-kernel.json#L6591-L6626) records acceptance by both kernels; the [Comparator configuration](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/GammaPassage.json) permits only `propext`, `Quot.sound` and `Classical.choice`.
- A. Auffinger, M. Damron, and J. Hanson, [*50 Years of First-Passage Percolation*](https://doi.org/10.1090/ulect/068), AMS (2017), §2, Theorem 2.25 and Figure 4, for historical context on a different differentiability regime, at the edges of the percolation cone for distributions having an atom at the minimum.
- OpenAI, [*Strict convexity and differentiability of the planar exponential first-passage limit shape*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Strict-convexity-and-differentiability-of-the-planar-exponential-first-passage-limit-shape-September-24-2026/main.pdf), Theorem 1.2 (preprint, September 24, 2026), for the accompanying claim; the checked result above is the source for the statement here.
