# Exact factor-of-IID threshold for the free Ising law on a regular tree

Let $d\ge3$ and $\beta\ge0$, and put $\theta=\tanh\beta$. The free zero-field Ising law on the infinite $d$-regular tree is a factor of IID if and only if

$$
\theta\le\frac1{\sqrt{d-1}}.
$$

Equality is included. In the permitted range, the factor can be chosen as a Borel map from independent uniform vertex labels to spins that commutes with every tree automorphism on every label input. No finitary coding or coding-radius bound is asserted.

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)
- [Is IIDFactor Map](../is-iidfactor-map.md)

## Proof depends on

- [Recovery of free Ising observations and spins from innovations](recovery-of-observations-and-spins.md)
- [Free Ising laws above the reconstruction threshold are not factors of IID](supercritical-obstruction.md)

## Sources

- [Pinned comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.lean#L80-L89).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/236.md).
- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Theorem 1.1, pp. 1–2](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
