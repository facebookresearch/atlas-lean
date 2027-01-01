# Exact factor-of-IID threshold for the free Ising law on a regular tree

Let $d\ge3$ and $\beta\ge0$, and put $\theta=\tanh\beta$. Model the infinite $d$-regular tree by the empty word and finite words on $d$ letters with unequal consecutive letters, joining words that differ by appending one letter, and use its full automorphism group. A factor is a measurable map from independent uniform $[0,1]$ vertex labels to spins whose law is the free zero-field Ising cylinder law and which is equivariant almost surely for each fixed automorphism. The exceptional null set may depend on the automorphism; no common exceptional set over the full group, finitary coding, or coding-radius bound is required.

The free zero-field Ising law is a factor of IID if and only if

$$
\theta\le\frac1{\sqrt{d-1}}.
$$

Equality is included.

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)
- [Is IIDFactor Map](../is-iidfactor-map.md)

## Proof depends on

- [Free Ising laws at or below the reconstruction threshold are factors of IID](factor-below-threshold.md)
- [Free Ising laws above the reconstruction threshold are not factors of IID](supercritical-obstruction.md)

## Sources

- [Checked theorem `OAI.Problem367.free_ising_factor_iff_threshold`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/FreeIsing/Main.lean#L21-L25).
- [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.json), naming the solution module, checked theorem, and permitted axioms.
- [Pinned comparator statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.lean#L80-L89).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/236.md).
- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [unrefereed preprint, Theorem 1.1, pp. 1–2](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
