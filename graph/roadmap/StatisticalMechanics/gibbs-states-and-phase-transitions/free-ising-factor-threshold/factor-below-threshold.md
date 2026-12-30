# Free Ising laws at or below the reconstruction threshold are factors of IID

Let $d\ge3$ and $\beta\ge0$, and put $\theta=\tanh\beta$. If

$$
\theta\le\frac1{\sqrt{d-1}},
$$

then the free zero-field Ising law on the infinite $d$-regular tree is a factor of IID. Explicitly, there is a measurable map from independent uniform $[0,1]$ vertex labels to spins with the free Ising cylinder law such that, for every fixed tree automorphism, equivariance holds almost surely. The exceptional null set may depend on the automorphism.

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)
- [Is IIDFactor Map](../is-iidfactor-map.md)

## Sources

- [Checked theorem `OAI.Problem367.free_ising_factor_below_threshold`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/FreeIsing/Main.lean#L13-L19).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/236.md).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
