# Free Ising laws above the reconstruction threshold are not factors of IID

Let $d\ge 3$, put $b=d-1$, and let $\theta=\tanh\beta$ for $\beta\ge 0$. If

$$
b\theta^2>1,
$$

then the free zero-field Ising law on the infinite $d$-regular tree is not a factor of IID. Equivalently, no measurable map from independent uniform vertex labels can have this spin law while commuting almost surely with each fixed tree automorphism.

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)
- [Is IIDFactor Map](../is-iidfactor-map.md)

## Sources

- [Checked theorem `OAI.Problem367.free_ising_factor_only_if_threshold`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Probability/FreeIsing/Factors/Necessity.lean#L30-L37), whose contrapositive gives this statement.
- D. Nam, A. Sly and L. Zhang, *Ising model on trees and factors of IID*, Communications in Mathematical Physics 389 (2022), 1009–1046, [abstract](https://arxiv.org/abs/2012.09484v2), for the historical statement of the known obstruction.
- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [unrefereed preprint, “The known converse”, pp. 2–3](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
- Á. Backhausz, B. Szegedy and B. Virág, *Ramanujan graphings and correlation decay in local algorithms*, [Theorem 3.1](https://arxiv.org/abs/1305.6784v1), for the correlation bound used in that preprint argument.
