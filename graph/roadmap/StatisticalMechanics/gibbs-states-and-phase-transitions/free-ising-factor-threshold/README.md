# Free Ising factor threshold on regular trees

The exact factor-of-IID threshold for the free zero-field Ising law on a regular tree, separated into its positive and negative directions and the final equivalence.

- [Free Ising laws at or below the reconstruction threshold are factors of IID](factor-below-threshold.md)
- [Free Ising laws above the reconstruction threshold are not factors of IID](supercritical-obstruction.md)
- [Exact factor-of-IID threshold for the free Ising law on a regular tree](factor-of-iid-threshold.md)

## Context

Nam, Sly and Zhang recalled that the free Ising law is a factor of IID when $\tanh\beta\le(d-1)^{-1}$ and is not one when $\tanh\beta>(d-1)^{-1/2}$. They constructed a factor whenever $\tanh\beta\le c(d-1)^{-1/2}$ for an absolute constant $c>0$ and sufficiently large $d$, “which partially answers a question of Lyons,” and conjectured that the law should be a factor of IID for every $d\ge3$ throughout $\tanh\beta\le(d-1)^{-1/2}$.

The OpenAI preprint dated 26 September 2026 claims the sharp threshold and gives a posterior-field proof organized through its Sections 2–8. The preprint is unrefereed. The pages above instead rest on the named checked Lean theorems in the pinned OpenAI/math formal development.

## Sources

- D. Nam, A. Sly and L. Zhang, *Ising model on trees and factors of IID*, Communications in Mathematical Physics 389 (2022), 1009–1046, [DOI](https://doi.org/10.1007/s00220-021-04260-2), [arXiv version](https://arxiv.org/abs/2012.09484v2): abstract and Section 1.
- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (26 September 2026), [unrefereed preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
