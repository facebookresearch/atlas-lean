# The exact factor-of-IID threshold for the free Ising law on a regular tree, as a statement

Let $d\ge3$ and $\beta\ge0$, and put $\theta=\tanh\beta$. Model the infinite $d$-regular tree by the empty word and finite words on $d$ letters with unequal consecutive letters, joining words that differ by appending one letter. For a finite nonempty connected vertex set $A$, the free zero-field law assigns a prescribed spin configuration $\eta$ on $A$ the cylinder probability

$$
\frac12\prod_{\{v,w\}\in E(A)}\frac{1+\theta\eta_v\eta_w}{2},
$$

where spins are in $\{-1,1\}$ and edges of the induced tree are counted once. This is the statement that this law is the pushforward of independent uniform $[0,1]$ vertex labels by a measurable map commuting almost surely with each fixed automorphism if and only if $\theta\le1/\sqrt{d-1}$. Equality is included; no common exceptional set over all automorphisms or finite coding radius is required.

**Conventions.** Use the native regular tree and its full automorphism group, the connected-cylinder free Ising law, and the almost-sure equivariance definition (distinct from pointwise equivariance).

Nam, Sly and Zhang (2022, abstract and Section 1) recalled that this free Ising law is a factor of IID when $\tanh\beta\le(d-1)^{-1}$ and is not one when $\tanh\beta>(d-1)^{-1/2}$, constructed a factor of IID whenever $\tanh\beta\le c(d-1)^{-1/2}$ for an absolute constant $c>0$ and large $d$, "which partially answers a question of Lyons", and wrote: "we conjecture that the Ising model on $\mathcal{T}$ should be a factor of IID for all $d\geq 3$ and $\tanh\beta\leq(d-1)^{-\frac{1}{2}}$." A proof of the statement here has been claimed in an OpenAI preprint, "The sharp factor-of-IID threshold for the free Ising model on regular trees" (26 September 2026).

## Depends on

- [The free Ising cylinder law on a regular tree](free-ising-tree-cylinder-law.md)

## Expansion

- Add pages, each with its source (the OpenAI preprint cited below unless noted), for: the failure to be a factor of IID when $\tanh\beta>(d-1)^{-1/2}$ (Nam, Sly and Zhang, abstract); posterior fields along the tree (Section 2); the control of the response row by critical information (Section 3); the infinite innovation equation (Section 4); the comparison of observations with the same innovations (Section 5); cancellation along a path (Section 6); attenuation with dependent path weights (Section 7); critical comparison and recovery (Section 8).

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.Problem367.free_ising_factor_iff_threshold` in the challenge file [lean/ComparatorChallenges/FreeIsing.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.lean#L80-L89), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FreeIsing.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/236.md)
- D. Nam, A. Sly and L. Zhang, *Ising model on trees and factors of IID*, Communications in Mathematical Physics 389 (2022), 1009–1046, <https://doi.org/10.1007/s00220-021-04260-2>: abstract and Section 1; read in the arXiv version, <https://arxiv.org/abs/2012.09484v2>.
- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (26 September 2026, released in the openai/math repository), Theorem 1.1, [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf). The source is a preprint; no published version is listed.
