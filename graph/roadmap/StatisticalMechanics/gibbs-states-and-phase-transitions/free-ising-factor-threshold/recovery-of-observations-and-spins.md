# Recovery of free Ising observations and spins from innovations

Fix $d\ge3$ and $0<\theta=\tanh\beta\le(d-1)^{-1/2}$. Let $Q$ be the joint law of the free Ising observation array $X$ and its innovation array $W$, let $\mathbf w$ be product Wiener measure, and let $K(w,dx)$ be a regular conditional law of $X$ given $W=w$. There is a Borel map $F$ from innovation arrays to observation arrays such that

$$
K(w,\cdot)=\delta_{F(w)}
$$

for $\mathbf w$-almost every $w$, and $X=F(W)$ almost surely under $Q$. For each fixed tree automorphism $g$, $F(gW)=gF(W)$ almost surely. Consequently the free Ising law is the law of a Borel map of IID uniform vertex labels, and this spin map has a version commuting with every tree automorphism on every label input. The same spin-factor conclusion holds at $\theta=0$.

## Depends on

- [The free Ising cylinder law on a regular tree](../free-ising-tree-cylinder-law.md)
- [Compatible conditional copies with common innovations](compatible-conditional-copies.md)

## Proof depends on

- [Same-innovation uniqueness below the reconstruction threshold](subcritical-same-innovation-uniqueness.md)
- [Same-innovation uniqueness at the reconstruction threshold](critical-same-innovation-uniqueness.md)

## Sources

- OpenAI, *The sharp factor-of-IID threshold for the free Ising model on regular trees* (2026), [Section 8.5 and Proposition 8.6, pp. 46–48](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-sharp-factor-of-IID-threshold-for-the-free-Ising-model-on-regular-trees-September-26-2026/article.pdf).
