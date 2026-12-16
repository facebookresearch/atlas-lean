# Orthogonal spectra

An orthogonal spectrum is a sequence of based compactly generated weak Hausdorff spaces $X_n$ ($n \ge 0$) with continuous basepoint-preserving actions of the orthogonal groups $O(n)$ and $O(n)$-equivariant structure maps $\sigma_n \colon S^1 \wedge X_n \to X_{n+1}$ whose iterates $S^p \wedge X_q \to X_{p+q}$ are $(O(p) \times O(q))$-equivariant.

Equivalently, let $\mathscr{J}$ be the topological category whose objects are finite-dimensional real inner product spaces (skeleton indexed by $\mathbb{R}^n$, $n \ge 0$) and whose morphism spaces are the Thom spaces of the orthogonal complement bundles over the spaces of linear isometric embeddings, which form the category $\mathscr{I}$ of linear isometries. An **orthogonal spectrum** is a continuous pointed functor $X \colon \mathscr{J} \to \mathrm{Top}_*$ into based compactly generated weak Hausdorff spaces.

Concretely, an orthogonal spectrum consists of:

1. For each $n \ge 0$, a based $O(n)$-space $X_n$ in $\mathrm{Top}_*$.
2. Continuous based structure maps $\sigma_n \colon S^1 \wedge X_n \to X_{n+1}$ such that for all $p, q \ge 0$, the iterated map

$$
\sigma_{p,q} \colon S^p \wedge X_q \longrightarrow X_{p+q}
$$

is $(O(p) \times O(q))$-equivariant, where $O(p)$ acts on $S^p = (\mathbb{R}^p)^+$ via one-point compactification and $O(p) \times O(q) \hookrightarrow O(p+q)$ acts by block-diagonal matrices on $X_{p+q}$.

Day convolution along the direct-sum monoidal structure on $\mathscr{J}$ endows the category $\mathrm{Sp}^O$ of orthogonal spectra with a closed symmetric monoidal smash product $\wedge$ with unit the orthogonal sphere spectrum $\mathbb{S}$ ($\mathbb{S}_n = S^n$). Unlike symmetric spectra, every orthogonal spectrum is semistable, so its stable weak equivalences coincide with its $\pi_*$-isomorphisms.

## Depends on

- [Smash product of based spaces](../../smash-product-of-based-spaces.md)
- [Sequential spectra of based spaces](../sequential-spectra.md)

## Proof depends on

- [Smash product of based spaces](../../smash-product-of-based-spaces.md)
- [Sequential spectra of based spaces](../sequential-spectra.md)

## Sources

- M. A. Mandell, J. P. May, S. Schwede, and B. Shipley, [“Model categories of diagram spectra”](https://doi.org/10.1112/S0024611501012692), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Section 2, Example 4.4, and Section 9.
- S. Schwede, [*Global Homotopy Theory*](https://doi.org/10.1017/9781108349161), New Mathematical Monographs **34**, Cambridge University Press, 2018, Chapter 3, Section 3.1.
