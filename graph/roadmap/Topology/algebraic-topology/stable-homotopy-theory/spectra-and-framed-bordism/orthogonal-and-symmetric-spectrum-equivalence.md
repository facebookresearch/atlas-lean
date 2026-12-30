# Quillen equivalence of sequential, symmetric, and orthogonal spectra

The prolongation and restriction adjunctions between sequential spectra, symmetric spectra of spaces, and orthogonal spectra are Quillen equivalences for their stable model structures, identifying their stable homotopy categories with $h\mathrm{Sp}$ and preserving the derived symmetric monoidal smash product.

Let $\mathrm{Sp}^{\mathbb{N}}(\mathrm{Top}_*)$, $\mathrm{Sp}^{\Sigma}(\mathrm{Top}_*)$, and $\mathrm{Sp}^{O}$ denote the stable model categories of sequential, symmetric, and orthogonal spectra of based compactly generated weak Hausdorff spaces, respectively. Let $\mathbb{P}_1 \dashv \mathbb{U}_1 \colon \mathrm{Sp}^{\mathbb{N}}(\mathrm{Top}_*) \rightleftarrows \mathrm{Sp}^{O}$ and $\mathbb{P}_2 \dashv \mathbb{U}_2 \colon \mathrm{Sp}^{\Sigma}(\mathrm{Top}_*) \rightleftarrows \mathrm{Sp}^{O}$ be the prolongation–restriction adjunctions induced by the canonical inclusions of indexing categories $\mathscr{N} \to \Sigma \to \mathscr{I}$ (and their associated sphere-module categories).

1. Both $\mathbb{P}_1 \dashv \mathbb{U}_1$ and $\mathbb{P}_2 \dashv \mathbb{U}_2$ are Quillen equivalences of stable model categories.
2. By two-out-of-three cancellation, the prolongation–restriction adjunction $\mathrm{Sp}^{\mathbb{N}}(\mathrm{Top}_*) \rightleftarrows \mathrm{Sp}^{\Sigma}(\mathrm{Top}_*)$ is a Quillen equivalence.
3. The functor $\mathbb{P}_2 \colon \mathrm{Sp}^{\Sigma}(\mathrm{Top}_*) \to \mathrm{Sp}^{O}$ is strong symmetric monoidal, so its derived functor identifies the symmetric monoidal structures on the stable homotopy category $h\mathrm{Sp}$ defined by symmetric and orthogonal spectra.

## Expansion

Break the proof into: (1) construction of the stable model structures on $\mathrm{Sp}^{\mathbb{N}}(\mathrm{Top}_*)$, $\mathrm{Sp}^{\Sigma}(\mathrm{Top}_*)$, and $\mathrm{Sp}^{O}$ via left Bousfield localization of the level model structures; (2) proof that $\mathbb{U}_1$ and $\mathbb{U}_2$ create and detect stable weak equivalences between stably fibrant objects ($\Omega$-spectra); (3) verification of the unit map $X \to \mathbb{U}_2 \mathbb{P}_2 X$ of symmetric spectra on the generating cofibrations $F_n(S^{k-1}_+) \to F_n(D^k_+)$ and passage to all cofibrant spectra by cellular induction (for sequential spectra this is on the page on [the unit of prolongation](unit-of-prolongation-from-sequential-to-orthogonal-spectra.md)); and (4) compatibility with the monoidal smash product on cofibrant replacements.

## Depends on

- [Orthogonal spectra](orthogonal-spectra.md)
- [The category of spectra](../spectra.md)
- [Sequential and symmetric models of spectra](../sequential-spectrum-comparison.md)
- [Stable equivalence: a map of sequential spectra inducing isomorphisms on all homotopy groups π_k, k ∈ Z](../../homotopy-theory/stable-equivalence-spectra.md)

## Proof depends on

- [The unit of prolongation from sequential to orthogonal spectra](unit-of-prolongation-from-sequential-to-orthogonal-spectra.md), for the pair $\mathbb{P}_1 \dashv \mathbb{U}_1$ in clause 1, once the model structures are given
- [Right cancellation of Quillen equivalences](../../../homotopical-algebra/quillen-equivalences-and-their-recognition/cancel-right.md), for clause 2
- [Orthogonal spectra](orthogonal-spectra.md)
- [Sequential and symmetric models of spectra](../sequential-spectrum-comparison.md)
- [Quillen presentation comparisons and coherence](../../../homotopical-algebra/model-category-development/presentation-comparisons.md)
- [Closed symmetric monoidal stable structure](../../../homotopical-algebra/model-category-development/stable-monoidal-structure.md)

## Sources

- M. A. Mandell, J. P. May, S. Schwede, and B. Shipley, [“Model categories of diagram spectra”](https://doi.org/10.1112/S0024611501012692), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Theorem 0.3, Theorem 10.4, Corollary 10.5, and Section 11.
- M. Hovey, B. Shipley, and J. Smith, [“Symmetric spectra”](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), 149–208, Theorem 4.2.5.
