# Sequential and symmetric models of spectra

The stable model category of sequential spectra of based compactly generated weak Hausdorff spaces presents the same category of spectra as the stable model category of symmetric spectra of pointed simplicial sets. First compare sequential spectra of spaces with symmetric spectra of spaces by the free and forgetful adjunction. Then compare symmetric spectra of spaces with symmetric spectra of simplicial sets by levelwise geometric realization and the singular complex. Both comparisons are Quillen equivalences for the stable model structures. Their derived functors identify the stable homotopy categories.

Use this comparison to choose a sequential model of $E\in\mathrm{Sp}$. A stably fibrant sequential representative is an $\Omega$-spectrum. Cofibrant replacement and the CW approximation for sequential spectra provide a sequential CW representative. For a general symmetric spectrum, use a derived comparison before computing homotopy groups by the sequential colimit.

## Depends on

- [Sequential spectra of based spaces](sequential-spectra.md)
- [Stable equivalences of sequential spectra](../../homotopy-theory/stable-equivalence-spectra.md)
- [The category of spectra](spectra.md)

## Proof depends on

- [The smash product of pointed simplicial sets](../smash-product-of-pointed-simplicial-sets.md): the levelwise comparison uses compatibility of realization with the pointed smash product.

## Expansion

Construct the free symmetric spectrum functor left adjoint to forgetting the symmetric group actions in the topological models. Separate the comparison with orthogonal spectra used to prove that adjunction is a stable Quillen equivalence. For the second comparison, identify the levelwise adjunction and its effect on stable equivalences. Then isolate the two replacement results for sequential models.

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model Categories of Diagram Spectra*](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Corollary 10.5 for the first comparison, Theorem 19.3 with $D=\Sigma$ for the second, Corollary 9.7 for fibrancy, and Lemmas 11.3–11.4 for CW spectra.
- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), §3.1 for the distinction between stable equivalences and naive homotopy groups of symmetric spectra, and Theorem 4.2.5 for the comparison in simplicial sets.
