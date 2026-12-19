# Sequential and symmetric models of spectra

The stable model category of sequential spectra of based compactly generated weak Hausdorff spaces presents the same category of spectra as the stable model category of symmetric spectra of pointed simplicial sets. First compare sequential spectra of spaces with symmetric spectra of spaces by the free and forgetful adjunction. Then compare symmetric spectra of spaces with symmetric spectra of simplicial sets by levelwise geometric realization and the singular complex. Both comparisons are Quillen equivalences for the stable model structures. Their derived functors identify the stable homotopy categories.

Use this comparison to choose a sequential model of $E\in\mathrm{Sp}$. A stably fibrant sequential representative is an $\Omega$-spectrum. Cofibrant replacement and the CW approximation for sequential spectra provide a sequential CW representative. For a general symmetric spectrum, use a derived comparison before computing homotopy groups by the sequential colimit.

## Depends on

- [Sequential spectra of based spaces](sequential-spectra.md)
- [Stable equivalences of sequential spectra](../homotopy-theory/stable-equivalence-spectra.md)
- [The category of spectra](spectra.md)

## Proof depends on

- [The smash product of pointed simplicial sets](smash-product-of-pointed-simplicial-sets.md): the levelwise comparison uses compatibility of realization with the pointed smash product.
- [Realization and singular complex for symmetric spectra](spectra-and-framed-bordism/symmetric-spectrum-realization-equivalence.md)
- [Stable fibrancy of sequential spectra](spectra-and-framed-bordism/sequential-spectrum-stable-fibrancy.md)
- [A symmetric stable equivalence that changes naive homotopy groups](spectra-and-framed-bordism/symmetric-spectrum-naive-homotopy-counterexample.md)

## Expansion

The realization–singular adjunction gives the simplicial comparison, the sequential fibrancy criterion identifies the fibrant representatives as $\Omega$-spectra, and the free-spectrum counterexample shows why forgetting the symmetric actions before stable fibrant replacement does not suffice. For the first comparison, construct the prolongation left adjoint to forgetting the symmetric actions and use the [comparison through orthogonal spectra](spectra-and-framed-bordism/orthogonal-and-symmetric-spectrum-equivalence.md) as in Corollary 10.5. The sequential CW approximation and its relation to cofibrant replacement remain to be detailed.

## Sources

- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, [*Model Categories of Diagram Spectra*](https://www.math.uchicago.edu/~may/PAPERS/mmssLMSDec30.pdf), *Proceedings of the London Mathematical Society* **82** (2001), 441–512, Corollary 10.5 for the first comparison, Theorem 19.3 with $D=\Sigma$ for the second, Corollary 9.7 for fibrancy, and Lemmas 11.3–11.4 for CW spectra.
- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), *Journal of the American Mathematical Society* **13** (2000), §3.1 for the distinction between stable equivalences and naive homotopy groups of symmetric spectra, and Theorem 4.2.5 for the comparison in simplicial sets.
