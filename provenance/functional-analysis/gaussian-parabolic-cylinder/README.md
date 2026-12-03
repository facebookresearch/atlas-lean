# Gaussian, Mellin, and parabolic-cylinder source bindings

This folder binds eight original MathlibExt source files to their current exports:
Gaussian Mellin transforms, the normalized parabolic-cylinder function U, and its
Gamma products, integral representation, order analyticity and continuation.
The four export ledgers record the original and current hashes and the adaptations.

The committed `source/source-snapshot` archive contains the original versions
of those eight files. Its manifest gives each file's hash, byte and line counts
and its location in the committed JSONL chunk. The archive [README](source/source-snapshot/README.md) describes how to verify
the bytes and restore the original files with the verifier beside the manifest.

Integral and convergence statements retain Re(s)>0. Continuation at s=-1 uses
the meromorphic normal form, distinct from the pointwise totalized Gamma product.
U has normalization U(a,z)=D(-a-1/2,z), positive-base complex powers, and total
reciprocal Gamma at poles.

Current source bindings:

- MathlibExt/Analysis/MellinTransform/Gaussian.lean
- MathlibExt/Analysis/MellinTransform/GaussianLaplace.lean
- MathlibExt/Analysis/SpecialFunctions/ParabolicCylinder/Basic.lean
- MathlibExt/Analysis/MellinTransform/GaussianLaplaceSeries.lean
- MathlibExt/Analysis/SpecialFunctions/ParabolicCylinder/GammaProduct.lean
- MathlibExt/Analysis/SpecialFunctions/ParabolicCylinder/OrderAnalyticity.lean
- MathlibExt/Analysis/SpecialFunctions/ParabolicCylinder/IntegralRepresentation.lean
- MathlibExt/Analysis/MellinTransform/GaussianContinuation.lean

The separately derived regularized-hypergeometric API is recorded in
`regularized-hypergeometric-api.json`. Its source basis is the Basic original
row in this eight-file archive; no ninth original source snapshot is claimed.
