# Squared operator-norm bound from complementary coset caps

Use the [complementary permutation coset-cap setup](complementary-permutation-coset-caps.md) for a finite set $X$ partitioned into $b>0$ nonempty blocks. Let $f:G\to\mathbb R$ be nonnegative with $\sum_g f(g)\le 1$. Assume the left-coset cap $B/[G:H_i]$ holds for every block and every $g\in G$. For every $u>0$ and irreducible unitary representation $\rho$ on a finite-dimensional complex inner-product space of dimension $D$,

$$
\|\widehat f(\rho)\|_{\mathrm{op}}^2\le b B C(u) D^{-1+(u+2)/b}.
$$

## Depends on

- [Complementary permutation coset caps](complementary-permutation-coset-caps.md)

## Proof depends on

- [Hilbert–Schmidt bound from complementary coset caps](hilbert-schmidt-bound-from-complementary-coset-caps.md)

The squared operator norm of a finite-dimensional operator is at most its squared Hilbert–Schmidt norm. Apply this comparison to the same unnormalized Fourier operator.

## Sources

- [`OAI.PartialPermutation.complementaryCosets_finite`, the operator-norm conjunct](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Main.lean#L39-L51), as specified in the [finite comparison statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/PartialPermutation/Model.lean#L93-L108).
- [Public record for `PartialPermutation`](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision fd4aeeb2), which we have not read; we have not checked the statement against a source.
